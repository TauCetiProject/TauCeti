/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.BoundedCongruence
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp

/-!
# The kernel of the level-one principal map is the space of cusp forms

The principal map `TauCeti.weakFormPrincipalMap ⊤ k` sends a weak form of weight `k` on
`SL(2, ℤ)` to the coefficients of `q⁻ⁿ`, `n ≥ 0`, of its Laurent expansion in `q = exp (2 π i τ)`.
The degree-`0` coefficient is included. Its kernel is exactly the space of cusp forms of weight `k`
on `SL(2, ℤ)`: a weak form whose expansion has no negative powers of `q` and no constant term is
the function of a cusp form, and conversely. Level one has a single cusp, so the condition at `∞`
is the condition at every cusp.

For the trivial representation on a finite set of components, the inclusive gauge principal map
at exponent zero agrees with the scalar principal map on each component. Its kernel consists of
families of level-one cusp forms. The inclusive map kills the constant coefficient as well as the
negative coefficients in its kernel, so `ker_gaugePrincipalMap` gives the gauge-holomorphic space
at exponent one.

Since there are no nonzero cusp forms of weight `k < 12`, a level-one weak form of such a weight is
determined by its principal part; for instance a weak form of weight `0` with principal part `c`
is the constant `c`. In weight `12` the discriminant `Δ` is a nonzero element of the kernel.

## Main results

* `TauCeti.mem_weakFormPrincipalMap_top_ker_iff`: the kernel is the space of cusp forms.
* `TauCeti.trivialVectorWeakFormEquiv`: the linear equivalence with families of scalar weak forms.
* `TauCeti.mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm`: the inclusive gauge kernel
  is characterized componentwise by scalar cusp forms.
* `TauCeti.mem_gaugeHolomorphicForms_one_one_iff_cuspForm`: the same componentwise
  characterization for arbitrary functions in the exponent-one gauge-holomorphic space.
* `TauCeti.weakFormPrincipalMap_top_injective_of_lt_twelve`: the principal map is injective in
  weight `k < 12`.
* `TauCeti.weakFormPrincipalMap_top_discriminant`: `Δ` lies in the kernel in weight `12`.
* `TauCeti.eq_const_of_weakFormPrincipalMap_eq`: a weak form of weight `0` with principal part
  `c` is the constant `c`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Definition 1.1.3 (cusp forms of
  level one are the modular forms with `a₀ = 0`).
-/

public noncomputable section

open UpperHalfPlane ModularForm TauCeti.UpperHalfPlane Asymptotics Filter Topology
open scoped MatrixGroups
open TauCeti.PrincipalPartsOfVectorValuedModularForms

namespace TauCeti

variable {k : ℤ}

/-- **The kernel of the level-one principal map is the space of cusp forms.** A weak form of
weight `k` on `SL(2, ℤ)` has zero principal part, degree `0` included, exactly when it is the
function of a cusp form of weight `k`. -/
theorem mem_weakFormPrincipalMap_top_ker_iff (f : weakFormCarrier ⊤ k) :
    f ∈ (weakFormPrincipalMap ⊤ k).ker ↔ ∃ F : CuspForm 𝒮ℒ k, ⇑F = (f : ℍ → ℂ) := by
  have hf : IsWeakForm ⊤ k f := (mem_weakFormCarrier_iff _ _ _).mp f.property
  constructor
  · intro hker
    have hlim := tendsto_zero_of_mem_weakFormPrincipalMap_ker hker
    refine ⟨{ toFun := f
              slash_action_eq' := ?_
              holo' := hf.mdifferentiable
              zero_at_cusps' := ?_ }, rfl⟩
    · rintro _ ⟨γ, rfl⟩
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
      exact hf.slash_eq γ (Subgroup.mem_top γ)
    · intro c hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      rw [hf.slash_eq γ (Subgroup.mem_top γ)]
      exact hlim
  · rintro ⟨F, hF⟩
    rw [mem_weakFormPrincipalMap_ker_iff, Subgroup.strictLevel_top, Nat.cast_one, ← hF]
    exact ⟨ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL,
      (CuspFormClass.zero_at_infty F).cuspFunction_apply_zero one_pos⟩

section TrivialRepresentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isVectorWeakForm_one_of_components {F : ℍ → ι → ℂ}
    (hF : ∀ j, IsWeakForm ⊤ k (fun τ ↦ F τ j)) :
    IsVectorWeakForm k (1 : SL(2, ℤ) →* GL ι ℂ) F where
  mdifferentiable j := (hF j).mdifferentiable
  slash_eq γ j := by
    simpa using (hF j).slash_eq γ (Subgroup.mem_top γ)
  exists_bound j a b C hC := by
    obtain ⟨B, hB⟩ := (hF j).exists_isBigO_exp 1
    rw [SlashAction.slash_one] at hB
    obtain ⟨A, hA⟩ := (isBigO_exp_mul_im_of_le (le_max_left B 0) hB).bound
    obtain ⟨D, hD⟩ := (atImInfty_mem _).mp hA
    let K := {τ : ℍ | τ.re ∈ Set.Icc a b ∧ τ.im ∈ Set.Icc C D}
    have hK : IsCompact K := isCompact_setOf_re_mem_Icc_im_mem_Icc hC
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hF j).mdifferentiable.continuous.continuousOn
    let N := max (max A M) 0
    have hN : 0 ≤ N := le_max_right _ _
    refine ⟨N, max B 0, fun τ ha hb hτ ↦ ?_⟩
    by_cases hDτ : D ≤ τ.im
    · have hTail : ‖F τ j‖ ≤ A * Real.exp (max B 0 * τ.im) := by
        simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          using hD τ hDτ
      exact hTail.trans (mul_le_mul_of_nonneg_right
        ((le_max_left A M).trans (le_max_left _ 0)) (Real.exp_pos _).le)
    · have hKτ : τ ∈ K := ⟨⟨ha, hb⟩, hτ, le_of_not_ge hDτ⟩
      have hExp : 1 ≤ Real.exp (max B 0 * τ.im) := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonneg (le_max_right _ _) τ.im_pos.le
      calc
        ‖F τ j‖ ≤ M := hM τ hKτ
        _ ≤ N := (le_max_right A M).trans (le_max_left _ 0)
        _ ≤ N * Real.exp (max B 0 * τ.im) := le_mul_of_one_le_right hN hExp

/-- A weak form for the trivial representation is a family of scalar level-one weak forms. -/
def trivialVectorWeakFormEquiv (k : ℤ) :
    vectorWeakForms k (1 : SL(2, ℤ) →* GL ι ℂ) ≃ₗ[ℂ] (ι → weakFormCarrier ⊤ k) where
  toFun F j := ⟨fun τ ↦ (F : ℍ → ι → ℂ) τ j,
    (mem_weakFormCarrier_iff _ _ _).mpr
      ((mem_vectorWeakForms_iff.mp F.property).isWeakForm_apply (n := 1)
        (Subgroup.mem_top _) (fun _ _ ↦ rfl) j)⟩
  invFun f := ⟨fun τ j ↦ (f j : ℍ → ℂ) τ,
    mem_vectorWeakForms_iff.mpr (isVectorWeakForm_one_of_components fun j ↦
      (mem_weakFormCarrier_iff _ _ _).mp (f j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- As a function, each scalar form is the corresponding vector component. -/
@[simp]
theorem coe_trivialVectorWeakFormEquiv
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL ι ℂ)) (j : ι) :
    (trivialVectorWeakFormEquiv k F j : ℍ → ℂ) = fun τ ↦ (F : ℍ → ι → ℂ) τ j := by
  simp [trivialVectorWeakFormEquiv]

/-- The inverse assembles the scalar forms into one vector-valued function. -/
@[simp]
theorem coe_trivialVectorWeakFormEquiv_symm (f : ι → weakFormCarrier ⊤ k) :
    ((trivialVectorWeakFormEquiv k).symm f : ℍ → ι → ℂ) =
      fun τ j ↦ (f j : ℍ → ℂ) τ := by
  simp [trivialVectorWeakFormEquiv]

/-- The inclusive gauge principal map at exponent zero is the scalar principal map componentwise. -/
theorem weakFormPrincipalMap_trivialVectorWeakFormEquiv_apply
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL ι ℂ)) (j : ι) (n : ℕ) :
    weakFormPrincipalMap ⊤ k (trivialVectorWeakFormEquiv k F j) n =
      gaugePrincipalMap k (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero F j n := by
  rw [weakFormPrincipalMap_apply, gaugePrincipalMap_apply, coe_trivialVectorWeakFormEquiv]
  simp [gaugeCoeff_def, gaugeComponent_def]

/-- A trivial-representation weak form is in the inclusive gauge kernel at exponent zero
exactly when each component is a level-one cusp form. -/
theorem mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL ι ℂ)) :
    F ∈ LinearMap.ker
      (gaugePrincipalMap k (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero) ↔
      ∀ j, ∃ G : CuspForm 𝒮ℒ k, ⇑G = fun τ ↦ (F : ℍ → ι → ℂ) τ j := by
  simp only [← coe_trivialVectorWeakFormEquiv F, ← mem_weakFormPrincipalMap_top_ker_iff,
    LinearMap.mem_ker]
  constructor
  · intro h j
    ext n
    rw [weakFormPrincipalMap_trivialVectorWeakFormEquiv_apply]
    simpa using congrArg (fun p : ι → (ℕ →₀ ℂ) ↦ p j n) h
  · intro h
    ext j n
    rw [← weakFormPrincipalMap_trivialVectorWeakFormEquiv_apply]
    simpa using congrArg (fun p : ℕ →₀ ℂ ↦ p n) (h j)

/-- Every family of level-one cusp forms assembles to a weak form in the inclusive gauge kernel. -/
theorem cuspForm_family_mem_ker_gaugePrincipalMap_one_zero (G : ι → CuspForm 𝒮ℒ k) :
    (trivialVectorWeakFormEquiv k).symm
        (fun j ↦ ⟨G j, (mem_weakFormCarrier_iff _ _ _).mpr
          (CuspForm.toModularFormₗ (G j)).isWeakForm_top⟩) ∈
      LinearMap.ker
        (gaugePrincipalMap k (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero) := by
  apply (mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm _).mpr
  exact fun j ↦ ⟨G j, by simp [coe_trivialVectorWeakFormEquiv_symm]⟩

/-- A function belongs to the trivial-representation gauge-holomorphic space at exponent one
exactly when each component is a level-one cusp form. Exponent one excludes the constant
coefficient. -/
theorem mem_gaugeHolomorphicForms_one_one_iff_cuspForm (F : ℍ → ι → ℂ) :
    F ∈ gaugeHolomorphicForms k (1 : SL(2, ℤ) →* GL ι ℂ) 1
        (by simpa using (isExponent_one_zero (ι := ι)).add_one) ↔
      ∀ j, ∃ G : CuspForm 𝒮ℒ k, ⇑G = fun τ ↦ F τ j := by
  have h0 := isExponent_one_zero (ι := ι)
  constructor
  · intro h
    let F' : vectorWeakForms k (1 : SL(2, ℤ) →* GL ι ℂ) :=
      ⟨F, mem_vectorWeakForms_iff.mpr ((mem_gaugeHolomorphicForms_iff _).mp h).1⟩
    apply (mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm F').mp
    rw [ker_gaugePrincipalMap h0]
    simpa using h
  · intro h
    choose G hG using h
    have hker := cuspForm_family_mem_ker_gaugePrincipalMap_one_zero G
    rw [ker_gaugePrincipalMap h0] at hker
    have hF : (fun τ j ↦ (G j : ℍ → ℂ) τ) = F :=
      funext fun τ ↦ funext fun j ↦ congrFun (hG j) τ
    simpa only [Submodule.mem_comap, Submodule.subtype_apply,
      coe_trivialVectorWeakFormEquiv_symm, hF, zero_add] using hker

end TrivialRepresentation

/-- **In weight `k < 12`, a level-one weak form is determined by its principal part**, since there
are no nonzero cusp forms of such a weight. -/
theorem weakFormPrincipalMap_top_injective_of_lt_twelve (hk : k < 12) :
    Function.Injective (weakFormPrincipalMap ⊤ k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨F, hF⟩ := (mem_weakFormPrincipalMap_top_ker_iff f).mp hf
  have hF0 : F = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F
  apply Subtype.ext
  rw [← hF, hF0, FunLike.coe_zero, Submodule.coe_zero]

/-- **`Δ` lies in the kernel of the principal map in weight `12`.** -/
@[simp]
theorem weakFormPrincipalMap_top_discriminant :
    weakFormPrincipalMap ⊤ 12
      ⟨discriminant, (mem_weakFormCarrier_iff _ _ _).mpr isWeakForm_discriminant⟩ = 0 :=
  LinearMap.mem_ker.mp ((mem_weakFormPrincipalMap_top_ker_iff _).mpr
    ⟨CuspForm.discriminant, CuspForm.coe_discriminant⟩)

/-- **A level-one weak form of weight `0` with principal part `c`, in degree `0`, is the constant
`c`.** -/
theorem eq_const_of_weakFormPrincipalMap_eq (f : weakFormCarrier ⊤ 0) {c : ℂ}
    (hf : weakFormPrincipalMap ⊤ 0 f = Finsupp.single 0 c) : (f : ℍ → ℂ) = fun _ ↦ c := by
  have h := weakFormPrincipalMap_top_injective_of_lt_twelve (k := 0) (by norm_num)
    (hf.trans (weakFormPrincipalMap_const ⊤ c).symm)
  rw [h]

end TauCeti
