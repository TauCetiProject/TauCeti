/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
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

Extracting the sole component identifies the vector-valued gauge principal map at exponent `0`
for the trivial representation with the scalar inclusive principal map. Combined with
`ker_gaugePrincipalMap`, this identifies `gaugeHolomorphicForms` at exponent `1` with scalar
level-one cusp forms. The shift from `0` to `1` is the strict-polar convention: exponent `1`
excludes the constant coefficient.

Since there are no nonzero cusp forms of weight `k < 12`, a level-one weak form of such a weight is
determined by its principal part; for instance a weak form of weight `0` with principal part `c`
is the constant `c`. In weight `12` the discriminant `Δ` is a nonzero element of the kernel.

## Main results

* `TauCeti.mem_weakFormPrincipalMap_top_ker_iff`: the kernel is the space of cusp forms.
* `TauCeti.mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm`: the kernel of the trivial
  one-dimensional gauge principal map is the space of scalar level-one cusp forms.
* `TauCeti.mem_gaugeHolomorphicForms_one_one_iff_cuspForm`: the exponent-`1`
  gauge-holomorphic space for the trivial representation is the scalar cusp-form space.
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

open UpperHalfPlane ModularForm TauCeti.UpperHalfPlane Filter Topology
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

/-- Extracting the unique component identifies a weak form for the trivial one-dimensional
representation with a scalar weak form on SL(2, ℤ). -/
def trivialVectorWeakFormToWeakForm (k : ℤ) :
    vectorWeakForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) →ₗ[ℂ] weakFormCarrier ⊤ k where
  toFun F :=
    ⟨fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0, (mem_weakFormCarrier_iff _ _ _).mpr (by
      have hF : IsVectorWeakForm k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) F :=
        mem_vectorWeakForms_iff.mp F.property
      refine {
        mdifferentiable := hF.mdifferentiable 0
        slash_eq := fun γ _ ↦ by simpa using hF.slash_eq γ 0
        exists_isBigO_exp := fun γ ↦ by
          obtain ⟨A, B, hbound⟩ := hF.exists_bound 0 0 1 1 one_pos
          have hperNat := hF.periodic_apply (n := 1) (by simp) 0
          have hper : Function.Periodic
              (((fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0) ∘ ofComplex)) ((1 : ℝ) : ℂ) := by
            simpa only [Nat.cast_one] using hperNat
          refine ⟨B, ?_⟩
          rw [show (fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0) ∣[k] γ =
              fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0 by simpa using hF.slash_eq γ 0]
          exact isBigO_exp_of_periodic_of_strip_bound one_pos hper hbound })⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem trivialVectorWeakFormToWeakForm_apply
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ)) (τ : ℍ) :
    ((trivialVectorWeakFormToWeakForm k F : weakFormCarrier ⊤ k) : ℍ → ℂ) τ =
      (F : ℍ → Fin 1 → ℂ) τ 0 := by
  simp [trivialVectorWeakFormToWeakForm]

/-- The scalar and trivial one-dimensional vector-valued inclusive principal maps have the same
coefficients. -/
theorem weakFormPrincipalMap_trivialVectorWeakFormToWeakForm_apply
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ)) (n : ℕ) :
    weakFormPrincipalMap ⊤ k (trivialVectorWeakFormToWeakForm k F) n =
      gaugePrincipalMap k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) 0 isExponent_one_zero F 0 n := by
  rw [weakFormPrincipalMap_apply, gaugePrincipalMap_apply]
  simp [gaugeCoeff_def, gaugeComponent_def, trivialVectorWeakFormToWeakForm]

/-- The kernel of the trivial one-dimensional vector-valued inclusive principal map is the
space of scalar level-one cusp forms. -/
theorem mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ)) :
    F ∈ LinearMap.ker
      (gaugePrincipalMap k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) 0 isExponent_one_zero) ↔
      ∃ G : CuspForm 𝒮ℒ k, ⇑G = fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0 := by
  change F ∈ LinearMap.ker
      (gaugePrincipalMap k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) 0 isExponent_one_zero) ↔
    ∃ G : CuspForm 𝒮ℒ k,
      ⇑G = ((trivialVectorWeakFormToWeakForm k F : weakFormCarrier ⊤ k) : ℍ → ℂ)
  rw [← mem_weakFormPrincipalMap_top_ker_iff (trivialVectorWeakFormToWeakForm k F)]
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    ext n
    rw [weakFormPrincipalMap_trivialVectorWeakFormToWeakForm_apply]
    simpa using congrArg (fun p : Fin 1 → (ℕ →₀ ℂ) ↦ p 0 n) h
  · intro h
    ext j n
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [← weakFormPrincipalMap_trivialVectorWeakFormToWeakForm_apply]
    simpa using congrArg (fun p : ℕ →₀ ℂ ↦ p n) h

/-- In the trivial one-dimensional representation, the gauge-holomorphic space with exponent
1 is exactly the scalar level-one cusp-form space. This is the trivial-representation endpoint
of the cusp-form identification in the strict-polar convention. -/
theorem mem_gaugeHolomorphicForms_one_one_iff_cuspForm
    (F : vectorWeakForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ)) :
    (F : ℍ → Fin 1 → ℂ) ∈
        gaugeHolomorphicForms k (1 : SL(2, ℤ) →* GL (Fin 1) ℂ) 1
          (by simpa using (isExponent_one_zero (ι := Fin 1)).add_one) ↔
      ∃ G : CuspForm 𝒮ℒ k, ⇑G = fun τ ↦ (F : ℍ → Fin 1 → ℂ) τ 0 := by
  have h0 := isExponent_one_zero (ι := Fin 1)
  constructor
  · intro h
    apply (mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm F).mp
    rw [ker_gaugePrincipalMap h0]
    simpa using h
  · intro h
    have hker := (mem_ker_gaugePrincipalMap_one_zero_iff_cuspForm F).mpr h
    rw [ker_gaugePrincipalMap h0] at hker
    simpa using hker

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
