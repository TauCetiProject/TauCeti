/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.StrictLevel

/-!
# The kernel of the level-one principal map is the space of cusp forms

The principal map `TauCeti.weakFormPrincipalMap ⊤ k` sends a weak form of weight `k` on
`SL(2, ℤ)` to the coefficients of `q⁻ⁿ`, `n ≥ 0`, of its Laurent expansion in `q = exp (2 π i τ)`.
The degree-`0` coefficient is included. Its kernel is exactly the space of cusp forms of weight `k`
on `SL(2, ℤ)`: a weak form whose expansion has no negative powers of `q` and no constant term is
the function of a cusp form, and conversely. Level one has a single cusp, so the condition at `∞`
is the condition at every cusp.

Since there are no nonzero cusp forms of weight `k < 12`, a level-one weak form of such a weight is
determined by its principal part; for instance a weak form of weight `0` with principal part `c`
is the constant `c`. In weight `12` the discriminant `Δ` is a nonzero element of the kernel.

## Main results

* `TauCeti.mem_weakFormPrincipalMap_top_ker_iff`: the kernel is the space of cusp forms.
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

namespace TauCeti

variable {k : ℤ}

/-- A level-one weak form in the kernel of the principal map tends to `0` at `i∞`. -/
private theorem tendsto_zero_of_mem_weakFormPrincipalMap_top_ker {f : weakFormCarrier ⊤ k}
    (hker : f ∈ (weakFormPrincipalMap ⊤ k).ker) :
    Tendsto (f : ℍ → ℂ) atImInfty (𝓝 0) := by
  have hf : IsWeakForm ⊤ k f := (mem_weakFormCarrier_iff _ _ _).mp f.property
  rw [mem_weakFormPrincipalMap_ker_iff, Subgroup.strictLevel_top, Nat.cast_one] at hker
  obtain ⟨han, h0⟩ := hker
  have hm : MeromorphicAt (cuspFunction 1 (f : ℍ → ℂ)) 0 := han.meromorphicAt
  have hord : 0 ≤ (laurentQExpansion 1 (f : ℍ → ℂ)).orderTop :=
    (analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg hm).mp han
  have h := hf.tendsto_slash_atImInfty 1
  simp only [SlashAction.slash_one, Subgroup.strictLevel_top, Nat.cast_one] at h
  rw [laurentQExpansion_coeff_zero_of_analyticAt han, h0] at h
  exact h hord

/-- **The kernel of the level-one principal map is the space of cusp forms.** A weak form of
weight `k` on `SL(2, ℤ)` has zero principal part, degree `0` included, exactly when it is the
function of a cusp form of weight `k`. -/
theorem mem_weakFormPrincipalMap_top_ker_iff (f : weakFormCarrier ⊤ k) :
    f ∈ (weakFormPrincipalMap ⊤ k).ker ↔ ∃ F : CuspForm 𝒮ℒ k, ⇑F = (f : ℍ → ℂ) := by
  have hf : IsWeakForm ⊤ k f := (mem_weakFormCarrier_iff _ _ _).mp f.property
  constructor
  · intro hker
    have hlim := tendsto_zero_of_mem_weakFormPrincipalMap_top_ker hker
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
  rw [← hF, hF0]
  rfl

/-- **`Δ` lies in the kernel of the principal map in weight `12`.** -/
theorem weakFormPrincipalMap_top_discriminant :
    weakFormPrincipalMap ⊤ 12
      ⟨discriminant, (mem_weakFormCarrier_iff _ _ _).mpr isWeakForm_discriminant⟩ = 0 :=
  (mem_weakFormPrincipalMap_top_ker_iff _).mpr ⟨CuspForm.discriminant, CuspForm.coe_discriminant⟩

/-- The principal part of a constant is that constant, in degree `0`. -/
theorem weakFormPrincipalMap_top_const (c : ℂ) :
    weakFormPrincipalMap ⊤ 0 ⟨fun _ ↦ c, (mem_weakFormCarrier_iff _ _ _).mpr (isWeakForm_const c)⟩ =
      Finsupp.single 0 c := by
  ext n
  rw [weakFormPrincipalMap_apply, laurentQExpansion_const, HahnSeries.C_apply]
  rcases n with _ | n
  · simp
  · rw [HahnSeries.coeff_single_of_ne (by omega)]
    simp

/-- **A level-one weak form of weight `0` with principal part `c`, in degree `0`, is the constant
`c`.** -/
theorem eq_const_of_weakFormPrincipalMap_eq (f : weakFormCarrier ⊤ 0) {c : ℂ}
    (hf : weakFormPrincipalMap ⊤ 0 f = Finsupp.single 0 c) : (f : ℍ → ℂ) = fun _ ↦ c := by
  have h := weakFormPrincipalMap_top_injective_of_lt_twelve (k := 0) (by norm_num)
    (hf.trans (weakFormPrincipalMap_top_const c).symm)
  rw [h]

end TauCeti
