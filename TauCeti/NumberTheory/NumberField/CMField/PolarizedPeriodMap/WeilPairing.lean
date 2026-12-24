/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# The Weil pairing of a polarized period map, through the adelic character

For a polarized period map `Y` for `g`, there is a unit `ε` of `Ô_ℚ` such that the phase
`exp (2πi m E_B (Q z, Q y))` of the Riemann form on period points is
`ψ_f (-ε m ξ (g⁻¹ z)ᴴ (g⁻¹ y))` for all `m`, `y` and `z`
(`TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`). This computes the Weil
pairing of the full level structure of a model on `Y`. On the period lattice `Λ_0`, the phase
`exp (πi E_B (β₁ l, l))` of the rescaled element `β₁` of `D` agrees with that of `β`
(`TauCeti.PolarizedPeriodMap.circleExp_riemannForm_scalarAction_rescaledBeta`).

## Main results

* `TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`: the Riemann form on
  period points, through `ψ_f`.
* `TauCeti.PolarizedPeriodMap.circleExp_riemannForm_scalarAction_rescaledBeta`: the phases of
  `β₁` and `β` agree on `Λ_0`.

## References

* Compare `New.Variety.fourierChar_polarisationForm` and the proof of
  `New.ThetaObject.TorusModel.fullStructure` in `src/Lib/Shimura/Uniformisation/TorusModel.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.PolarizedPeriodMap

open Real

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (Y : PolarizedPeriodMap D g ℓ V)

/-- **The Riemann form on period points, through `ψ_f`.** There is a unit `ε` of `Ô_ℚ` such that
`exp (2πi m E_B (Q z, Q y)) = ψ_f (-ε m ξ (g⁻¹ z)ᴴ (g⁻¹ y))` for all `m`, `y` and `z`. -/
theorem exists_circleExp_riemannForm_periodPoint :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ (m : ℕ) (y z : n → E),
      Circle.exp (2 * π * (m * Y.form.riemannForm (Y.periodPoint z) (Y.periodPoint y))) =
        finiteAdeleAddChar E (-(zhatUnitsMap E ε * ((m : 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] D.xi *
          (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (z i)) ⬝ᵥ
            (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (y i)))))) := by
  obtain ⟨ε, hε⟩ := Y.isFrameFor.exists_algebraMap_star_dotProduct_mulVec
  refine ⟨ε, fun m y z ↦ ?_⟩
  have h : -(zhatUnitsMap E ε * ((m : 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] D.xi *
      (star ((↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (z i)) ⬝ᵥ
        (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (y i))))) =
      algebraMap E 𝔸ᶠ[E] (-(m • (D.xi * (star z ⬝ᵥ Y.formMatrix *ᵥ y)))) := by
    rw [map_neg, map_nsmul, map_mul, hε, nsmul_eq_mul]
    ring
  rw [h, finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply, fourierChar_apply',
    ContinuousLinearMap.riemannForm_swap, periodPoint_apply, periodPoint_apply,
    Y.riemannForm_periodMap_vecEmbedding, map_neg, map_nsmul, nsmul_eq_mul]
  push_cast
  ring_nf

/-- For `l ∈ Λ_0`, `exp (πi E_B (β₁ l, l)) = exp (πi E_B (β l, l))`: the two differ by
`(#T - 1) E_B (β l, l)`, an even integer. -/
theorem circleExp_riemannForm_scalarAction_rescaledBeta
    {l : V} (hl : l ∈ Y.periodLattice) :
    Circle.exp (Real.pi * Y.form.riemannForm
        (Y.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) l) =
      Circle.exp (Real.pi * Y.form.riemannForm
        (Y.scalarAction (algebraMap (𝓞 E) E D.beta) l) l) := by
  obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
    (Y.latticeOver_le_dualSubmodule_periodLattice bot_le
      (Y.scalarAction_mem_periodLattice D.beta hl)) hl
  obtain ⟨t, ht⟩ := D.odd_natCard_dualTorsion
  rw [Y.scalarAction_rescaledBeta_eq_sub, map_sub, LinearMap.sub_apply]
  simp only [map_nsmul, LinearMap.smul_apply, ContinuousLinearMap.riemannForm_self, nsmul_eq_mul,
    mul_zero, sub_zero]
  rw [hk, ht]
  have h : Real.pi * (((2 * t + 1 : ℕ) : ℝ) * k) = 2 * Real.pi * ((t * k : ℤ) : ℝ) +
      Real.pi * k := by
    push_cast
    ring
  rw [h, Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul]

end TauCeti.PolarizedPeriodMap
