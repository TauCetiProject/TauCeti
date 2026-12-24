/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.Theta.Coordinates
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar.CyclotomicCharacter

/-!
# The Weil pairing of a polarized period map, through the adelic character

For a polarized period map `Y` for `g`, there is a unit `ε` of `Ô_ℚ` such that the phase
`exp (2πi m E_B (Q z, Q y))` of the Riemann form on period points is
`ψ_f (-ε m ξ (g⁻¹ z)ᴴ (g⁻¹ y))` for all `m`, `y` and `z`
(`TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`). This computes the Weil
pairing of the full level structure of a model on `Y`. For a ring map `κ : O →+* ℂ` from an
integrally closed domain with fraction field `ℂ`, the action of `κ` on these phases, which are roots
of unity at torsion classes, is multiplication by a unit of `Ô_ℚ` inside `ψ_f`
(`TauCeti.PolarizedPeriodMap.exists_zhatUnit_forall_exists_circleExp_riemannForm`). On the period
lattice `Λ_0`, the phase `exp (πi E_B (β₁ l, l))` of the rescaled element `β₁` of `D` agrees with
that of `β` (`TauCeti.PolarizedPeriodMap.circleExp_riemannForm_scalarAction_rescaledBeta`).

## Main results

* `TauCeti.PolarizedPeriodMap.exists_circleExp_riemannForm_periodPoint`: the Riemann form on
  period points, through `ψ_f`.
* `TauCeti.PolarizedPeriodMap.exists_zhatUnit_forall_exists_circleExp_riemannForm`: the action of
  a ring map to `ℂ` on the phases of the Riemann form at torsion classes.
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
  obtain ⟨ε, hε⟩ := Y.exists_finiteAdeleAddChar_eq_fourierChar_riemannForm
  refine ⟨ε, fun m y z ↦ ?_⟩
  rw [show ∀ c w : 𝔸ᶠ[E], -(c * ((m : 𝔸ᶠ[E]) * w)) = (-(m : ℤ)) • (c * w) from fun c w ↦ by
      rw [neg_smul, natCast_zsmul, nsmul_eq_mul]; ring,
    AddChar.map_zsmul_eq_zpow, ← mul_assoc, hε, ← AddChar.map_zsmul_eq_zpow,
    ContinuousLinearMap.riemannForm_swap, Real.fourierChar_apply']
  congr 1
  simp only [Int.cast_neg, Int.cast_natCast, zsmul_eq_mul]
  ring

/-- **The Weil pairing of a polarized period map, on roots of unity.** Let `O` be an integrally
closed domain with fraction field `ℂ`. For `κ : O →+* ℂ` there is a unit `ε` of `Ô_ℚ` such that for
classes `[y]`, `[z]` killed by `k` some `c : O` has image in `ℂ` the phase
`exp (2πi k E_B (a_[z], a_[y]))`, for the points `a_t` of `Y` over the classes `t`, and
`κ c = ψ_f (ε k ξ zᴴ y)`. -/
theorem exists_zhatUnit_forall_exists_circleExp_riemannForm {O : Type*} [CommRing O] [IsDomain O]
    [Algebra O ℂ] [IsIntegrallyClosed O] [IsFractionRing O ℂ] (κ : O →+* ℂ) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ (k : ℕ) (y z : n → 𝔸ᶠ[E]), k • adelicClass y = 0 →
      k • adelicClass z = 0 → ∃ c : O,
        algebraMap O ℂ c = Circle.exp (2 * π * (k * Y.form.riemannForm
          (Y.liftPoint (adelicClass z)) (Y.liftPoint (adelicClass y)))) ∧
        (κ c : ℂ) = finiteAdeleAddChar E (zhatUnitsMap E ε *
          (k * (algebraMap E 𝔸ᶠ[E] D.xi * (star z ⬝ᵥ y)))) := by
  obtain ⟨εf, hεf⟩ := Y.exists_circleExp_riemannForm_periodPoint
  obtain ⟨εκ, hεκ⟩ := exists_zhatUnit_forall_exists_finiteAdeleAddChar E κ
  refine ⟨-(εκ * εf), fun k y z hy hz ↦ ?_⟩
  obtain ⟨y', hy', hya⟩ := Y.exists_periodPoint_eq_liftPoint (adelicClass y)
  obtain ⟨z', hz', hza⟩ := Y.exists_periodPoint_eq_liftPoint (adelicClass z)
  set gy := (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (y' i)
  set gz := (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (z' i)
  obtain ⟨c, hc, hκc⟩ := hεκ (-(zhatUnitsMap E εf * ((k : 𝔸ᶠ[E]) *
    (algebraMap E 𝔸ᶠ[E] D.xi * (star gz ⬝ᵥ gy)))))
  refine ⟨c, ?_, ?_⟩
  · rw [hc, ← hya, ← hza, ← hεf k y' z']
  -- `g⁻¹ y'` and `g⁻¹ z'` differ from `y` and `z` by integral vectors
  have hu : -((zhatUnitsMap E εκ : 𝔸ᶠ[E]) * zhatUnitsMap E εf) ∈ integralAdeles (𝓞 E) E :=
    neg_mem (mul_mem (zhatUnitsMap_mem_integralAdeles εκ) (zhatUnitsMap_mem_integralAdeles εf))
  have key := D.finiteAdeleAddChar_mul_xi_dotProduct_add hu k
    (fun i ↦ by simpa only [nsmul_eq_mul] using nsmul_mk_comp_eq_zero_iff.1 hy i)
    (fun i ↦ by simpa only [nsmul_eq_mul] using nsmul_mk_comp_eq_zero_iff.1 hz i)
    ((g.torsionClass_eq_adelicClass_iff _ _).1 hy')
    ((g.torsionClass_eq_adelicClass_iff _ _).1 hz')
  rw [add_sub_cancel, add_sub_cancel] at key
  have e1 : (zhatUnitsMap E εκ : 𝔸ᶠ[E]) * -(zhatUnitsMap E εf * ((k : 𝔸ᶠ[E]) *
      (algebraMap E 𝔸ᶠ[E] D.xi * (star gz ⬝ᵥ gy)))) =
      -((zhatUnitsMap E εκ : 𝔸ᶠ[E]) * zhatUnitsMap E εf) * ((k : 𝔸ᶠ[E]) *
        (algebraMap E 𝔸ᶠ[E] D.xi * (star gz ⬝ᵥ gy))) := by
    ring
  have e2 : (zhatUnitsMap E (-(εκ * εf)) : 𝔸ᶠ[E]) =
      -((zhatUnitsMap E εκ : 𝔸ᶠ[E]) * zhatUnitsMap E εf) := by
    simp [coe_zhatUnitsMap]
  rw [hκc, e1, e2, key]

/-- For `l ∈ Λ_0`, `exp (πi E_B (β₁ l, l)) = exp (πi E_B (β l, l))`. -/
theorem circleExp_riemannForm_scalarAction_rescaledBeta
    {l : V} (hl : l ∈ Y.periodLattice) :
    Circle.exp (Real.pi * Y.form.riemannForm
        (Y.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) l) l) =
      Circle.exp (Real.pi * Y.form.riemannForm
        (Y.scalarAction (algebraMap (𝓞 E) E D.beta) l) l) := by
  -- the two arguments differ by `(#T - 1) E_B (β l, l)`, an even integer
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
