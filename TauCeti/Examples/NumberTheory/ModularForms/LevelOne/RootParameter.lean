/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.ChangeParameter
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Ramified changes of cusp parameter

Under `q = t²` the discriminant starts with `t² - 24 t⁴`. Both choices of square root
give the same Laurent series, with zero constant term. Over the integers, the substitution
`q = t²(1+t)` also detects holomorphy of the unmarked Tate expansion.
-/

open UpperHalfPlane ModularForm TauCeti.ModularForm
open scoped LaurentSeries

example :
    let F := LaurentSeries.expand ℂ 2 (qExpansion 1 discriminant : ℂ⸨X⸩)
    F = (qExpansion 2 discriminant : ℂ⸨X⸩) ∧
      F.coeff 0 = 0 ∧ F.coeff 1 = 0 ∧ F.coeff 2 = 1 ∧
      F.coeff 3 = 0 ∧ F.coeff 4 = -24 ∧ F.coeff 5 = 0 ∧
      TauCeti.LaurentSeries.rescale (-1) F = F := by
  dsimp only
  have hF : LaurentSeries.expand ℂ 2 (qExpansion 1 discriminant : ℂ⸨X⸩) =
      (qExpansion 2 discriminant : ℂ⸨X⸩) := by
    simpa using (LaurentSeries.expand_coe (2 : ℕ+) (qExpansion 1 discriminant)).trans
      (congrArg (fun f : PowerSeries ℂ ↦ (f : ℂ⸨X⸩))
        (qExpansion_natCast_discriminant (N := 2)).symm)
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_of_lt (N := 2) (i := 0) (by decide)
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_of_lt (N := 2) (i := 1) (by decide)
  · rw [hF, PowerSeries.coeff_coe]
    simpa using qExpansion_natCast_discriminant_coeff_self (N := 2)
  · exact LaurentSeries.coeff_expand_of_not_dvd _ _ (by norm_num)
  · simpa [PowerSeries.coeff_coe, discriminant_qExpansion_coeff_two] using
      LaurentSeries.coeff_expand_mul 2 (qExpansion 1 discriminant : ℂ⸨X⸩) 2
  · exact LaurentSeries.coeff_expand_of_not_dvd _ _ (by norm_num)
  · exact TauCeti.LaurentSeries.rescale_expand_of_pow_eq_one (by norm_num) _

open TauCeti WeierstrassCurve PowerSeries
open scoped PowerSeries

-- A unit leading coefficient suffices even when the parameter has no integral square root.
example {k : ℤ} {f : Universal.EllipticRing} (hf : IsWeaklyHolomorphicModularForm k f) :
    ∃ σ : ℤ⸨X⸩ →+* ℤ⸨X⸩,
      (∀ p : ℤ⟦X⟧, σ p = ((p.subst ((X : ℤ⟦X⟧) ^ 2 * (1 + X)) : ℤ⟦X⟧) : ℤ⸨X⸩)) ∧
        (σ (((tateCurve.baseChange ℤ⸨X⸩).map
          (HahnSeries.mapRingHom (Int.castRingHom ℤ))).specializeElliptic f) ∈
          Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩) ↔
            ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p) := by
  let ψ : ℤ⟦X⟧ := X ^ 2 * (1 + X)
  have hψ : constantCoeff ψ = 0 := by simp [ψ]
  have hu : IsUnit (1 + X : ℤ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  let g := (algebraMap ℤ⟦X⟧ ℤ⸨X⸩).comp
    (PowerSeries.substAlgHom (R := ℤ) (.of_constantCoeff_zero' hψ)).toRingHom
  have hg : IsUnit (g X) := by
    simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.coe_substAlgHom, subst_X (.of_constantCoeff_zero' hψ), ψ, map_mul, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit X).pow 2).mul (hu.map _)
  let σ : ℤ⸨X⸩ →+* ℤ⸨X⸩ := IsLocalization.Away.lift X hg
  have hσ (p : ℤ⟦X⟧) : σ p = ((p.subst ψ : ℤ⟦X⟧) : ℤ⸨X⸩) := by
    simpa only [σ, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.coe_substAlgHom, LaurentSeries.coe_algebraMap] using
      (IsLocalization.Away.lift_eq (S := ℤ⸨X⸩) X hg p)
  refine ⟨σ, hσ, hf.map_specializeElliptic_tateCurve_mem_range_iff
    2 hu.unit σ ?_⟩
  simpa [ψ] using hσ

-- The cubic coefficient of the square would be twice a product of integers.
example (g : ℤ⟦X⟧) (hg : constantCoeff g = 0) :
    g ^ 2 ≠ (X : ℤ⟦X⟧) ^ 2 * (1 + X) := by
  intro h
  have hc := congrArg (coeff 3) h
  rw [coeff_X_pow_mul', pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i g * coeff j g)] at hc
  norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply, hg, mul_comm] at hc
  omega
