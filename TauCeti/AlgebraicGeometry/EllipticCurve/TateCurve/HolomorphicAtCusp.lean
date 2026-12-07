/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm.Meromorphic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion

/-!
# Holomorphy at the cusp

Over the Laurent series `ℤ⸨q⸩` the Tate curve is elliptic, so every meromorphic modular form
`f ∈ ℤ[a₁, a₂, a₃, a₄, a₆][Δ⁻¹]` (`WeierstrassCurve.IsMeromorphicModularForm`) has a Tate expansion,
its value under the classifying homomorphism of `tateCurve.baseChange ℤ⸨X⸩`. This file proves that
the integral modular forms are exactly the meromorphic modular forms that are *holomorphic at the
cusp*, those whose Tate expansion has no pole at `q = 0`
(`WeierstrassCurve.IsMeromorphicModularForm.specializeElliptic_tateCurve_mem_range_iff`). In
particular a meromorphic modular form of negative weight that is holomorphic at the cusp vanishes
(`WeierstrassCurve.IsMeromorphicModularForm.eq_zero_of_specializeElliptic_tateCurve_mem_range`). So
among the meromorphic modular forms, the Hopf-algebroid form of the sections of the powers of the
Hodge line on the stack of smooth curves, the integral ones, the sections on the stack of stable
curves, are cut out by the condition at the cusp; without it, `Δ⁻¹`, with Tate expansion
`q⁻¹ + 24 + ⋯`, would be admitted (`TauCeti.tateCurve_Δ_inv_notMem_range_algebraMap`).

The proof writes `f = p Δ⁻ⁿ` with `p` an integral modular form
(`WeierstrassCurve.isMeromorphicModularForm_iff`). As the Tate discriminant is `q` times a unit of
`ℤ⟦q⟧`, holomorphy says that the Tate expansion of `p` is divisible by `qⁿ`, and then `p` is `Δⁿ`
times an integral modular form (`WeierstrassCurve.IsIntegralModularForm.exists_eq_Δ_pow_mul`).

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne, *Courbes elliptiques : formulaire d'après J. Tate*, in *Modular functions of one
  variable IV*, Lecture Notes in Math. 476, Springer, 1975.
-/

public section

open PowerSeries TauCeti IsLocalization.Away
open scoped LaurentSeries

namespace WeierstrassCurve

open Universal

variable {k : ℤ} {f : EllipticRing}

/-- The value of a polynomial in the Weierstrass coefficients on the Tate curve over `ℤ⸨q⸩` is its
Tate expansion in `ℤ⟦q⟧`, viewed as a Laurent series. -/
theorem specialize_tateCurve_baseChange (p : MvPolynomial Coeff ℤ) :
    (tateCurve.baseChange ℤ⸨X⸩).specialize p = algebraMap _ _ (tateCurve.specialize p) := by
  rw [baseChange, specialize_map, RingHom.comp_apply]

/-- **Holomorphy at the cusp.** A meromorphic modular form `f` of weight `k` is the image of an
integral modular form, necessarily of weight `k` when `f ≠ 0`, exactly when its Tate expansion in
`ℤ⸨q⸩` is a power series in `q`. -/
theorem IsMeromorphicModularForm.specializeElliptic_tateCurve_mem_range_iff
    (hf : IsMeromorphicModularForm k f) :
    (tateCurve.baseChange ℤ⸨X⸩).specializeElliptic f ∈ Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩) ↔
      ∃ p, IsIntegralModularForm k.toNat p ∧ f = algebraMap _ _ p := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, ?_⟩
  · obtain ⟨m, n, p, rfl, hp, rfl⟩ := isMeromorphicModularForm_iff.mp hf
    -- The Tate expansion of `p` is `Δ(q)ⁿ P`, hence divisible by `qⁿ`.
    have hΔ' : (((tateCurve.baseChange ℤ⸨X⸩).Δ' : ℤ⸨X⸩ˣ) : ℤ⸨X⸩) =
        algebraMap _ _ tateCurve.Δ := by
      rw [coe_Δ', baseChange, map_Δ]
    rw [map_mul, map_pow, specializeElliptic_algebraMap, specializeElliptic_invSelf,
      specialize_tateCurve_baseChange] at hP
    have hpP : tateCurve.specialize p = tateCurve.Δ ^ n * P := by
      refine IsLocalization.injective ℤ⸨X⸩
        (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := ℤ))) ?_
      rw [map_mul, map_pow, hP, ← hΔ', mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    obtain ⟨u, -, -, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
    obtain ⟨p', hp', rfl⟩ := hp.exists_eq_Δ_pow_mul ⟨u ^ n * P, by rw [hpP, hΔ, mul_pow, mul_assoc]⟩
    have hf' : algebraMap _ EllipticRing (curve.Δ ^ n * p') * invSelf curve.Δ ^ n =
        algebraMap _ _ p' := by
      rw [map_mul, map_pow, mul_right_comm, ← mul_pow, mul_invSelf, one_pow, one_mul]
    rw [hf'] at hf ⊢
    by_cases h0 : algebraMap _ EllipticRing p' = 0
    · exact ⟨0, isIntegralModularForm_zero _, by rw [h0, map_zero]⟩
    · have := hf.inj_right h0 (isMeromorphicModularForm_algebraMap_iff.mpr hp')
      exact ⟨p', by rwa [show (m - 12 * n : ℤ).toNat = m - 12 * n by omega], rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨tateCurve.specialize p, by
      rw [specializeElliptic_algebraMap, specialize_tateCurve_baseChange]⟩

/-- **Holomorphic modular forms of negative weight vanish.** A meromorphic modular form of
negative weight whose Tate expansion has no pole at the cusp is zero. -/
theorem IsMeromorphicModularForm.eq_zero_of_specializeElliptic_tateCurve_mem_range
    (hf : IsMeromorphicModularForm k f) (hk : k < 0)
    (h : (tateCurve.baseChange ℤ⸨X⸩).specializeElliptic f ∈ Set.range (algebraMap ℤ⟦X⟧ ℤ⸨X⸩)) :
    f = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf.specializeElliptic_tateCurve_mem_range_iff.mp h
  by_contra h0
  have := hf.inj_right h0 (isMeromorphicModularForm_algebraMap_iff.mpr hp)
  omega

end WeierstrassCurve
