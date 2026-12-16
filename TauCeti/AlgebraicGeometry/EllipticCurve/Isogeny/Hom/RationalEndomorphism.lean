/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# Endomorphisms of elliptic curves over the rationals

The integer map `ℤ → End(W)` for an elliptic Weierstrass curve over `ℚ` is bijective,
even when the curve has geometric complex multiplication. The pullback of the invariant
differential determines an endomorphism in characteristic zero. Clearing the denominator of
its rational scalar makes a nonzero integer multiple of the endomorphism an integer. The
dual-isogeny quadratic identity, via `Hom.mem_range_of_zsmul_mem_range`, then makes the original
endomorphism an integer as well.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.5 and III.6.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₂.IsElliptic]

/-- In characteristic zero a morphism of elliptic curves is determined by the pullback of the
invariant differential. -/
theorem injective_pullbackDifferential_invariantDifferential [CharZero F] :
    Function.Injective (fun f : Hom W₁ W₂ =>
      f.pullbackDifferential (invariantDifferential W₂)) := by
  intro f g hfg
  have hzero : (f - g).pullbackDifferential (invariantDifferential W₂) = 0 := by
    rw [pullbackDifferential_sub_invariantDifferential]
    exact sub_eq_zero.mpr hfg
  rcases eq_zero_or_exists_ofIsogeny (f - g) with h | ⟨φ, h⟩
  · exact sub_eq_zero.mp h
  · rw [h, pullbackDifferential_ofIsogeny, ← zero_smul F (invariantDifferential W₁)] at hzero
    exact False.elim (φ.ne_zero_of_pullbackDifferential_eq_smul hzero rfl)

/-- Every endomorphism defined over `ℚ` of an elliptic Weierstrass curve over `ℚ` is
multiplication by a unique integer. -/
theorem intCast_bijective_rat (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom W W)) := by
  refine ⟨Int.cast_injective, fun f => ?_⟩
  obtain ⟨c, hc, -⟩ := f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul
  have hden : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
  have hscalar : (c.den : ℚ) * c = c.num := by
    rw [mul_comm, ← eq_div_iff hden, Rat.num_div_den]
  have hnum : (c.num : Hom W W) = c.num • id W := by rw [← one_def, zsmul_one]
  apply mem_range_of_zsmul_mem_range (ι := Int.castRingHom (Hom W W)) Int.cast_injective
    (Int.natCast_ne_zero.mpr c.den_ne_zero)
  refine ⟨c.num, injective_pullbackDifferential_invariantDifferential ?_⟩
  simp only [Int.coe_castRingHom, hnum, pullbackDifferential_zsmul_invariantDifferential,
    pullbackDifferential_id, LinearMap.id_apply, hc, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast,
    smul_smul, hscalar]

end TauCeti.Isogeny.Hom
