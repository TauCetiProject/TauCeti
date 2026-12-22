/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Endomorphisms and invariant differentials

Pullback of the invariant differential defines a ring homomorphism from the endomorphism ring of
an elliptic curve to its ground field. In characteristic zero this homomorphism is injective,
since every nonzero isogeny is separable. The degree and dual-isogeny relation show that every
scalar in its image is integral over the integers. Over the rationals these scalars are therefore
integers, so every endomorphism defined over the rationals is multiplication by a unique integer.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.5 and III.6.
-/

public section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The action of an elliptic-curve endomorphism on the invariant differential line, as a
ring homomorphism to the ground field. The scalar is the linear coefficient of its formal
series. -/
noncomputable def endDifferentialRingHom : Hom W.toAffine W.toAffine →+* F where
  toFun f := PowerSeries.coeff 1 f.formalSeries
  map_zero' := by simp
  map_one' := by simp [Hom.one_def]
  map_add' f g := by
    apply smul_left_injective F (invariantDifferential_ne_zero W.toAffine)
    dsimp only
    rw [← Hom.pullbackDifferential_invariantDifferential_eq_smul, add_smul,
      ← Hom.pullbackDifferential_invariantDifferential_eq_smul,
      ← Hom.pullbackDifferential_invariantDifferential_eq_smul,
      Hom.pullbackDifferential_add_invariantDifferential]
  map_mul' f g := by
    apply smul_left_injective F (invariantDifferential_ne_zero W.toAffine)
    dsimp only
    rw [← Hom.pullbackDifferential_invariantDifferential_eq_smul, Hom.mul_def,
      Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      Hom.pullbackDifferential_invariantDifferential_eq_smul f, map_smul,
      Hom.pullbackDifferential_invariantDifferential_eq_smul g, smul_smul]

/-- The differential scalar is the linear coefficient of the induced formal series. -/
@[simp]
theorem endDifferentialRingHom_apply (f : Hom W.toAffine W.toAffine) :
    endDifferentialRingHom W f = PowerSeries.coeff 1 f.formalSeries := (rfl)

/-- In characteristic zero an endomorphism is determined by its differential scalar. -/
theorem endDifferentialRingHom_injective [CharZero F] :
    Function.Injective (endDifferentialRingHom W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · rfl
  · exfalso
    have h := Hom.pullbackDifferential_invariantDifferential_eq_smul (Hom.ofIsogeny φ)
    rw [← endDifferentialRingHom_apply, hf, zero_smul, Hom.pullbackDifferential_ofIsogeny] at h
    exact (ne_zero_of_pullbackDifferential_eq_smul φ (by simpa using h)) rfl

/-- The differential scalar of any endomorphism is an algebraic integer, by the quadratic
relation between the endomorphism, its trace and its degree. -/
theorem isIntegral_endDifferentialRingHom (f : Hom W.toAffine W.toAffine) :
    IsIntegral ℤ (endDifferentialRingHom W f) := by
  let t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C (f.degree : ℤ),
    by monicity!, ?_⟩
  have h := congrArg (endDifferentialRingHom W) (Hom.mul_self_eq_polar_smul_sub_degree f)
  rw [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_zsmul, _root_.map_one] at h
  simp only [zsmul_eq_mul, mul_one] at h
  dsimp only [t]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]
  linear_combination h

/-- All endomorphisms of an elliptic curve defined over the rationals are multiplication by
unique integers, including for curves with geometric complex multiplication. -/
theorem bijective_intCast_hom (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom E.toAffine E.toAffine)) := by
  refine ⟨Int.cast_injective, fun f ↦ ?_⟩
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_endDifferentialRingHom E f)
  refine ⟨n, endDifferentialRingHom_injective E ?_⟩
  simpa only [Int.coe_castRingHom, map_intCast, algebraMap_int_eq] using hn

end WeierstrassCurve
