/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
public import TauCeti.NumberTheory.ModularForms.QExpansion.CuspAlgebra
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
# Elliptic curves over the functions meromorphic at `i∞`

For a real number `h`, let `A` be the algebra of holomorphic functions on the upper half-plane of
period `h` whose cusp function is meromorphic
(`TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra`). A Weierstrass curve over `A` is a
family of Weierstrass curves over `ℂ`, one for each point of the upper half-plane. An element of `A`
is determined by its values, and it is a unit as soon as it has no zeros. So the following
properties hold over `A` exactly when they hold at every point of the upper half-plane.

## Main results

In the namespace `TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra`:

* `isElliptic_iff_forall_eval`: a Weierstrass curve over `A` is an elliptic curve.
* `equation_iff_forall_eval`: two elements of `A` are the coordinates of a point of the curve.
* `isOfExactOrder_affineSection_iff_forall_eval`: a section of an elliptic curve over `A`, given by
  affine coordinates, has exact order `N ≥ 1`.
-/

public section

open UpperHalfPlane WeierstrassCurve

namespace TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra

variable {h : ℝ} (W : WeierstrassCurve (periodicCuspMeromorphicSubalgebra h))

/-- A Weierstrass curve over the algebra is an elliptic curve exactly when its fibre at every point
of the upper half-plane is one. -/
theorem isElliptic_iff_forall_eval : W.IsElliptic ↔
    ∀ z : ℍ, (W.map (eval (h := h) z : periodicCuspMeromorphicSubalgebra h →+* ℂ)).IsElliptic := by
  simp only [isElliptic_iff, WeierstrassCurve.map_Δ, isUnit_iff, isUnit_iff_ne_zero,
    RingHom.coe_coe]

/-- Two elements of the algebra satisfy the equation of a Weierstrass curve exactly when their
values satisfy that of the fibre at every point of the upper half-plane. -/
theorem equation_iff_forall_eval {x y : periodicCuspMeromorphicSubalgebra h} :
    W.toAffine.Equation x y ↔
      ∀ z : ℍ, (W.map
        (eval (h := h) z : periodicCuspMeromorphicSubalgebra h →+* ℂ)).toAffine.Equation
          (eval z x) (eval z y) := by
  refine ⟨fun H z ↦ H.map _, fun H ↦ (Affine.equation_iff _ _).mpr (ext_eval fun z ↦ ?_)⟩
  simpa only [Affine.equation_iff, map_add, map_mul, map_pow, map_a₁, map_a₂, map_a₃, map_a₄,
    map_a₆, RingHom.coe_coe] using H z

/-- **Sections of exact order `N`.** Let `N ≥ 1`. A section of an elliptic curve over the algebra,
given by affine coordinates `x` and `y`, has exact order `N` exactly when the point `(x(z), y(z))`
of the fibre at `z` has order `N` for every `z` in the upper half-plane. -/
theorem isOfExactOrder_affineSection_iff_forall_eval [W.IsElliptic]
    {x y : periodicCuspMeromorphicSubalgebra h} (hxy : W.toAffine.Equation x y) {N : ℕ}
    [NeZero N] :
    W.toEllipticCurveGeom.IsOfExactOrder (W.affineSection hxy) N ↔
      ∀ z : ℍ, ∃ hns : (W.map
        (eval (h := h) z : periodicCuspMeromorphicSubalgebra h →+* ℂ)).toAffine.Nonsingular
          (eval z x) (eval z y), addOrderOf (Affine.Point.some _ _ hns) = N := by
  have hns (z : ℍ) := Affine.equation_iff_nonsingular.mp ((equation_iff_forall_eval W).mp hxy z)
  have key (z : ℍ) (n : ℕ) :
      eval z ((W.ΨSq n).eval x) = 0 ↔ addOrderOf (Affine.Point.some _ _ (hns z)) ∣ n := by
    have H := (W.ΨSq n).eval_map_apply
      (f := (eval (h := h) z : periodicCuspMeromorphicSubalgebra h →+* ℂ)) x
    rw [← map_ΨSq, RingHom.coe_coe] at H
    rw [← H, eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ (hns z) n, zsmul_fromAffine_eq_zero_iff,
      addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [isOfExactOrder_affineSection_iff _ (isUnit_iff.mpr fun z ↦ by simp [NeZero.ne N])]
  have h0 : (W.ΨSq N).eval x = 0 ↔
      ∀ z, addOrderOf (Affine.Point.some _ _ (hns z)) ∣ N :=
    ⟨fun H z ↦ (key z N).mp (by rw [H, map_zero]), fun H ↦ ext_eval fun z ↦ by
      rw [map_zero, key]
      exact H z⟩
  simp only [h0, isUnit_iff, Ne, key, hns, exists_true_left]
  refine ⟨fun ⟨H, H'⟩ z ↦ ?_, fun H ↦ ⟨fun z ↦ (H z).dvd, fun n hn hnN z ↦ ?_⟩⟩
  · by_contra hne
    exact H' _ (Nat.pos_of_dvd_of_pos (H z) (NeZero.pos N))
      ((Nat.le_of_dvd (NeZero.pos N) (H z)).lt_of_ne hne) z dvd_rfl
  · rw [H z]
    exact Nat.not_dvd_of_pos_of_lt hn hnN

end TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra
