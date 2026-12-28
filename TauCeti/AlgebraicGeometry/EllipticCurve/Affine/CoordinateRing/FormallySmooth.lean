/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-!
# Singular points obstruct formal smoothness

If a Weierstrass model `W` over a commutative ring `R` has a singular point with coordinates in
some nontrivial `R`-algebra `B`, then its affine coordinate ring `R[W]` is not formally smooth
over `R`.

The obstruction is a tangent vector that does not lift. At a singular point `(x, y)` the equation
has no constant or linear terms: it reads
`(Y - y)² + a₁ (X - x) (Y - y) = (X - x)³ + (3 x + a₂) (X - x)²`. Over `C = B[t] ⧸ (t³)` the point
`(x, y + t)` is therefore a solution modulo the square-zero ideal `(t²)`, but every lift
`(x + c t², y + t + d t²)` to `C` would force `t² = 0`.

This is the algebraic input to the converse of `WeierstrassCurve.smooth_projModelOver`: a
Weierstrass model whose projective model is smooth over the base has unit discriminant.

## Main results

* `WeierstrassCurve.Affine.not_formallySmooth_coordinateRing_of_isSingular`: a singular point over
  a nontrivial algebra rules out formal smoothness of the coordinate ring.
* `WeierstrassCurve.Affine.isElliptic_of_formallySmooth_coordinateRing`: formal smoothness of the
  affine coordinate ring implies that the discriminant is a unit.

## References

* Stacks Project, Tag 00TI (formal smoothness by infinitesimal lifting).
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.
-/

public section

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}

/-- At a singular point over an `R`-algebra containing `t` with `t³ = 0` and `t² ≠ 0`,
no point of the form `(x + c t², y + t + d t²)` satisfies the equation. This is the obstruction
used below to rule out formal smoothness of the coordinate ring. -/
private theorem not_equation_of_isSingular_of_pow_three_eq_zero
    {C : Type*} [CommRing C] [Algebra R C] {x y t : C} (h : (W⁄C).toAffine.IsSingular x y)
    (ht : t ^ 3 = 0) (ht' : t ^ 2 ≠ 0) (c d : C) :
    ¬ (W⁄C).toAffine.Equation (x + c * t ^ 2) (y + t + d * t ^ 2) := by
  rw [equation_iff_of_isSingular h]
  have hy_sub : y + t + d * t ^ 2 - y = t + d * t ^ 2 := by ring
  rw [add_sub_cancel_left, hy_sub]
  have hy : (t + d * t ^ 2) ^ 2 = t ^ 2 := by
    linear_combination (2 * d + d ^ 2 * t) * ht
  have hxy : c * t ^ 2 * (t + d * t ^ 2) = 0 := by
    linear_combination (c + c * d * t) * ht
  have hx2 : (c * t ^ 2) ^ 2 = 0 := by
    linear_combination c ^ 2 * t * ht
  have hx3 : (c * t ^ 2) ^ 3 = 0 := by
    rw [pow_succ, hx2, zero_mul]
  have hmixed : (W⁄C).a₁ * (c * t ^ 2) * (t + d * t ^ 2) = 0 := by
    rw [mul_assoc, hxy, mul_zero]
  simpa only [hy, hmixed, hx2, hx3, mul_zero, add_zero, zero_add] using ht'

/-- **A singular point obstructs formal smoothness.** If the base change of `W` to a nontrivial
`R`-algebra `B` has a singular point, then the coordinate ring `R[W]` is not formally smooth
over `R`. -/
theorem not_formallySmooth_coordinateRing_of_isSingular {B : Type*} [CommRing B] [Nontrivial B]
    [Algebra R B] {x y : B} (h : (W⁄B).toAffine.IsSingular x y) :
    ¬ Algebra.FormallySmooth R W.CoordinateRing := by
  let C := AdjoinRoot (X ^ 3 : B[X])
  let t : C := AdjoinRoot.root (X ^ 3 : B[X])
  have ht : t ^ 3 = 0 := AdjoinRoot.root_X_pow_pow (R := B) 3
  have ht' : t ^ 2 ≠ 0 := by
    dsimp only [t]
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 3) (monic_X_pow 2).ne_zero
      (by simp)
  have h := h.baseChange (IsScalarTower.toAlgHom R B C)
  intro hW
  let I : Ideal C := Ideal.span {t ^ 2}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot]
    linear_combination t * ht
  have htI : (Ideal.Quotient.mk I t) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  -- the tangent vector `(x, y + t)` is a point modulo `I`
  have hE : (W⁄(C ⧸ I)).toAffine.Equation (Ideal.Quotient.mk I (algebraMap B C x))
      (Ideal.Quotient.mk I (algebraMap B C y) + Ideal.Quotient.mk I t) := by
    rw [equation_iff_of_isSingular (h.baseChange (IsScalarTower.toAlgHom R C (C ⧸ I)))]
    simp [htI]
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective R W.CoordinateRing I hI
    (CoordinateRing.evalAlgHom hE)
  have hmem (z : W.CoordinateRing) (w : C)
      (hz : Ideal.Quotient.mk I (ψ z) = Ideal.Quotient.mk I w) : ∃ c, ψ z = w + c * t ^ 2 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hz)
    exact ⟨c, by rw [hc]; ring⟩
  obtain ⟨c, hc⟩ := hmem (AdjoinRoot.of W.polynomial X) (algebraMap B C x) <| by
    simpa using congr($hψ (AdjoinRoot.of W.polynomial X))
  obtain ⟨d, hd⟩ := hmem (AdjoinRoot.root W.polynomial) (algebraMap B C y + t) <| by
    simpa using congr($hψ (AdjoinRoot.root W.polynomial))
  exact not_equation_of_isSingular_of_pow_three_eq_zero h ht ht' c d
    (hc ▸ hd ▸ CoordinateRing.equation_of_algHom ψ)

/-- Formal smoothness of the affine coordinate ring over the base forces the discriminant to be
a unit. Otherwise an algebraic closure of a residue field supplies a singular point. -/
theorem isElliptic_of_formallySmooth_coordinateRing
    [Algebra.FormallySmooth R W.CoordinateRing] : W.IsElliptic := by
  refine ⟨?_⟩
  by_contra hΔ
  obtain ⟨m, hm, hΔm⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top hΔ)
  have hk : (W⁄(AlgebraicClosure m.ResidueField)).Δ = 0 := by
    rw [Affine.baseChange, WeierstrassCurve.baseChange]
    simp [IsScalarTower.algebraMap_apply R m.ResidueField (AlgebraicClosure m.ResidueField),
      Ideal.algebraMap_residueField_eq_zero.mpr (hΔm (Ideal.mem_span_singleton_self _))]
  obtain ⟨x, y, h⟩ :=
    exists_isSingular_of_Δ_eq_zero (W⁄(AlgebraicClosure m.ResidueField)).toAffine hk
  exact not_formallySmooth_coordinateRing_of_isSingular h inferInstance

end WeierstrassCurve.Affine
