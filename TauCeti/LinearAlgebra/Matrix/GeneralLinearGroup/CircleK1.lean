/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.RingTheory.DedekindDomain.Circle

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Circle.RotationK1

/-!
# Nontriviality of `SK₁` for the algebraic circle over arbitrary rings mapping to `ℝ`

For a field `k` with `2 ≠ 0`, the coordinate ring `CircleRing k = k[x, y] ⧸ (x² + y² - 1)` of the
algebraic circle is a Dedekind domain (`TauCeti.CircleRing.instIsDedekindDomain`). Over any
commutative ring `k` admitting a ring homomorphism `k →+* ℝ` (for instance `k = ℤ`, `ℚ`, or `ℝ`),
its special Whitehead group `SK₁(CircleRing k)` does not vanish. For any commutative ring `k`, the
determinant-one rotation matrix

  `CircleRing.rotation (k := k) = !![x, -y; y, x] ∈ SL₂(CircleRing k)`

defines a class in `SK₁(CircleRing k)`. Over `ℝ`, this class is nontrivial
(`TauCeti.CircleRing.mk_rotation_ne_one`). Base change along `k →+* ℝ` (`TauCeti.CircleRing.map`)
then propagates nonvanishing from `ℝ` to `k`, and shows that the determinant homomorphism on
`K₁(CircleRing k)` is not injective.

## Main results

* `TauCeti.CircleRing.rotation_mul_transpose`: `CircleRing.rotation` is algebraically orthogonal.
* `TauCeti.CircleRing.map_rotation`: base change on `CircleRing` preserves `CircleRing.rotation`.
* `TauCeti.circle_rotation_not_stably_elementary`: the class of `CircleRing.rotation` in
  `TauCeti.AlgebraicK1 (CircleRing k)` is nontrivial when `k` admits `k →+* ℝ`.
* `TauCeti.circleRotation_notMem_elementarySubgroup`: no stabilization of `CircleRing.rotation` is
  elementary when `k` admits `k →+* ℝ`.
* `TauCeti.specialAlgebraicK1_circleRing_ne_bot`: `SK₁(CircleRing k) ≠ ⊥` when `k` admits `k →+* ℝ`.
* `TauCeti.not_det_circleRing_injective`: the determinant
  `K₁(CircleRing k) →* (CircleRing k)ˣ` is not injective when `k` admits `k →+* ℝ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Example 1.5.4 (p. 185).
-/

public section

open Matrix

namespace TauCeti

noncomputable section

namespace CircleRing

/-- `CircleRing.rotation` is algebraically orthogonal over `CircleRing k`. -/
theorem rotation_mul_transpose {k : Type*} [CommRing k] :
    (rotation (k := k) : Matrix (Fin 2) (Fin 2) (CircleRing k)) *
      (rotation (k := k) : Matrix (Fin 2) (Fin 2) (CircleRing k))ᵀ = 1 := by
  have hT : (rotation (k := k) : Matrix (Fin 2) (Fin 2) (CircleRing k))ᵀ =
      adjugate (rotation (k := k) : Matrix (Fin 2) (Fin 2) (CircleRing k)) := by
    rw [coe_rotation, Matrix.adjugate_fin_two_of, neg_neg]
    exact (Matrix.transposeᵣ_eq _).symm
  rw [hT, Matrix.mul_adjugate, (rotation (k := k)).prop, one_smul]

/-- Base change along `f : k →+* S` carries `CircleRing.rotation` over `k` to
`CircleRing.rotation` over `S`. -/
@[simp]
theorem map_rotation {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S) :
    SpecialLinearGroup.map (CircleRing.map f) (rotation (k := k)) = rotation (k := S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end CircleRing

/-- **The circle rotation has nontrivial class in algebraic `K₁`**: for any commutative ring
`k` admitting a ring homomorphism `k →+* ℝ` (such as `ℤ`, `ℚ`, or `ℝ`), `CircleRing.rotation`
represents a nontrivial class in `SK₁(CircleRing k)`. -/
theorem circle_rotation_not_stably_elementary {k : Type*} [CommRing k] (f : k →+* ℝ) :
    AlgebraicK1.mk (CircleRing k) 2
      (SpecialLinearGroup.toGL (CircleRing.rotation (k := k))) ≠ 1 := by
  intro h
  apply CircleRing.mk_rotation_ne_one
  have hmap := congrArg (AlgebraicK1.map (CircleRing.map f)) h
  rw [AlgebraicK1.map_mk, map_one] at hmap
  -- `AlgebraicK1.map_mk` produces `Units.map (CircleRing.map f).mapMatrix.toMonoidHom`, which is
  -- definitionally `GeneralLinearGroup.map (CircleRing.map f)`.
  rwa [← GeneralLinearGroup.map, ← SpecialLinearGroup.toGL_map, CircleRing.map_rotation f] at hmap

/-- **No identity stabilization of `CircleRing.rotation` is elementary** when `k` admits a ring
homomorphism `k →+* ℝ`. -/
theorem circleRotation_notMem_elementarySubgroup {k : Type*} [CommRing k] (f : k →+* ℝ)
    (N : ℕ) (hN : 2 ≤ N) :
    stabilizeGL (CircleRing k) hN (SpecialLinearGroup.toGL (CircleRing.rotation (k := k))) ∉
      elementarySubgroup (Fin N) (CircleRing k) := by
  intro hmem
  exact circle_rotation_not_stably_elementary f (AlgebraicK1.mk_eq_one_iff.2 ⟨N, hN, hmem⟩)

/-- `SK₁(CircleRing k)` is nontrivial whenever `k` admits a ring homomorphism `k →+* ℝ`: even
for a Dedekind domain such as `CircleRing ℚ` or `CircleRing ℝ`, `SK₁` need not vanish. -/
theorem specialAlgebraicK1_circleRing_ne_bot {k : Type*} [CommRing k] (f : k →+* ℝ) :
    specialAlgebraicK1 (CircleRing k) ≠ ⊥ := by
  intro hbot
  have hmem : AlgebraicK1.mk (CircleRing k) 2
        (SpecialLinearGroup.toGL (CircleRing.rotation (k := k))) ∈
      specialAlgebraicK1 (CircleRing k) :=
    AlgebraicK1.mk_mem_specialAlgebraicK1_iff.2 (SpecialLinearGroup.coeToGL_det _)
  rw [hbot, Subgroup.mem_bot] at hmem
  exact circle_rotation_not_stably_elementary f hmem

/-- The determinant homomorphism `K₁(CircleRing k) →* (CircleRing k)ˣ` is not injective
whenever `k` admits a ring homomorphism `k →+* ℝ`. -/
theorem not_det_circleRing_injective {k : Type*} [CommRing k] (f : k →+* ℝ) :
    ¬ Function.Injective (AlgebraicK1.det (CircleRing k)) := fun h ↦
  circle_rotation_not_stably_elementary f (h (by simp))

end

end TauCeti
