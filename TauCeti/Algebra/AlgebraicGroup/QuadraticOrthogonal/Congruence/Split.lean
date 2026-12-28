/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Congruence.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.FlatLocallySplit

/-!
# Conjugation of points of `O(q)` by a splitting of `q`

Let `q` be a quadratic form on `R^{2n}` and `P ∈ GL_{2n}(A)` a matrix splitting `q` over an
`R`-algebra `A` (`QuadraticForm.IsSplitting`), so that `P` carries `q_A` to the
standard split form `q_{2n}`. Conjugation `g ↦ P g P⁻¹` is then an isomorphism from the `A`-points
of the orthogonal group scheme `O(q)` to those of `O(q_{2n})`
(`TauCeti.QuadraticOrthogonal.splitConj`).
Two splittings of `q` over `A` differ by a point of `O(q_{2n})`
(`QuadraticForm.IsSplitting.mul_inv_mem_pointsSubgroup`).

## Main definitions

* `TauCeti.QuadraticOrthogonal.splitConj`: conjugation by a matrix splitting `q` over `A`, as an
  isomorphism from the `A`-points of `O(q)` to those of `O(q_{2n})`. It is the case of the split
  form of `TauCeti.QuadraticOrthogonal.pointsConjMulEquiv`
  (`TauCeti.QuadraticOrthogonal.splitConj_def`).

## Main results

* `TauCeti.QuadraticOrthogonal.coe_pointsMulEquiv_splitConj`: the matrix of `splitConj hP p` is
  `P g P⁻¹`, for `g` the matrix of `p`, and `coe_pointsMulEquiv_splitConj_symm` describes the
  inverse.
* `TauCeti.QuadraticOrthogonal.mapValue_splitConj`: conjugation by a splitting is natural in the
  value algebra.
-/

public section

open Matrix
open QuadraticForm (IsSplitting)
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} {q : QuadraticForm R (Fin (2 * n) → R)}
  {A : Type w} [CommRing A] [Algebra R A]

/-- **Two splittings of `q` over `A` differ by a point of the split orthogonal group**: if `P` and
`P'` split `q`, then `P' P⁻¹` preserves the split form. -/
theorem _root_.QuadraticForm.IsSplitting.mul_inv_mem_pointsSubgroup
    {P P' : GL (Fin (2 * n)) A} (hP : IsSplitting q P) (hP' : IsSplitting q P') :
    P' * P⁻¹ ∈ pointsSubgroup R (2 * n) (splitForm R (2 * n)) A := by
  rw [mem_pointsSubgroup_iff]
  intro x
  rw [Units.val_mul, ← mulVec_mulVec, hP'.baseChangeForm_splitForm_mulVec,
    ← hP.baseChangeForm_splitForm_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- **Conjugation by a splitting**: if `P` splits `q` over `A`, then `g ↦ P g P⁻¹` is an isomorphism
from the `A`-points of `O(q)` to those of the split orthogonal group `O(q_{2n})`. -/
noncomputable def splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A) ≃*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (CommAlgCat.of R A) :=
  pointsConjMulEquiv P hP.baseChangeForm_splitForm_mulVec

/-- Conjugation by a splitting is `TauCeti.QuadraticOrthogonal.pointsConjMulEquiv` at the split
form. -/
theorem splitConj_def {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    splitConj hP = pointsConjMulEquiv P hP.baseChangeForm_splitForm_mulVec :=
  (rfl)

/-- The matrix of `splitConj hP p` is `P g P⁻¹`, for `g` the matrix of `p`. -/
@[simp]
theorem coe_pointsMulEquiv_splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A (splitConj hP p) : GL (Fin (2 * n)) A) =
      P * pointsMulEquiv R (2 * n) q A p * P⁻¹ :=
  coe_pointsMulEquiv_pointsConjMulEquiv _ _ _

/-- The matrix of `(splitConj hP).symm p` is `P⁻¹ g P`, for `g` the matrix of `p`. -/
@[simp]
theorem coe_pointsMulEquiv_splitConj_symm {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R (2 * n) q A ((splitConj hP).symm p) : GL (Fin (2 * n)) A) =
      P⁻¹ * pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p * P :=
  coe_pointsMulEquiv_pointsConjMulEquiv_symm _ _ _

/-- Conjugation by a splitting is natural in the value algebra. -/
theorem mapValue_splitConj {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) φ
        (splitConj hP p) =
      splitConj (hP.map φ) (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) :=
  mapValue_pointsConjMulEquiv _ _ _ _

end TauCeti.QuadraticOrthogonal
