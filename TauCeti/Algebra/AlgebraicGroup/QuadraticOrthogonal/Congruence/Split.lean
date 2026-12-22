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
standard split form `q_{2n}`. Conjugation `g ↦ P g P⁻¹` then carries the `A`-points of the
orthogonal group scheme `O(q)` to those of `O(q_{2n})` (`TauCeti.QuadraticOrthogonal.splitConj`).
Two splittings of `q` over `A` differ by a point of `O(q_{2n})`
(`QuadraticForm.IsSplitting.mul_inv_mem_pointsSubgroup`).

## Main definitions

* `TauCeti.QuadraticOrthogonal.splitConj`: conjugation by a matrix splitting `q` over `A`, from the
  `A`-points of `O(q)` to those of `O(q_{2n})`.

## Main results

* `TauCeti.QuadraticOrthogonal.coe_pointsMulEquiv_splitConj`: the matrix of `splitConj hP p` is
  `P g P⁻¹`, for `g` the matrix of `p`.
* `TauCeti.QuadraticOrthogonal.mapValue_splitConj`: conjugation by a splitting is natural in the
  value algebra.
-/

public section

open Matrix
open QuadraticForm (IsSplitting isSplitting_iff)
open TauCeti.QuadraticForm (splitForm baseChangeForm_splitForm)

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
  rw [baseChangeForm_splitForm, Units.val_mul, ← mulVec_mulVec, isSplitting_iff.mp hP',
    ← isSplitting_iff.mp hP, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- **Conjugation by a splitting**: if `P` splits `q` over `A`, then `g ↦ P g P⁻¹` carries the
`A`-points of `O(q)` to those of the split orthogonal group `O(q_{2n})`. -/
noncomputable def splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (CommAlgCat.of R A) :=
  (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).symm.toMonoidHom.comp
    ((((MulAut.conj P).toMonoidHom.comp (pointsSubgroup R (2 * n) q A).subtype).codRestrict _
      fun g ↦ (conj_mem_pointsSubgroup_iff P
        (fun x ↦ by rw [baseChangeForm_splitForm, isSplitting_iff.mp hP]) _).mpr g.property).comp
      (pointsMulEquiv R (2 * n) q A).toMonoidHom)

/-- The matrix of `splitConj hP p` is `P g P⁻¹`, for `g` the matrix of `p`. -/
@[simp]
theorem coe_pointsMulEquiv_splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A (splitConj hP p) : GL (Fin (2 * n)) A) =
      P * pointsMulEquiv R (2 * n) q A p * P⁻¹ := by
  rw [splitConj, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.apply_symm_apply, MonoidHom.comp_apply]
  refine ((congrArg Subtype.val (MonoidHom.codRestrict_apply _ _ _ _)).trans
    (Subtype.coe_mk _ _)).trans ?_
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    MulEquiv.coe_toMonoidHom]

/-- Conjugation by a splitting is natural in the value algebra. -/
theorem mapValue_splitConj {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) φ
        (splitConj hP p) =
      splitConj (hP.map φ) (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) := by
  refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) B).injective (Subtype.ext ?_)
  rw [coe_pointsMulEquiv_mapValue, coe_pointsMulEquiv_splitConj, coe_pointsMulEquiv_splitConj,
    coe_pointsMulEquiv_mapValue, map_mul, map_mul, map_inv]

end TauCeti.QuadraticOrthogonal
