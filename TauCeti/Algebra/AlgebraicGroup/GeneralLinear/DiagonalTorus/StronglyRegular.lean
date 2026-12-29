/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.StronglyRegular
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Strongly regular diagonal matrices

A diagonal matrix with pairwise distinct entries in a field is a strongly regular element of `GL_n`:
its scheme-theoretic centralizer is the diagonal torus. More generally, over a commutative ring the
centralizer of a diagonal matrix is the diagonal torus if the differences of the entries are units.

## Main results

* `TauCeti.GeneralLinear.pointCentralizer_diagonal`: the centralizer over a commutative ring.
* `TauCeti.GeneralLinear.isStronglyRegular_diagonal`: the statement over a field.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §16.1.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- **The centralizer of a regular diagonal matrix.** If the differences of the entries of a
diagonal matrix are units, its centralizer in `GL_n` is the diagonal torus, as a closed subgroup
scheme. -/
theorem pointCentralizer_diagonal {R : Type u} [CommRing R] {t : Fin n → Rˣ}
    (ht : Pairwise fun i j ↦ IsUnit (t i - t j : R)) :
    HopfIdeal.pointCentralizer {(pointsMulEquiv n).symm (GeneralLinearGroup.diagonal t)} =
      diagonalTorusDefiningIdeal R n := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun x ↦ ?_
  refine (HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_iff _ A x).trans <|
    Iff.trans ?_ (mem_quotientPointsSubgroup_diagonalTorusDefiningIdeal_iff R n A x).symm
  have hd : ((GeneralLinearGroup.map (Algebra.ofId R A : R →+* A) (GeneralLinearGroup.diagonal t) :
      GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = diagonal fun i ↦ algebraMap R A (t i) := by
    rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.coe_diagonal_apply,
      diagonal_map (map_zero _)]
    simp
  rw [Set.forall_mem_singleton, ← commute_map_iff (pointsMulEquiv (R := R) (A := A) n).injective,
    pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, ← Commute.units_val_iff, hd]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hentry := congr_fun₂ h.eq i j
    rw [diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub, ← map_sub] at hentry
    exact ((ht hij).map (algebraMap R A)).mul_left_eq_zero.1 hentry
  · exact commute_diagonal_of_apply_eq_zero fun i j hij ↦ h fun h ↦ hij (h ▸ rfl)

/-- **A diagonal matrix with pairwise distinct entries is a strongly regular element of `GL_n`.** -/
theorem isStronglyRegular_diagonal {K : Type u} [Field K] {t : Fin n → Kˣ}
    (ht : Function.Injective t) :
    WithConv.IsStronglyRegular ((pointsMulEquiv n).symm (GeneralLinearGroup.diagonal t)) := by
  rw [WithConv.isStronglyRegular_def, pointCentralizer_diagonal fun i j hij ↦
    (sub_ne_zero.2 fun h ↦ hij (ht (Units.ext h))).isUnit]
  exact torusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal K n

end TauCeti.GeneralLinear
