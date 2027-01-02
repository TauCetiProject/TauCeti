/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.RelativePosition
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CompleteFlag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.RelativePosition

/-!
# Schubert cells of complete flags

Let `K` be a field, `E` the standard complete flag of `Kⁿ`, `B` the group of upper triangular
matrices, and `P_w` the permutation matrix of `w`. The *Schubert cell* `Ω_w` is the set of the
complete flags `g E` with `g ∈ B P_w B`; it is the image of the Bruhat cell `B P_w B / B` under the
bijection `g B ↦ g E` from `GLₙ(K) ⧸ B` onto the complete flags. This file shows that `Ω_w` consists
of the flags of bases in relative position `w` to `E`, and that the set of all complete flags is the
disjoint union of the cells. Every flag in `Ω_w` is `j P_w E` for exactly one `j` in the group
`U_w = TauCeti.unitriangularInversionGroup K w`. Over a finite field with `q` elements it follows
that `Ω_w` has `q ^ ℓ(w)` elements, where `ℓ` is the Coxeter length.

The cells are treated as sets of flags; no variety structure is constructed.

## Main definitions

* `TauCeti.schubertCell K w`: the Schubert cell `Ω_w`.
* `TauCeti.unitriangularInversionGroupEquivSchubertCell K w`: the bijection `j ↦ j P_w E` from `U_w`
  onto `Ω_w`.

## Main results

* `TauCeti.flagOf_mem_schubertCell_iff`: `g E ∈ Ω_w` exactly when `g ∈ B P_w B`.
* `TauCeti.toFlag_mem_schubertCell_iff`: the flag of a basis lies in `Ω_w` exactly when its relative
  position to `E` is `w`.
* `Matrix.GeneralLinearGroup.bruhatPerm_eq_flagRelativePosition`: the permutation in the Bruhat
  decomposition of `g` is the relative position of `g E` to `E`.
* `TauCeti.eq_of_mem_schubertCell`, `TauCeti.iUnion_schubertCell` and
  `Flag.existsUnique_mem_schubertCell`: the Schubert cells are pairwise disjoint, and their union is
  the set of all complete flags.
* `Flag.existsUnique_flagOf_mul_permutationGL_eq`: every complete flag is `j P_w E` for exactly one
  `w` and one `j ∈ U_w`.
* `TauCeti.natCard_schubertCell_eq_pow_length`: `|Ω_w| = q ^ ℓ(w)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, (1.115)–(1.117). Stanley uses the flag of row spaces; the statements here are the
  transposes, with the same permutation.
* The definition of the Schubert cells and the statements on their disjoint union, the canonical
  basis of a flag and the size of a cell follow `schubertCell`, `existsUnique_mem_schubertCell`,
  `existsUnique_isWReduced_rowFlag`, `mem_bruhatCell_iff_mem_schubertCell` and `card_schubertCell`
  in `EnumerativeCombinatorics/FiniteFieldMatrix/BruhatDecomposition.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The proofs here use the Bruhat cells instead of
  reduced matrices.
-/

public section

open Matrix.GeneralLinearGroup Module

namespace TauCeti

variable (K : Type*) [Field K] {n : ℕ}

/-- The **Schubert cell** `Ω_w`: the set of the complete flags `g E` of `Kⁿ` with `g ∈ B P_w B`,
where `E` is the standard complete flag. It is the image of the Bruhat cell of `w` under the
bijection `g B ↦ g E`. -/
noncomputable def schubertCell (w : Equiv.Perm (Fin n)) : Set (Flag (Submodule K (Fin n → K))) :=
  flagQuotientEquiv K n '' bruhatCell K w

variable {K}

/-- The Schubert cell of `w` is the image of the Bruhat cell of `w` in the complete flags. -/
theorem _root_.Equiv.Perm.schubertCell_def (w : Equiv.Perm (Fin n)) :
    schubertCell K w = flagQuotientEquiv K n '' bruhatCell K w :=
  (rfl)

@[simp]
theorem flagQuotientEquiv_mem_schubertCell_iff {w : Equiv.Perm (Fin n)}
    {x : GL (Fin n) K ⧸ upperTriangularGroup (Fin n) K} :
    flagQuotientEquiv K n x ∈ schubertCell K w ↔ x ∈ bruhatCell K w :=
  (flagQuotientEquiv K n).injective.mem_set_image

/-- **The points of the Schubert cell** of `w` are the flags `j P_w E` with `j ∈ U_w`. -/
theorem mem_schubertCell_iff {w : Equiv.Perm (Fin n)} {Φ : Flag (Submodule K (Fin n → K))} :
    Φ ∈ schubertCell K w ↔
      ∃ j ∈ unitriangularInversionGroup K w, flagOf (j * permutationGL (k := K) w) = Φ := by
  simp only [Equiv.Perm.schubertCell_def, Set.mem_image, mem_bruhatCell_iff,
    exists_exists_and_eq_and, flagQuotientEquiv_mk]

/-- The flag `g E` lies in the Schubert cell of `w` exactly when `g` lies in the double coset
`B P_w B`. -/
@[simp]
theorem flagOf_mem_schubertCell_iff {w : Equiv.Perm (Fin n)} {g : GL (Fin n) K} :
    flagOf g ∈ schubertCell K w ↔ g ∈ DoubleCoset.doubleCoset (permutationGL (k := K) w)
      (upperTriangularGroup (Fin n) K) (upperTriangularGroup (Fin n) K) := by
  rw [mem_schubertCell_iff, mem_doubleCoset_permutationGL_iff]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [flagOf_eq_flagOf_iff, ← SetLike.mem_coe, ← mem_leftCoset_iff, Set.mem_smul_set]
  simp only [smul_eq_mul, SetLike.mem_coe, eq_comm]

/-- **The Schubert cell as a relative position**: the flag of a basis `b` of `Kⁿ` lies in the
Schubert cell of `w` exactly when `w` is the relative position of `b` with respect to the standard
basis. -/
@[simp]
theorem toFlag_mem_schubertCell_iff {w : Equiv.Perm (Fin n)} {b : Basis (Fin n) K (Fin n → K)} :
    b.toFlag ∈ schubertCell K w ↔ (Pi.basisFun K (Fin n)).flagRelativePosition b = w := by
  obtain ⟨g, hg⟩ := flagOf_surjective b.toFlag
  rw [← hg, flagOf_mem_schubertCell_iff, mem_doubleCoset_permutationGL_iff_finrank,
    Basis.flagRelativePosition_eq_iff_finrank, forall_comm]
  refine forall₂_congr fun j i ↦ ?_
  rw [flag_eq_map_of_flagOf_eq_toFlag hg]

/-- **The Bruhat permutation as a relative position**: if the columns of `g` span the flag of a
basis `b` of `Kⁿ`, then `bruhatPerm g` is the relative position of that flag to the standard one. -/
theorem _root_.Matrix.GeneralLinearGroup.bruhatPerm_eq_flagRelativePosition {g : GL (Fin n) K}
    {b : Basis (Fin n) K (Fin n → K)} (h : flagOf g = b.toFlag) :
    bruhatPerm g = (Pi.basisFun K (Fin n)).flagRelativePosition b :=
  bruhatPerm_eq_iff.2 (flagOf_mem_schubertCell_iff.1 (h ▸ toFlag_mem_schubertCell_iff.2 rfl))

/-- The Schubert cells of distinct permutations are disjoint. -/
theorem eq_of_mem_schubertCell {v w : Equiv.Perm (Fin n)} {Φ : Flag (Submodule K (Fin n → K))}
    (hv : Φ ∈ schubertCell K v) (hw : Φ ∈ schubertCell K w) : v = w := by
  obtain ⟨x, hx, rfl⟩ := hv
  exact eq_of_mem_bruhatCell hx (flagQuotientEquiv_mem_schubertCell_iff.mp hw)

/-- **The Schubert cells cover the complete flags** of `Kⁿ`. -/
theorem iUnion_schubertCell : ⋃ w : Equiv.Perm (Fin n), schubertCell K w = Set.univ := by
  simp only [Equiv.Perm.schubertCell_def, ← Set.image_iUnion, iUnion_bruhatCell, Set.image_univ,
    Equiv.range_eq_univ]

/-- **The Schubert decomposition**: every complete flag of `Kⁿ` lies in exactly one Schubert
cell. -/
theorem _root_.Flag.existsUnique_mem_schubertCell (Φ : Flag (Submodule K (Fin n → K))) :
    ∃! w : Equiv.Perm (Fin n), Φ ∈ schubertCell K w := by
  obtain ⟨x, rfl⟩ := (flagQuotientEquiv K n).surjective Φ
  simpa only [flagQuotientEquiv_mem_schubertCell_iff] using existsUnique_mem_bruhatCell x

/-- **The normal form of a complete flag**: every complete flag of `Kⁿ` is `j P_w E` for exactly one
pair of a permutation `w` and an element `j ∈ U_w`. The columns of `j P_w` form the canonical basis
of the flag. -/
theorem _root_.Flag.existsUnique_flagOf_mul_permutationGL_eq (Φ : Flag (Submodule K (Fin n → K))) :
    ∃! p : Σ w : Equiv.Perm (Fin n), unitriangularInversionGroup K w,
      flagOf ((p.2 : GL (Fin n) K) * permutationGL (k := K) p.1) = Φ := by
  simpa using ((sigmaUnitriangularInversionGroupEquivQuotient K n).trans
    (flagQuotientEquiv K n)).bijective.existsUnique Φ

/-- The Schubert cell of the identity consists of the standard complete flag. -/
@[simp]
theorem schubertCell_one :
    schubertCell K (1 : Equiv.Perm (Fin n)) = {(Pi.basisFun K (Fin n)).toFlag} := by
  have hmem : (Pi.basisFun K (Fin n)).toFlag ∈ schubertCell K (1 : Equiv.Perm (Fin n)) :=
    toFlag_mem_schubertCell_iff.mpr (Basis.flagRelativePosition_self _)
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun Φ hΦ ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := mem_schubertCell_iff.mp hΦ
  rw [map_one, mul_one, ← flagOf_one, flagOf_eq_flagOf_iff, mul_one]
  exact inv_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
    (unitriangularInversionGroup_le_upperUnitriangularGroup _ hj))

variable (K) in
/-- **The parametrization of the Schubert cell**: `j ↦ j P_w E` is a bijection from `U_w` onto the
Schubert cell of `w`. -/
noncomputable def unitriangularInversionGroupEquivSchubertCell (w : Equiv.Perm (Fin n)) :
    unitriangularInversionGroup K w ≃ schubertCell K w :=
  ((unitriangularInversionGroupEquivBruhatCell K w).trans
    ((flagQuotientEquiv K n).image (bruhatCell K w))).trans
      (Set.equivOfEq w.schubertCell_def.symm)

/-- The point of the Schubert cell attached to `j ∈ U_w` is the flag `j P_w E`. -/
@[simp]
theorem _root_.Equiv.Perm.coe_unitriangularInversionGroupEquivSchubertCell_apply
    (w : Equiv.Perm (Fin n)) (j : unitriangularInversionGroup K w) :
    (unitriangularInversionGroupEquivSchubertCell K w j : Flag (Submodule K (Fin n → K))) =
      flagOf ((j : GL (Fin n) K) * permutationGL (k := K) w) := by
  simp [unitriangularInversionGroupEquivSchubertCell]

variable (K) in
/-- **The number of flags in a Schubert cell** is `|K| ^ ℓ(w)`, for `ℓ` the Coxeter length. If `K`
is infinite, this reads `0 = 0` for `w ≠ 1`. -/
theorem natCard_schubertCell_eq_pow_length (w : Equiv.Perm (Fin n)) :
    Nat.card (schubertCell K w) = Nat.card K ^ (permCoxeterSystem n).length w := by
  rw [Equiv.Perm.schubertCell_def, Nat.card_image_of_injective (flagQuotientEquiv K n).injective,
    natCard_bruhatCell_eq_pow_length]

end TauCeti
