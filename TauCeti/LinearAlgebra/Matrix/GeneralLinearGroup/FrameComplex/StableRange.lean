/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.UnimodularList.Acyclic

/-!
# Acyclicity of the frame complexes in the stable range

Let `R` be a ring, not necessarily commutative, of Bass stable range at most `r`
(`TauCeti.HasStableRangeLE R r`, van der Kallen's condition `SR_(r+1)`). This file proves van der
Kallen's acyclicity theorem for the complexes of unimodular frames. The complex of all frames of
`Rᵐ`, and that of the frames of `Rᵐ ⊕ R` with vectors in the affine hyperplane `Rᵐ + e_*`, are exact
in every degree `p` with `p + r ≤ card m`. The relative complexes, of the frames `v` which a fixed
frame `u` completes to a frame `(v, u)`, are exact in every degree `p` with
`p + q + r ≤ card m`, where `q` is the number of columns of `u`.

In van der Kallen's notation these are the complexes `F_n^0`, `F_n^1` and `F_n^δ(u)` with
`n = card m`, for a ring satisfying `SR_(s+2)`, that is `r = s + 1`. He indexes the frames of
length `p` by their dimension `p - 1`, so that the ranges become `≤ n - 2 - s` and
`≤ n - 2 - s - q`.

His frame `u` consists of vectors of `R^(∞)`; these are finitely many vectors with finite support,
so that they lie in `Rᵐ ⊕ R^κ` for some finite `κ`. The vectors of `v` are those of the affine
subspace `Rᵐ + d`, for a fixed `d` in `R^κ`; his cases are `d = 0` and `d` a standard basis vector.
The group acting on the relative complex is the subgroup of the `g` in `GL m R` for which
`diag(g, 1)` fixes the columns of `u` (`TauCeti.columnsFixingSubgroup`).

The statements for row vectors are those for the opposite ring, which has the same stable range
(`TauCeti.hasStableRangeLE_mop_iff`): the frames over `Rᵐᵒᵖ` are the transposes of the matrices over
`R` with a right inverse (`TauCeti.mem_unimodularFrames_mulOpposite_iff`).

The bound for the frames of `Rᵐ` is sharp when `R` is a field with more than two elements, where
`r = 1`: for `card m = 1` the vertices of the complex are the nonzero scalars, with no edges between
them, so that the complex is not exact in degree `1`.

## Main definitions

* `TauCeti.columnsFixingSubgroup φ u`: the elements of a group, acting on columns through `φ`, which
  fix the columns of `u`.
* `TauCeti.completedFrameSystem d u`: the frames with vectors in `Rᵐ + d` which `u` completes to a
  frame.

## Main results

* `TauCeti.HasStableRangeLE.frameSystem_chainComplex_exactAt`: exactness for the frames of `Rᵐ`.
* `TauCeti.HasStableRangeLE.affineFrameSystem_chainComplex_exactAt`: exactness for the frames in
  `Rᵐ + e_*`.
* `TauCeti.HasStableRangeLE.completedFrameSystem_chainComplex_exactAt`: exactness for the relative
  complexes.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 2.6.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ]
  [DecidableEq κ] {r p q : ℕ}

/-! ### The relative frame systems -/

/-- For a group `G` acting on columns through `φ : G →* GL n R`, the subgroup of the elements fixing
every column of a matrix `u`. When `G` is `GL n R` itself and the columns of `u` are standard basis
vectors, this is one of the groups `TauCeti.columnRowFixingSubgroup R P ∅`. -/
def columnsFixingSubgroup {G n l : Type*} [Group G] [Fintype n] [DecidableEq n]
    (φ : G →* GL n R) (u : Matrix n l R) : Subgroup G where
  carrier := {g | (φ g : Matrix n n R) * u = u}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [map_mul, Units.val_mul, Matrix.mul_assoc, hh, hg]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq] at hg ⊢
    conv_lhs => rw [← hg]
    rw [map_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

@[simp]
theorem mem_columnsFixingSubgroup_iff {G n l : Type*} [Group G] [Fintype n] [DecidableEq n]
    {φ : G →* GL n R} {u : Matrix n l R} {g : G} :
    g ∈ columnsFixingSubgroup φ u ↔ (φ g : Matrix n n R) * u = u :=
  Iff.rfl

/-- The unimodular frames `v` of `Rᵐ ⊕ R^κ` with vectors in the affine subspace `Rᵐ + d` which the
matrix `u` completes to a frame `(v, u)`, with the action of the subgroup of `GL m R` fixing `u`.
For `d = 0` and for `d` a standard basis vector these are van der Kallen's `F_n^0(u)` and
`F_n^1(u)`. -/
def completedFrameSystem (d : κ → R) (u : Matrix (m ⊕ κ) (Fin q) R) :
    ColumnSystem ((fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R))).comp
      (columnsFixingSubgroup (fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R))) u).subtype) where
  carrier p := {A | fromCols A u ∈ unimodularFrames R (m ⊕ κ) (Fin p ⊕ Fin q) ∧
    ∀ c j, A (.inr c) j = d c}
  submatrix_succAbove_mem {p A} i hA := by
    refine ⟨?_, fun c j ↦ hA.2 c _⟩
    convert submatrix_mem_unimodularFrames hA.1
      (Sum.map_injective.2 ⟨Fin.succAbove_right_injective (p := i), Function.injective_id⟩) using 1
    ext a (b | b) <;> rfl
  mul_mem {p} g {A} hA := by
    refine ⟨?_, fun c j ↦ ?_⟩
    · have h := mul_mem_unimodularFrames
        (fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL κ R)) g) hA.1
      rwa [mul_fromCols, mem_columnsFixingSubgroup_iff.1 g.property] at h
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hA.2 c j

@[simp]
theorem mem_completedFrameSystem_carrier_iff {d : κ → R} {u : Matrix (m ⊕ κ) (Fin q) R}
    {A : Matrix (m ⊕ κ) (Fin p) R} :
    A ∈ (completedFrameSystem d u).carrier p ↔
      fromCols A u ∈ unimodularFrames R (m ⊕ κ) (Fin p ⊕ Fin q) ∧ ∀ c j, A (.inr c) j = d c :=
  Iff.rfl

/-! ### The acyclicity theorems -/

/-- The acyclicity theorem for unimodular lists in coordinates: the lists of columns `x` whose
coordinates in the summand `Fin c` of the index type are those of `d`, and which the list `w`
completes to a unimodular list. -/
private theorem isWordExactAt_columns (hR : HasStableRangeLE R r) (k : Type*) [Ring k]
    {ι : Type*} {n c : ℕ} (e : Fin n ⊕ Fin c ≃ ι) (d : Fin c → R) (w : List (ι → R))
    (hp : p + w.length + r ≤ n) :
    IsWordExactAt k {x : List (ι → R) | (∀ a ∈ x, ∀ i, a (e (.inr i)) = d i) ∧
      IsUnimodularList Rᵐᵒᵖ (x ++ w)} p := by
  let E : (ι → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → Rᵐᵒᵖ) × (Fin c → Rᵐᵒᵖ) :=
    ((LinearEquiv.funCongrLeft Rᵐᵒᵖ R e).trans
      (LinearEquiv.piCongrRight fun _ ↦ MulOpposite.opLinearEquiv Rᵐᵒᵖ)).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ _ _)
  have hE (a : ι → R) :
      (E a).2 = (fun i ↦ MulOpposite.op (d i)) ↔ ∀ i, a (e (.inr i)) = d i :=
    funext_iff.trans (forall_congr' fun _ ↦ MulOpposite.op_inj)
  refine IsWordExactAt.of_map ((hasStableRangeLE_mop_iff.2 hR).isWordExactAt_unimodularListsIn k
    (fun i ↦ MulOpposite.op (d i)) (w.map E) (by simpa using hp)) E E.symm
    (fun l hl ↦ mem_unimodularListsIn.2 ⟨?_, ?_⟩) (fun l hl ↦ ⟨?_, ?_⟩) fun l _ ↦ ?_
  · simpa [hE] using hl.1
  · rw [← List.map_append, isUnimodularList_map_equiv]
    exact hl.2
  · simpa [← hE] using (mem_unimodularListsIn.1 hl).1
  · rw [← isUnimodularList_map_equiv E, List.map_append]
    simpa [Function.comp_def] using (mem_unimodularListsIn.1 hl).2
  · simp [Function.comp_def]

variable (k : Type*) [Ring k]

/-- **Van der Kallen's acyclicity theorem, relative form.** Let `R` be a ring of Bass stable range
at most `r`, and let `u` be a matrix with `q` columns in `Rᵐ ⊕ R^κ`. The augmented complex of the
frames `v` with vectors in the affine subspace `Rᵐ + d` for which `(v, u)` is a frame is exact in
every degree `p` with `p + q + r ≤ card m`. -/
theorem HasStableRangeLE.completedFrameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (d : κ → R) (u : Matrix (m ⊕ κ) (Fin q) R) (hp : p + q + r ≤ Fintype.card m) :
    ((completedFrameSystem d u).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun {s} A ↦ ?_)
    (isWordExactAt_columns hR k ((Fintype.equivFin m).symm.sumCongr (Fintype.equivFin κ).symm)
      (d ∘ (Fintype.equivFin κ).symm) (List.ofFn u.col) (by simpa using hp))
  rw [mem_completedFrameSystem_carrier_iff, Set.mem_ofPred_eq, and_comm, ← List.ofFn_fin_append]
  refine and_congr ?_ ?_
  · -- the columns of `(A, u)`, indexed by `Fin (s + q)`
    have h₁ : Fin.append A.col u.col = ((fromCols A u).submatrix id finSumFinEquiv.symm).col := by
      ext j i
      cases j using Fin.addCases <;> simp
    rw [h₁, isUnimodularList_ofFn_col_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ submatrix_mem_unimodularFrames h (Equiv.injective _)⟩
    simpa using submatrix_mem_unimodularFrames h (finSumFinEquiv (m := s) (n := q)).injective
  · simp only [List.forall_mem_ofFn_iff, col_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Function.comp_apply]
    rw [forall_comm]
    exact (Fintype.equivFin κ).symm.forall_congr_right (q := fun c ↦ ∀ j, A (.inr c) j = d c)

/-- **Van der Kallen's acyclicity theorem for the frames of `Rᵐ`.** Over a ring of Bass stable range
at most `r`, the augmented complex of unimodular frames of `Rᵐ` is exact in every degree `p` with
`p + r ≤ card m`. -/
theorem HasStableRangeLE.frameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (hp : p + r ≤ Fintype.card m) : ((frameSystem R m).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun A ↦ ?_)
    (isWordExactAt_columns hR k ((Equiv.sumEmpty _ (Fin 0)).trans (Fintype.equivFin m).symm)
      Fin.elim0 [] (by simpa using hp))
  simp [isUnimodularList_ofFn_col_iff]

/-- **Van der Kallen's acyclicity theorem for the frames in an affine hyperplane.** Over a ring of
Bass stable range at most `r`, the augmented complex of the unimodular frames of `Rᵐ ⊕ R` with
vectors in `Rᵐ + e_*` is exact in every degree `p` with `p + r ≤ card m`. -/
theorem HasStableRangeLE.affineFrameSystem_chainComplex_exactAt (hR : HasStableRangeLE R r)
    (hp : p + r ≤ Fintype.card m) : ((affineFrameSystem R m).chainComplex k).ExactAt p := by
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun A ↦ ?_)
    (isWordExactAt_columns hR k ((Fintype.equivFin m).symm.sumCongr finOneEquiv) 1 []
      (by simpa using hp))
  simp [isUnimodularList_ofFn_col_iff, and_comm]

end TauCeti
