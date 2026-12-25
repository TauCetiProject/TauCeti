/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.StableRange
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Unimodular.List.Acyclic

/-!
# The frame complexes of the groups fixing columns and rows

Let `R` be a ring, `ι` a finite set of coordinates and `P`, `Q` subsets of `ι`. The group `G^(P,Q)`
(`TauCeti.columnRowFixingSubgroup`) consists of the matrices in `GL ι R` fixing the columns `e_j`,
`j ∈ P`, and the rows `e_i*`, `i ∈ Q`. This file studies the complex of unimodular frames through
which van der Kallen computes its homology. For a base coordinate `a` it consists of the frames
which complete the columns `e_i`, `i ∈ P \ Q`, to a frame, and whose vectors have the same
coordinates as `e_a` in `Q`. Two cases matter:

* the **linear** case `a ∉ Q \ P`, of frames whose vectors vanish on `Q`; for `P = Q` these are the
  frames of the free module on the coordinates outside `Q`;
* the **affine** case `a ∈ Q \ P`, of frames whose vectors have coordinate `1` in `a`.

Over a ring of Bass stable range at most `r` (`TauCeti.HasStableRangeLE R r`), with
`N = |(P ∪ Q)ᶜ|` free coordinates, the complex is exact in the degrees `p` with `p + r ≤ N`, and
`G^(P,Q)` acts transitively on the frames with `p` columns for `p + r ≤ N`, and in the affine case
for `p + r ≤ N + 1`. The transporters may be taken in the elementary subgroup.

In both cases the frames `(e_(c 0), e_(c 0) + e_(c 1), …, e_(c 0) + e_(c (p-1)))`, for `c 0 = a` and
`c 1, c 2, …` distinct free coordinates, serve as standard frames. The stabiliser of such a frame is
`G^(P ∪ {c 0, …, c (p-1)}, Q)`, a group of the same family, its last face is the standard frame with
one column less, and its other faces are translates of the last one by elements which commute with
the matrices supported on the remaining coordinates. In the homology of the complex, all the faces
of a standard frame therefore induce the same map.

The case `P = ∅`, `Q = {a}` is that of the affine frames, those of `TauCeti.affineFrameSystem`, with
the action of the whole group fixing the row `a`, translations included.

## Main definitions

* `TauCeti.columnRowFixingFrameSystem`: the frames on which `G^(P,Q)` acts.
* `TauCeti.basedFrame`: the frame `(e_(c 0), e_(c 0) + e_(c 1), …)`.

## Main results

* `TauCeti.HasStableRangeLE.columnRowFixingFrameSystem_chainComplex_exactAt`: exactness.
* `TauCeti.HasStableRangeLE.isPretransitive_columnRowFixingFrameSystem`,
  `TauCeti.HasStableRangeLE.isPretransitive_columnRowFixingFrameSystem_succ_of_mem_sdiff`:
  transitivity, and its larger range in the affine case.
* `TauCeti.HasStableRangeLE.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem`,
  and its form with the suffix `_succ_of_mem_sdiff`: the same with elementary transporters.
* `TauCeti.mem_stabilizer_columnRowFixingFrameSystem_iff_of_eq_basedFrame`: the stabiliser of a
  based frame.
* `TauCeti.exists_columnRowFixingFrameSystem_face_eq_smul_face_last`: the faces of a frame are
  translates of its last face.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §3 (the groups `G_n^(P,Q)` and their actions on the complexes of frames) and the proof of
  Lemma 4.5 (the faces of a standard frame).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The frames and the exactness of their complex -/

variable (R) in
/-- **The frames on which `G^(P,Q)` acts.** For subsets `P`, `Q` of the coordinates and a base
coordinate `a`, the matrices `A` with a left inverse whose columns indexed by `P` vanish, and whose
rows indexed by `Q` are constant with value `1` in the row `a`, if `a ∉ P`, and `0` in the others.

The first condition says that the columns of `A`, together with the standard columns `e_i`, `i ∈ P`,
form a frame (`TauCeti.fromCols_submatrix_one_mem_unimodularFrames_iff`); the second that they lie
in an affine subspace. If `a ∈ Q \ P`, it consists of the vectors with the same coordinates as `e_a`
in `Q` and misses the origin; if `a ∉ Q \ P`, it is the submodule of the vectors vanishing
on `Q`. -/
def columnRowFixingFrameSystem (P Q : Set ι) (a : ι) :
    ColumnSystem (columnRowFixingSubgroup R P Q).subtype where
  carrier p := {A | (∃ B : Matrix (Fin p) ι R, B * A = 1 ∧ ∀ j, ∀ i ∈ P, B j i = 0) ∧
    ∀ i ∈ Q, ∀ j, A i j = Pᶜ.indicator ((1 : Matrix ι ι R).col a) i}
  submatrix_succAbove_mem {p A} i := by
    rintro ⟨⟨B, hBA, hB⟩, hA⟩
    refine ⟨⟨B.submatrix i.succAbove id, ?_, fun j ↦ hB _⟩, fun i hi j ↦ hA i hi _⟩
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hBA,
      submatrix_one _ Fin.succAbove_right_injective]
  mul_mem {p} g {A} := by
    rintro ⟨⟨B, hBA, hB⟩, hA⟩
    refine ⟨⟨B * (((g⁻¹ : columnRowFixingSubgroup R P Q) : GL ι R) : Matrix ι ι R), ?_,
      fun j i hi ↦ ?_⟩, fun i hi j ↦ ?_⟩
    · simp [Matrix.mul_assoc, ← Matrix.mul_assoc _ ((g : GL ι R) : Matrix ι ι R), hBA]
    · rw [mul_coe_apply_of_mem_columnRowFixingSubgroup (g⁻¹).property B j hi, hB j i hi]
    · exact (coe_mul_apply_of_mem_columnRowFixingSubgroup g.property A hi j).trans (hA i hi j)

@[simp]
theorem mem_columnRowFixingFrameSystem_carrier_iff {P Q : Set ι} {a : ι} {p : ℕ}
    {A : Matrix ι (Fin p) R} : A ∈ (columnRowFixingFrameSystem R P Q a).carrier p ↔
      (∃ B : Matrix (Fin p) ι R, B * A = 1 ∧ ∀ j, ∀ i ∈ P, B j i = 0) ∧
        ∀ i ∈ Q, ∀ j, A i j = Pᶜ.indicator ((1 : Matrix ι ι R).col a) i :=
  Iff.rfl

variable {P Q : Set ι} {a : ι} {p r : ℕ}

omit [Fintype ι] in
/-- For `a ∉ P` the prescribed rows of the frames are those of `e_a`. -/
private theorem indicator_compl_col_one (ha : a ∉ P) (i : ι) :
    Pᶜ.indicator ((1 : Matrix ι ι R).col a) i = (1 : Matrix ι ι R) i a := by
  by_cases hi : i ∈ P
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hi),
      Matrix.one_apply_ne (ne_of_mem_of_not_mem hi ha)]
  · rw [Set.indicator_of_mem hi, col_apply]

omit [DecidableEq ι] in
/-- If the rows of `A` indexed by `P ∩ Q` vanish, the columns indexed by `P ∩ Q` of a left inverse
of `A` may be cleared. -/
private theorem exists_mul_eq_one_diff_iff {A : Matrix ι (Fin p) R}
    (hA : ∀ i ∈ P ∩ Q, ∀ j, A i j = 0) :
    (∃ B : Matrix (Fin p) ι R, B * A = 1 ∧ ∀ j, ∀ i ∈ P \ Q, B j i = 0) ↔
      ∃ B : Matrix (Fin p) ι R, B * A = 1 ∧ ∀ j, ∀ i ∈ P, B j i = 0 := by
  classical
  refine ⟨fun ⟨B, hBA, hB⟩ ↦ ⟨fun j i ↦ if i ∈ P then 0 else B j i, ?_, fun j i hi ↦ by simp [hi]⟩,
    fun ⟨B, hBA, hB⟩ ↦ ⟨B, hBA, fun j i hi ↦ hB j i hi.1⟩⟩
  rw [← hBA]
  ext j l
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ P
  · by_cases hi' : i ∈ Q
    · simp [hA i ⟨hi, hi'⟩]
    · simp [hB j i ⟨hi, hi'⟩]
  · simp [hi]

/-- **Exactness in the stable range.** Over a ring of Bass stable range at most `r`, the augmented
chain complex of the frames on which `G^(P,Q)` acts, based at any coordinate `a`, is exact in every
degree `p` with `p + r ≤ |(P ∪ Q)ᶜ|`. This is van der Kallen's acyclicity theorem for the
frames completed by the columns `e_i`, `i ∈ P \ Q`. -/
theorem HasStableRangeLE.columnRowFixingFrameSystem_chainComplex_exactAt
    (k : Type*) [Ring k] (hR : HasStableRangeLE R r) (hp : p + r ≤ (P ∪ Q)ᶜ.ncard) :
    ((columnRowFixingFrameSystem R P Q a).chainComplex k).ExactAt p := by
  classical
  let f : Fin (Fintype.card ↥(P \ Q)) → ι := fun j ↦ (Fintype.equivFin ↥(P \ Q)).symm j
  have hf : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
  have hfPQ (i : ι) (hi : i ∈ P \ Q) : ∃ j, f j = i :=
    ⟨Fintype.equivFin ↥(P \ Q) ⟨i, hi⟩, by simp [f]⟩
  let e : ↥Qᶜ ⊕ ↥Q ≃ ι := (Equiv.sumComm _ _).trans (Equiv.Set.sumCompl Q)
  have hcard : p + Fintype.card ↥(P \ Q) + r ≤ Fintype.card ↥Qᶜ := by
    have h : Qᶜ = (P \ Q) ∪ (P ∪ Q)ᶜ := by ext i; simp; tauto
    have h' := Set.ncard_union_eq (s := P \ Q) (t := (P ∪ Q)ᶜ)
      (Set.disjoint_left.2 fun i hi hi' ↦ hi' (.inl hi.1))
    rw [← h] at h'
    simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  refine ColumnSystem.chainComplex_exactAt_of_isWordExactAt _ k (fun {s} A ↦ ?_)
    (hR.isWordExactAt_unimodularListsIn_pi k e (fun i ↦ Pᶜ.indicator ((1 : Matrix ι ι R).col a) i)
      (List.ofFn ((1 : Matrix ι ι R).submatrix id f).col) (by simpa using hcard))
  rw [mem_columnRowFixingFrameSystem_carrier_iff, mem_unimodularListsIn, ← List.ofFn_fin_append]
  have hf' (B : Matrix (Fin s) ι R) :
      (∀ j t, B j (f t) = 0) ↔ ∀ j, ∀ i ∈ P \ Q, B j i = 0 := by
    refine forall_congr' fun j ↦ ⟨fun h i hi ↦ ?_, fun h t ↦ h _ ?_⟩
    · obtain ⟨t, rfl⟩ := hfPQ i hi
      exact h t
    · exact Subtype.property _
  have h₁ : List.ofFn (Fin.append A.col ((1 : Matrix ι ι R).submatrix id f).col) ∈
      {l | IsUnimodularList Rᵐᵒᵖ l} ↔ ∃ B : Matrix (Fin s) ι R, B * A = 1 ∧
        ∀ j, ∀ i ∈ P \ Q, B j i = 0 := by
    simp only [← hf']
    rw [Set.mem_ofPred_eq, isUnimodularList_ofFn_append_col_iff,
      fromCols_submatrix_one_mem_unimodularFrames_iff hf]
  refine (and_congr_right' h₁).trans (and_comm.trans ?_)
  have hA : (∀ v ∈ List.ofFn A.col, v ∈ {v : ι → R | ∀ i : ↥Q, v (e (.inr i)) =
      Pᶜ.indicator ((1 : Matrix ι ι R).col a) i}) ↔
        ∀ i ∈ Q, ∀ j, A i j = Pᶜ.indicator ((1 : Matrix ι ι R).col a) i := by
    simp [e, forall_comm (α := Fin s)]
  rw [hA]
  exact and_congr_left fun hA ↦ exists_mul_eq_one_diff_iff fun i hi j ↦ by
    rw [hA i hi.2, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hi.1)]

/-! ### Based frames -/

/-- The **based frame** `(e_(c 0), e_(c 0) + e_(c 1), …, e_(c 0) + e_(c (p - 1)))` on a sequence
`c` of coordinates. Its vectors have the same coordinates as `e_(c 0)` outside
`{c 1, …, c (p - 1)}`, so that it is a standard frame of the affine subspaces through `e_(c 0)` as
well as of linear ones, and it is defined for all `p` at once, its last face being the based frame
with one column less (`TauCeti.basedFrame_submatrix_castSucc`). -/
def basedFrame (R : Type*) [Ring R] (c : ℕ → ι) (p : ℕ) : Matrix ι (Fin p) R :=
  of fun i j ↦
    (Pi.single (c 0) 1 : ι → R) i + if (j : ℕ) = 0 then 0 else (Pi.single (c j) 1 : ι → R) i

omit [Fintype ι] in
theorem basedFrame_apply (c : ℕ → ι) (p : ℕ) (i : ι) (j : Fin p) :
    basedFrame R c p i j =
      (Pi.single (c 0) 1 : ι → R) i + if (j : ℕ) = 0 then 0 else (Pi.single (c j) 1 : ι → R) i :=
  (rfl)

omit [Fintype ι] in
/-- Deleting the last column of a based frame gives the based frame with one column less. -/
theorem basedFrame_submatrix_castSucc (c : ℕ → ι) (p : ℕ) :
    (basedFrame R c (p + 1)).submatrix id Fin.castSucc = basedFrame R c p := by
  ext i j
  simp [basedFrame_apply]

/-- A based frame on distinct coordinates has a left inverse whose columns outside these
coordinates vanish. -/
theorem exists_mul_basedFrame_eq_one {c : ℕ → ι} (hc : Set.InjOn c (Set.Iio p)) :
    ∃ B : Matrix (Fin p) ι R, B * basedFrame R c p = 1 ∧
      ∀ j, ∀ i, (∀ l < p, i ≠ c l) → B j i = 0 := by
  cases p with
  | zero => exact ⟨0, Subsingleton.elim _ _, fun j ↦ j.elim0⟩
  | succ p =>
  have hc0 (l : Fin p) : c (l + 1) ≠ c 0 := fun h ↦ by
    simpa using hc (by simp) (by simp) h
  have hcl (j l : Fin p) : c (j + 1) = c (l + 1) ↔ j = l :=
    ⟨fun h ↦ Fin.ext (by simpa using hc (by simp) (by simp) h), fun h ↦ by rw [h]⟩
  let b : Fin (p + 1) → ι → R := Fin.cons (Pi.single (c 0) 1 - ∑ l : Fin p, Pi.single (c (l + 1)) 1)
    fun l ↦ Pi.single (c (l + 1)) 1
  refine ⟨of b, ?_, fun j i hi ↦ ?_⟩
  · -- the rows of the matrix `of b` are the vectors `b i`
    have hb (i) : of b i = b i := rfl
    ext i j
    rw [Matrix.mul_apply', hb]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [b, Fin.cons_zero, Fin.cons_succ, sub_dotProduct, sum_dotProduct,
        single_one_dotProduct, basedFrame_apply] <;>
      simp [Pi.single_apply, Matrix.one_apply, hc0, (hc0 _).symm, hcl, eq_comm (a := (0 : Fin _))]
  · have h0 : i ≠ c 0 := hi 0 (by simp)
    have h (l : Fin p) : i ≠ c (l + 1) := hi _ (by simp)
    cases j using Fin.cases <;> simp [b, h0, h]

/-- A matrix, invertible or not, fixes the columns of the based frame on `c` exactly when it fixes
the standard columns `e_(c j)`. -/
theorem mul_basedFrame_eq_self_iff {c : ℕ → ι} {M : Matrix ι ι R} :
    M * basedFrame R c p = basedFrame R c p ↔
      ∀ j < p, ∀ i, M i (c j) = (1 : Matrix ι ι R) i (c j) := by
  have h (i : ι) (j : Fin p) : (M * basedFrame R c p) i j =
      M i (c 0) + if (j : ℕ) = 0 then 0 else M i (c j) := by
    split_ifs with hj <;> simp [Matrix.mul_apply, basedFrame_apply, hj,
      mul_add, Finset.sum_add_distrib, Pi.single_apply]
  have h1 (i l : ι) : (Pi.single l 1 : ι → R) i = (1 : Matrix ι ι R) i l := by
    simp [Pi.single_apply, Matrix.one_apply]
  simp only [← Matrix.ext_iff, h, basedFrame_apply, h1]
  refine ⟨fun H j hj i ↦ ?_, fun H i j ↦ ?_⟩
  · have h0 := H i ⟨0, by omega⟩
    simp only [↓reduceIte, add_zero] at h0
    by_cases hj0 : j = 0
    · rw [hj0, h0]
    · simpa [h0, hj0] using H i ⟨j, hj⟩
  · rw [H 0 j.pos, H j j.isLt]

/-- The based frame on `c` is one of the frames on which `G^(P,Q)` acts, when `c 0 ∉ P` and the
other coordinates `c j` are free. -/
theorem basedFrame_mem_columnRowFixingFrameSystem_carrier {c : ℕ → ι} (hc : Set.InjOn c (Set.Iio p))
    (hP : ∀ j < p, c j ∉ P) (hQ : ∀ j < p, j ≠ 0 → c j ∉ Q) :
    basedFrame R c p ∈ (columnRowFixingFrameSystem R P Q (c 0)).carrier p := by
  obtain ⟨B, hB, hBc⟩ := exists_mul_basedFrame_eq_one (R := R) hc
  refine ⟨⟨B, hB, fun j i hi ↦ hBc j i fun l hl ↦ ne_of_mem_of_not_mem hi (hP l hl)⟩,
    fun i hi j ↦ ?_⟩
  rw [basedFrame_apply, indicator_compl_col_one (hP 0 j.pos)]
  have h1 : (Pi.single (c 0) 1 : ι → R) i = (1 : Matrix ι ι R) i (c 0) := by
    simp [Pi.single_apply, Matrix.one_apply]
  split_ifs with hj
  · rw [h1, add_zero]
  · rw [h1, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi (hQ j j.isLt hj)), add_zero]

/-- The stabiliser in `G^(P,Q)` of the based frame on `c` is `G^(P ∪ {c 0, …, c (p - 1)}, Q)`. -/
theorem mem_stabilizer_columnRowFixingFrameSystem_iff_of_eq_basedFrame
    {x : (columnRowFixingFrameSystem R P Q a).carrier p} {c : ℕ → ι}
    (hx : (x : Matrix ι (Fin p) R) = basedFrame R c p)
    {g : columnRowFixingSubgroup R P Q} :
    g ∈ MulAction.stabilizer (columnRowFixingSubgroup R P Q) x ↔
      (g : GL ι R) ∈ columnRowFixingSubgroup R (P ∪ c '' Set.Iio p) Q := by
  have hg := mem_columnRowFixingSubgroup_iff.1 g.property
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, ColumnSystem.coe_smul, hx,
    Subgroup.subtype_apply, mul_basedFrame_eq_self_iff, mem_columnRowFixingSubgroup_iff]
  refine ⟨fun h ↦ ⟨?_, hg.2⟩, fun h j hj ↦ h.1 _ (.inr ⟨j, hj, rfl⟩)⟩
  rintro _ (hj | ⟨j, hj, rfl⟩)
  · exact hg.1 _ hj
  · exact h j hj

/-! ### Transitivity -/

/-- If elementary matrices in `G^(P,Q)` move all the frames with `p` columns to the same matrix,
they act transitively on them. -/
private theorem exists_elementarySubgroup_smul_eq_of_forall (M : Matrix ι (Fin p) R)
    (h : ∀ A : (columnRowFixingFrameSystem R P Q a).carrier p,
      ∃ g : columnRowFixingSubgroup R P Q, (g : GL ι R) ∈ elementarySubgroup ι R ∧
        ((g • A : (columnRowFixingFrameSystem R P Q a).carrier p) : Matrix ι (Fin p) R) = M)
    (A A' : (columnRowFixingFrameSystem R P Q a).carrier p) :
    ∃ g : columnRowFixingSubgroup R P Q, (g : GL ι R) ∈ elementarySubgroup ι R ∧ g • A = A' := by
  obtain ⟨g, hg, h₁⟩ := h A
  obtain ⟨g', hg', h₂⟩ := h A'
  exact ⟨g'⁻¹ * g, mul_mem (inv_mem hg') hg, by
    rw [mul_smul, inv_smul_eq_iff]; exact Subtype.ext (h₁.trans h₂.symm)⟩

omit [DecidableEq ι] in
/-- The two forms of the bound on the number `p` of columns used below: there are `p` distinct
coordinates outside `S`, and `|S| + p + r ≤ |ι|`. -/
private theorem nonempty_embedding_compl {S : Set ι} (hp : p + r ≤ Sᶜ.ncard) :
    Nonempty (Fin p ↪ ↥Sᶜ) ∧ S.ncard + Fintype.card (Fin p) + r ≤ Fintype.card ι := by
  classical
  have hcard := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at hcard
  refine ⟨Function.Embedding.nonempty_of_card_le ?_, by rw [Fintype.card_fin]; omega⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  omega

/-- In the affine case `a ∈ Q \ P`, the translation `1 - (v - e_a) e_a*` in `G^(P,Q)` moves the
first column `v` of a frame to `e_a`. It is elementary, as a unipotent matrix of rank one. -/
private theorem exists_smul_col_zero_eq (hR : HasStableRangeLE R r) (hr : r + 1 ≤ Fintype.card ι)
    (ha : a ∈ Q \ P) (A : (columnRowFixingFrameSystem R P Q a).carrier (p + 1)) :
    ∃ g : columnRowFixingSubgroup R P Q, (g : GL ι R) ∈ elementarySubgroup ι R ∧ ∀ i,
      ((g • A : (columnRowFixingFrameSystem R P Q a).carrier (p + 1)) :
        Matrix ι (Fin (p + 1)) R) i 0 = (1 : Matrix ι ι R) i a := by
  obtain ⟨A, hA'⟩ := A
  have hA (i) (hi : i ∈ Q) (j) : A i j = (1 : Matrix ι ι R) i a :=
    (hA'.2 i hi j).trans (indicator_compl_col_one ha.2 i)
  let u : ι → R := fun i ↦ A i 0 - (1 : Matrix ι ι R) i a
  have hu (i) (hi : i ∈ Q) : u i = 0 := by simp [u, hA i hi]
  refine ⟨⟨oneSubVecMulVecGL (-1) u (Pi.single a 1) (by simp [hu a ha.1]),
    oneSubVecMulVecGL_mem_columnRowFixingSubgroup _ hu fun j hj ↦
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj ha.2) _⟩,
    hR.oneSubVecMulVecGL_mem_elementarySubgroup hr
      (TauCeti.Module.isUnimodular_pi_iff.2 ⟨Pi.single a 1, by simp [Pi.single_apply]⟩)
      (by simp [hu a ha.1]),
    fun i ↦ ?_⟩
  have h0 : A a 0 = 1 := by simp [hA a ha.1]
  simp [Matrix.sub_mul, vecMulVec_mul, vecMulVec_apply, h0, u]

/-- The differences of the columns of a frame `A` with its first column have a left inverse whose
columns indexed by `P ∪ Q` vanish: rows of a left inverse of `A`, with the columns indexed by `Q`
cleared. -/
private theorem exists_mul_sub_col_zero_eq_one {A : Matrix ι (Fin (p + 1)) R}
    (hA : A ∈ (columnRowFixingFrameSystem R P Q a).carrier (p + 1)) :
    ∃ B : Matrix (Fin p) ι R, B * of (fun i (j : Fin p) ↦ A i j.succ - A i 0) = 1 ∧
      ∀ j, ∀ i ∈ P ∪ Q, B j i = 0 := by
  obtain ⟨⟨B, hBA, hB⟩, hAQ⟩ := hA
  have hBA' (i j) : ∑ x, B i x * A x j = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i j := by
    rw [← hBA, Matrix.mul_apply]
  refine (exists_mul_eq_one_diff_iff (P := P ∪ Q) (Q := Q) fun i hi j ↦ ?_).1
    ⟨B.submatrix Fin.succ id, ?_, fun j i hi ↦ hB _ i (hi.1.resolve_right hi.2)⟩
  · rw [of_apply, hAQ i hi.2, hAQ i hi.2, sub_self]
  · ext j l
    simp [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, hBA', Matrix.one_apply]

/-- **Transitivity, affine case, with elementary transporters.** Over a ring of Bass stable range at
most `r`, any two frames with `p + 1` columns based at a coordinate `a ∈ Q \ P` are exchanged by an
elementary matrix in `G^(P,Q)`, as soon as `p + r ≤ |(P ∪ Q)ᶜ|`. The frames may be longer by one
column than in the general case, since a translation moves the first column to `e_a`. -/
theorem
    HasStableRangeLE.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem_succ_of_mem_sdiff
    (hR : HasStableRangeLE R r) (ha : a ∈ Q \ P) (hp : p + r ≤ (P ∪ Q)ᶜ.ncard)
    (A A' : (columnRowFixingFrameSystem R P Q a).carrier (p + 1)) :
    ∃ g : columnRowFixingSubgroup R P Q, (g : GL ι R) ∈ elementarySubgroup ι R ∧ g • A = A' := by
  obtain ⟨⟨f⟩, hcard⟩ := nonempty_embedding_compl hp
  have hPQ : 0 < (P ∪ Q).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨a, .inr ha.1⟩
  refine exists_elementarySubgroup_smul_eq_of_forall
    (of fun i ↦ vecCons ((1 : Matrix ι ι R) i a)
      fun j ↦ (1 : Matrix ι ι R) i a + (1 : Matrix ι ι R) i (f j)) (fun A ↦ ?_) A A'
  obtain ⟨g₀, hg₀E, hg₀⟩ := exists_smul_col_zero_eq hR (by omega) ha A
  obtain ⟨A', hA'⟩ : ∃ A', A' = g₀ • A := ⟨_, rfl⟩
  rw [← hA'] at hg₀
  -- the differences with the first column `e_a` vanish on `Q`, as in the case `a ∉ Q \ P`
  obtain ⟨B, hBC, hB⟩ := exists_mul_sub_col_zero_eq_one A'.property
  obtain ⟨g, hg, h⟩ := hR.exists_mem_inf_columnRowFixingSubgroup_mul_eq_submatrix_one
    (Set.subset_union_right (s := P) (t := Q)) (Subtype.val_injective.comp f.injective)
    (fun j ↦ (f j).property) hcard hBC hB fun q hq j ↦ by simp [A'.property.2 q hq]
  refine ⟨⟨g, columnRowFixingSubgroup_le Set.subset_union_left subset_rfl hg.2⟩ * g₀,
    mul_mem hg.1 hg₀E, ?_⟩
  rw [mul_smul, ← hA']
  have h0 (i) : ∑ x, (g : Matrix ι ι R) i x * A'.val x 0 = (1 : Matrix ι ι R) i a := by
    simp [hg₀, Matrix.one_apply, (mem_columnRowFixingSubgroup_iff.1 hg.2).1 a (.inr ha.1)]
  ext i j
  rw [ColumnSystem.coe_smul, Subgroup.subtype_apply, Matrix.mul_apply]
  cases j using Fin.cases with
  | zero => exact h0 i
  | succ j =>
    have := congrFun₂ h i j
    simp only [Matrix.mul_apply, of_apply, mul_sub, Finset.sum_sub_distrib, h0, submatrix_apply,
      sub_eq_iff_eq_add'] at this
    exact this

/-- **Transitivity, with elementary transporters.** Over a ring of Bass stable range at most `r`,
any two of the frames with `p` columns on which `G^(P,Q)` acts, based at any coordinate `a`, are
exchanged by an elementary matrix in `G^(P,Q)`, as soon as `p + r ≤ |(P ∪ Q)ᶜ|`. -/
theorem HasStableRangeLE.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem
    (hR : HasStableRangeLE R r) (hp : p + r ≤ (P ∪ Q)ᶜ.ncard)
    (A A' : (columnRowFixingFrameSystem R P Q a).carrier p) :
    ∃ g : columnRowFixingSubgroup R P Q, (g : GL ι R) ∈ elementarySubgroup ι R ∧ g • A = A' := by
  by_cases ha : a ∈ Q \ P
  · cases p with
    | zero => exact ⟨1, one_mem _, Subtype.ext (Subsingleton.elim _ _)⟩
    | succ p =>
      exact hR.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem_succ_of_mem_sdiff
        ha (by omega) A A'
  -- if `a ∉ Q \ P`, the frames lie in the submodule of the vectors vanishing on `Q`
  obtain ⟨⟨f⟩, hcard⟩ := nonempty_embedding_compl hp
  refine exists_elementarySubgroup_smul_eq_of_forall
    ((1 : Matrix ι ι R).submatrix id fun j ↦ (f j : ι)) (fun ⟨A, ⟨B, hBA, hB⟩, hA⟩ ↦ ?_) A A'
  have hAQ (q) (hq : q ∈ Q) (j) : A q j = 0 := by
    rw [hA q hq]
    by_cases hqP : q ∈ P
    · exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hqP) _
    · rw [Set.indicator_of_mem hqP, col_apply,
        Matrix.one_apply_ne (ne_of_mem_of_not_mem (show q ∈ Q \ P from ⟨hq, hqP⟩) ha)]
  obtain ⟨B', hBA', hB'⟩ := (exists_mul_eq_one_diff_iff (P := P ∪ Q) (Q := Q)
    fun i hi j ↦ hAQ i hi.2 j).1 ⟨B, hBA, fun j i hi ↦ hB j i (hi.1.resolve_right hi.2)⟩
  obtain ⟨g, hg, h⟩ := hR.exists_mem_inf_columnRowFixingSubgroup_mul_eq_submatrix_one
    (Set.subset_union_right (s := P) (t := Q)) (Subtype.val_injective.comp f.injective)
    (fun j ↦ (f j).property) hcard hBA' hB' hAQ
  exact ⟨⟨g, columnRowFixingSubgroup_le Set.subset_union_left subset_rfl hg.2⟩, hg.1, h⟩

/-- **Transitivity.** Over a ring of Bass stable range at most `r`, the group `G^(P,Q)` acts
transitively on its frames with `p` columns, based at any coordinate `a`, as soon as
`p + r ≤ |(P ∪ Q)ᶜ|`. -/
theorem HasStableRangeLE.isPretransitive_columnRowFixingFrameSystem
    (hR : HasStableRangeLE R r) (hp : p + r ≤ (P ∪ Q)ᶜ.ncard) :
    MulAction.IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q a).carrier p) :=
  ⟨fun A A' ↦ (hR.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem hp A A').imp
    fun _ ↦ And.right⟩

/-- **Transitivity, affine case.** Over a ring of Bass stable range at most `r`, the group `G^(P,Q)`
acts transitively on its frames with `p + 1` columns based at a coordinate `a ∈ Q \ P`, as soon as
`p + r ≤ |(P ∪ Q)ᶜ|`: the frames may be longer by one column than in the general case. -/
theorem HasStableRangeLE.isPretransitive_columnRowFixingFrameSystem_succ_of_mem_sdiff
    (hR : HasStableRangeLE R r) (ha : a ∈ Q \ P) (hp : p + r ≤ (P ∪ Q)ᶜ.ncard) :
    MulAction.IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q a).carrier (p + 1)) :=
  ⟨fun A A' ↦
    (hR.exists_elementarySubgroup_smul_eq_columnRowFixingFrameSystem_succ_of_mem_sdiff
      ha hp A A').imp fun _ ↦ And.right⟩

/-! ### The faces of a frame -/

/-- The transposition exchanging the consecutive entries `v i` and `v (i + 1)` of a row `v`, written
as subtraction of a multiple of `v (i + 1) - v i`, takes `v` without the entry `i + 1` to `v`
without the entry `i`. -/
private theorem apply_castSucc_succAbove (v : Fin (p + 1) → R) (i j : Fin p) :
    v (i.castSucc.succAbove j) = v (i.succ.succAbove j) - (v i.succ - v i.castSucc) *
      ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.succ (i.succ.succAbove j) -
        (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.castSucc (i.succ.succAbove j)) := by
  rcases lt_trichotomy j i with hj | rfl | hj
  · have h₁ : i.castSucc.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hj)
    have h₂ : i.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hj.le)
    rw [h₁, h₂, Matrix.one_apply_ne (Fin.castSucc_lt_succ_iff.2 hj.le).ne',
      Matrix.one_apply_ne (Fin.castSucc_lt_castSucc_iff.2 hj).ne', sub_zero, mul_zero, sub_zero]
  · have h₁ : j.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    have h₂ : j.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    rw [h₁, h₂, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne', Matrix.one_apply_eq]
    simp
  · have h₁ : i.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hj.le)
    have h₂ : i.succ.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 hj)
    rw [h₁, h₂, Matrix.one_apply_ne (Fin.succ_lt_succ_iff.2 hj).ne,
      Matrix.one_apply_ne (Fin.castSucc_lt_succ_iff.2 hj.le).ne, sub_zero, mul_zero, sub_zero]

/-- **Consecutive faces are exchanged by a reflection.** Let `A` be a frame with left inverse `B`
vanishing on `P`, with columns `v_j` and rows `b_j`. The reflection
`1 - (v_(i+1) - v_i) (b_(i+1) - b_i)` lies in `G^(P,Q)`, exchanges `v_i` with `v_(i+1)`, and fixes
the other columns, so it moves the face of `A` without `v_(i+1)` to the face without `v_i`. It
commutes with the matrices fixing the columns of `A` and the rows of `B`. -/
private theorem exists_face_castSucc_eq_smul_face_succ
    (A : (columnRowFixingFrameSystem R P Q a).carrier (p + 1))
    {B : Matrix (Fin (p + 1)) ι R} (hBA : B * (A : Matrix ι (Fin (p + 1)) R) = 1)
    (hB : ∀ j, ∀ i ∈ P, B j i = 0) (i : Fin p) :
    ∃ s : columnRowFixingSubgroup R P Q,
      (columnRowFixingFrameSystem R P Q a).face i.castSucc A =
        s • (columnRowFixingFrameSystem R P Q a).face i.succ A ∧
      ∀ g : columnRowFixingSubgroup R P Q,
        ((g : GL ι R) : Matrix ι ι R) * (A : Matrix ι (Fin (p + 1)) R) = A →
        B * ((g : GL ι R) : Matrix ι ι R) = B → Commute s g := by
  have hBA' (i j) : (B i) ⬝ᵥ (fun x ↦ A.val x j) =
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i j := by
    rw [← hBA, Matrix.mul_apply, dotProduct]
  have hA := A.property.2
  let u : ι → R := (fun x ↦ A.val x i.succ) - fun x ↦ A.val x i.castSucc
  let w : ι → R := B i.succ - B i.castSucc
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hwA (j) : w ⬝ᵥ (fun x ↦ A.val x j) = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.succ j -
      (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.castSucc j := by
    rw [sub_dotProduct, hBA', hBA']
  have hwu : w ⬝ᵥ u = ((1 : Rˣ) : R) + 1 := by
    rw [dotProduct_sub, hwA, hwA]
    simp [hne, hne.symm]
  let s : GL ι R := oneSubVecMulVecGL 1 u w hwu
  have hs : s ∈ columnRowFixingSubgroup R P Q := oneSubVecMulVecGL_mem_columnRowFixingSubgroup _
    (fun i hi ↦ by simp [u, hA i hi]) fun j hj ↦ by simp [w, hB _ j hj]
  refine ⟨⟨s, hs⟩, ?_, fun g hgA hBg ↦ ?_⟩
  · refine Subtype.ext (Matrix.ext fun x j ↦ ?_)
    have hsA (j) : ((s : Matrix ι ι R) * A.val) x j = A.val x j - u x *
        ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.succ j -
          (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) R) i.castSucc j) := by
      rw [← hwA, coe_oneSubVecMulVecGL, Matrix.sub_mul, vecMulVec_mul, Matrix.one_mul]
      simp [vecMulVec_apply, vecMul, dotProduct]
    rw [ColumnSystem.coe_smul, ColumnSystem.coe_face, ColumnSystem.coe_face, Subgroup.subtype_apply,
      submatrix_apply, id]
    -- column `j` of `s * A.submatrix id f` is column `f j` of `s * A`
    exact (apply_castSucc_succAbove (A.val x) i j).trans (hsA (i.succ.succAbove j)).symm
  · refine Subtype.ext (Units.ext ?_)
    have hgu : ((g : GL ι R) : Matrix ι ι R) *ᵥ u = u := by
      have H (j : Fin (p + 1)) :
          ((g : GL ι R) : Matrix ι ι R) *ᵥ (fun x ↦ A.val x j) = fun x ↦ A.val x j :=
        funext fun x ↦ congrFun₂ hgA x j
      rw [mulVec_sub, H, H]
    have hwg : w ᵥ* ((g : GL ι R) : Matrix ι ι R) = w :=
      (sub_vecMul _ _ _).trans (congrArg₂ _ (congrFun hBg _) (congrFun hBg _))
    simp [s, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul, mul_vecMulVec, hgu, hwg]

/-- **All faces of a frame are translates of its last face.** Let `A` be a frame with left inverse
`B` vanishing on `P`. Every face of `A` is the translate of the last face by an element of `G^(P,Q)`
commuting with all the elements that fix the columns of `A` and the rows of `B`. -/
theorem exists_columnRowFixingFrameSystem_face_eq_smul_face_last
    (A : (columnRowFixingFrameSystem R P Q a).carrier (p + 1))
    {B : Matrix (Fin (p + 1)) ι R} (hBA : B * (A : Matrix ι (Fin (p + 1)) R) = 1)
    (hB : ∀ j, ∀ i ∈ P, B j i = 0) (i : Fin (p + 1)) :
    ∃ h : columnRowFixingSubgroup R P Q,
      (columnRowFixingFrameSystem R P Q a).face i A =
        h • (columnRowFixingFrameSystem R P Q a).face (Fin.last p) A ∧
      ∀ g : columnRowFixingSubgroup R P Q,
        ((g : GL ι R) : Matrix ι ι R) * (A : Matrix ι (Fin (p + 1)) R) = A →
        B * ((g : GL ι R) : Matrix ι ι R) = B → Commute h g := by
  induction i using Fin.reverseInduction with
  | last => exact ⟨1, (one_smul _ _).symm, fun g _ _ ↦ Commute.one_left g⟩
  | cast i ih =>
    obtain ⟨h, hh, hcomm⟩ := ih
    obtain ⟨s, hs, hscomm⟩ := exists_face_castSucc_eq_smul_face_succ A hBA hB i
    exact ⟨s * h, by rw [mul_smul, ← hh, hs],
      fun g hgA hBg ↦ (hscomm g hgA hBg).mul_left (hcomm g hgA hBg)⟩

end TauCeti
