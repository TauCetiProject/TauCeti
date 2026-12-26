/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import TauCeti.Combinatorics.Young.PlanePartition.Solid
public import TauCeti.Combinatorics.Young.Rect.PlanePartition
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Plane partitions in a box

A plane partition lies in the `a × b × c` box when it has at most `a` rows and `b` columns and no
part larger than `c`, that is, when its solid diagram is contained in
`[0, a) × [0, b) × [0, c)`. Restricted to the rectangle `[0, a) × [0, b)` it is then an antitone map
`Fin a × Fin b → Fin (c + 1)`, a `TauCeti.BoxPlanePartition a b c`, from which it is recovered by
extension by zero. There are therefore finitely many plane partitions in a box, and their
generating function by size is a polynomial.

The symmetries of the box act on this polynomial. The three coordinates of the solid diagram may be
permuted, so the polynomial does not depend on the order of the sides `a`, `b`, `c`. The cubes of
the box missing from a solid diagram form, after a half turn of the box, the solid diagram of the
complementary plane partition, so the polynomial is palindromic of degree `a * b * c`.

MacMahon's product formula for this polynomial is `TauCeti.PlanePartition.boxPoly_mul_prod` in
`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.PlanePartition`.

## Main definitions

* `TauCeti.PlanePartition.IsInBox`: the plane partition lies in the `a × b × c` box.
* `TauCeti.PlanePartition.boxEquiv`: the plane partitions in the box are the antitone maps
  `Fin a × Fin b → Fin (c + 1)`.
* `TauCeti.PlanePartition.boxCompl`: the complement in the box, as a permutation of the plane
  partitions in the box.
* `TauCeti.PlanePartition.boxPoly`: the generating polynomial by size of the plane partitions in
  the box.

## Main results

* `TauCeti.PlanePartition.isInBox_iff_solid_subset`: the box lemma.
* `TauCeti.PlanePartition.sum_boxEquiv`: restriction to the rectangle preserves the size.
* `TauCeti.PlanePartition.size_add_size_boxCompl`: the sizes of a plane partition in the box and of
  its complement add up to `a * b * c`.
* `TauCeti.PlanePartition.boxPoly_swap_left`, `TauCeti.PlanePartition.boxPoly_swap_right`: the
  generating polynomial is symmetric in the sides of the box.
* `TauCeti.PlanePartition.coeff_boxPoly_sub`, `TauCeti.PlanePartition.natDegree_boxPoly`: it is
  palindromic of degree `a * b * c`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. The box lemma corresponds to its
  `PlanePartition.diagram_subset_box_iff`, in
  `EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean`.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace PlanePartition

variable {π : PlanePartition} {a b c : ℕ}

/-- A plane partition lies **in the `a × b × c` box** when it has at most `a` rows, at most `b`
columns and no part larger than `c`. -/
def IsInBox (π : PlanePartition) (a b c : ℕ) : Prop :=
  π.numRows ≤ a ∧ π.numCols ≤ b ∧ π.maxPart ≤ c

theorem isInBox_def : π.IsInBox a b c ↔ π.numRows ≤ a ∧ π.numCols ≤ b ∧ π.maxPart ≤ c :=
  (Iff.rfl)

/-- The empty plane partition lies in every box. -/
@[simp]
theorem isInBox_zero : (0 : PlanePartition).IsInBox a b c := by
  simp [isInBox_def]

/-- **The box lemma**: a plane partition lies in the `a × b × c` box if and only if its solid
diagram does. -/
theorem isInBox_iff_solid_subset :
    π.IsInBox a b c ↔ π.solid ⊆ range a ×ˢ range b ×ˢ range c := by
  refine ⟨fun h => ?_, fun h => isInBox_def.2 ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, j, k⟩ hx
    have hk := mem_solid.1 hx
    simp only [mem_product, mem_range]
    have hi : i < π.numRows :=
      lt_numRows_iff.2 (Nat.ne_zero_of_lt (hk.trans_le (π.antitone ⟨le_rfl, j.zero_le⟩)))
    have hj : j < π.numCols :=
      lt_numCols_iff.2 (Nat.ne_zero_of_lt (hk.trans_le (π.antitone ⟨i.zero_le, le_rfl⟩)))
    exact ⟨hi.trans_le h.1, hj.trans_le h.2.1, hk.trans_le ((π.apply_le_maxPart _).trans h.2.2)⟩
  all_goals refine le_of_forall_lt fun m hm => ?_
  · have := h (mem_solid.2 (Nat.pos_of_ne_zero (lt_numRows_iff.1 hm)))
    simp_all
  · have := h (mem_solid.2 (Nat.pos_of_ne_zero (lt_numCols_iff.1 hm)))
    simp_all
  · have := h (mem_solid.2 (π.apply_zero_zero ▸ hm))
    simp_all

/-- A plane partition in the `a × b × c` box vanishes outside the rectangle `[0, a) × [0, b)`. -/
theorem IsInBox.apply_eq_zero (h : π.IsInBox a b c) {i j : ℕ} (hij : ¬(i < a ∧ j < b)) :
    π (i, j) = 0 := by
  by_cases hi : i < a
  · exact numCols_le_iff.1 h.2.1 i j (not_lt.1 fun hj => hij ⟨hi, hj⟩)
  · exact numRows_le_iff.1 h.1 i j (not_lt.1 hi)

/-- The entries of a plane partition in the `a × b × c` box are at most `c`. -/
theorem IsInBox.apply_le (h : π.IsInBox a b c) (x : ℕ × ℕ) : π x ≤ c :=
  (π.apply_le_maxPart x).trans h.2.2

/-- Transposition exchanges the first two sides of the box. -/
@[simp]
theorem isInBox_transpose : π.transpose.IsInBox b a c ↔ π.IsInBox a b c := by
  simp only [isInBox_def, numRows_transpose, numCols_transpose, maxPart_transpose]
  tauto

/-- Row conjugation exchanges the last two sides of the box. -/
@[simp]
theorem isInBox_rowConj : π.rowConj.IsInBox a c b ↔ π.IsInBox a b c := by
  simp only [isInBox_def, numRows_rowConj, numCols_rowConj, maxPart_rowConj]
  tauto

/-! ### The antitone maps on the rectangle -/

/-- The extension by zero of a plane partition in a box, an antitone map on `Fin a × Fin b`, to all
of `ℕ × ℕ`. -/
private noncomputable def zeroExtend (f : BoxPlanePartition a b c) : PlanePartition where
  entries := Finsupp.onFinset (range a ×ˢ range b)
    (fun x => if h : x.1 < a ∧ x.2 < b then (f.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) : ℕ) else 0)
    fun x hx => by
      by_contra h
      exact hx (dite_eq_right (by simpa using h))
  antitone_entries x y hxy := by
    simp only [Finsupp.onFinset_apply]
    by_cases hy : y.1 < a ∧ y.2 < b
    · rw [dite_eq_left hy, dite_eq_left ⟨hxy.1.trans_lt hy.1, hxy.2.trans_lt hy.2⟩]
      exact f.property ⟨hxy.1, hxy.2⟩
    · exact (dite_eq_right hy).trans_le (Nat.zero_le _)

private theorem zeroExtend_apply (f : BoxPlanePartition a b c) (x : ℕ × ℕ) : zeroExtend f x =
    if h : x.1 < a ∧ x.2 < b then (f.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) : ℕ) else 0 :=
  (rfl)

private theorem isInBox_zeroExtend (f : BoxPlanePartition a b c) :
    (zeroExtend f).IsInBox a b c := by
  refine isInBox_def.2 ⟨numRows_le_iff.2 fun i j h => ?_, numCols_le_iff.2 fun i j h => ?_,
    maxPart_le_iff.2 fun i j => ?_⟩
  · exact (zeroExtend_apply f _).trans (dite_eq_right fun h' => h.not_gt h'.1)
  · exact (zeroExtend_apply f _).trans (dite_eq_right fun h' => h.not_gt h'.2)
  · rw [zeroExtend_apply]
    split
    exacts [Fin.is_le _, Nat.zero_le _]

/-- **Plane partitions in a box as antitone maps on a rectangle.** Restriction to
`[0, a) × [0, b)` identifies the plane partitions in the `a × b × c` box with the antitone maps
`Fin a × Fin b → Fin (c + 1)`; the inverse extends a map by zero. -/
noncomputable def boxEquiv (a b c : ℕ) :
    {π : PlanePartition // π.IsInBox a b c} ≃ BoxPlanePartition a b c where
  toFun π := ⟨fun p => ⟨π.val (p.1, p.2), Nat.lt_succ_of_le (π.property.apply_le _)⟩,
    fun _ _ h => π.val.antitone ⟨h.1, h.2⟩⟩
  invFun f := ⟨zeroExtend f, isInBox_zeroExtend f⟩
  left_inv π := Subtype.ext <| ext fun i j => by
    rw [zeroExtend_apply]
    split_ifs with h
    exacts [rfl, (π.property.apply_eq_zero h).symm]
  right_inv f := Subtype.ext <| funext fun p => Fin.ext <|
    (zeroExtend_apply f _).trans (dite_eq_left ⟨p.1.isLt, p.2.isLt⟩)

@[simp]
theorem val_boxEquiv_apply (π : {π : PlanePartition // π.IsInBox a b c}) (p : Fin a × Fin b) :
    ((boxEquiv a b c π).val p : ℕ) = π.val (p.1, p.2) := (rfl)

@[simp]
theorem val_boxEquiv_symm_apply (f : BoxPlanePartition a b c) (x : ℕ × ℕ) :
    ((boxEquiv a b c).symm f).val x =
      if h : x.1 < a ∧ x.2 < b then (f.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) : ℕ) else 0 :=
  zeroExtend_apply f x

/-- The restriction of a plane partition in the box to the rectangle has the same size. -/
theorem sum_boxEquiv (π : {π : PlanePartition // π.IsInBox a b c}) :
    ∑ p, ((boxEquiv a b c π).val p : ℕ) = π.val.size := by
  rw [size_eq_sum (s := range a ×ˢ range b) fun x hx =>
    π.property.apply_eq_zero (by simpa using hx), sum_product, Fintype.sum_prod_type]
  simp [Finset.sum_range]

/-- There are finitely many plane partitions in a box. -/
noncomputable instance (a b c : ℕ) : Fintype {π : PlanePartition // π.IsInBox a b c} :=
  Fintype.ofEquiv _ (boxEquiv a b c).symm

/-! ### The complement in the box -/

/-- The **box complement**, as a permutation of the plane partitions in the `a × b × c` box: the
cubes of the box missing from the solid diagram, seen after a half turn of the box. The entry of
the complement of `π` at a cell `(i, j)` of `[0, a) × [0, b)` is `c - π (a - 1 - i, b - 1 - j)`. -/
noncomputable def boxCompl (a b c : ℕ) : Equiv.Perm {π : PlanePartition // π.IsInBox a b c} where
  toFun π := (boxEquiv a b c).symm (boxEquiv a b c π).compl
  invFun π := (boxEquiv a b c).symm (boxEquiv a b c π).compl
  left_inv π := by simp
  right_inv π := by simp

@[simp]
theorem boxEquiv_boxCompl (π : {π : PlanePartition // π.IsInBox a b c}) :
    boxEquiv a b c (boxCompl a b c π) = (boxEquiv a b c π).compl :=
  (boxEquiv a b c).apply_symm_apply _

theorem val_boxCompl_apply (π : {π : PlanePartition // π.IsInBox a b c}) {i j : ℕ} (hi : i < a)
    (hj : j < b) : (boxCompl a b c π).val (i, j) = c - π.val (a - 1 - i, b - 1 - j) := by
  rw [← val_boxEquiv_apply _ (⟨i, hi⟩, ⟨j, hj⟩), boxEquiv_boxCompl]
  simp only [BoxPlanePartition.val_compl_apply, Fin.val_rev, val_boxEquiv_apply]
  rw [Nat.add_sub_add_right, Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1, Nat.add_comm 1]

/-- The box complement is an involution. -/
@[simp]
theorem boxCompl_boxCompl (π : {π : PlanePartition // π.IsInBox a b c}) :
    boxCompl a b c (boxCompl a b c π) = π :=
  (boxEquiv a b c).injective (by simp)

/-- The sizes of a plane partition in the `a × b × c` box and of its complement add up to the
number of cubes in the box. -/
theorem size_add_size_boxCompl (π : {π : PlanePartition // π.IsInBox a b c}) :
    π.val.size + (boxCompl a b c π).val.size = a * b * c := by
  rw [← sum_boxEquiv, ← sum_boxEquiv, boxEquiv_boxCompl, BoxPlanePartition.sum_add_sum_compl]

/-- A plane partition in the `a × b × c` box has size at most `a * b * c`. -/
theorem IsInBox.size_le (h : π.IsInBox a b c) : π.size ≤ a * b * c :=
  (Nat.le_add_right _ _).trans_eq (size_add_size_boxCompl ⟨π, h⟩)

/-! ### The generating polynomial by size -/

section BoxPoly

variable (R : Type*) [Semiring R] (a b c : ℕ)

/-- The generating polynomial by size `∑_π X ^ |π|` of the plane partitions `π` in the
`a × b × c` box. -/
noncomputable def boxPoly : R[X] :=
  ∑ π : {π : PlanePartition // π.IsInBox a b c}, X ^ π.val.size

theorem boxPoly_def :
    boxPoly R a b c = ∑ π : {π : PlanePartition // π.IsInBox a b c}, X ^ π.val.size := (rfl)

/-- The generating polynomial of the plane partitions in a box is that of the antitone maps
`Fin a × Fin b → Fin (c + 1)` by the sum of their values. -/
theorem boxPoly_eq_sum_boxPlanePartition :
    boxPoly R a b c = ∑ f : BoxPlanePartition a b c, X ^ ∑ p, (f.val p : ℕ) :=
  Fintype.sum_equiv (boxEquiv a b c) _ _ fun π => by rw [sum_boxEquiv]

/-- The coefficient of `X ^ k` in the generating polynomial is the number of plane partitions of
size `k` in the box. -/
theorem coeff_boxPoly (k : ℕ) : (boxPoly R a b c).coeff k =
    Nat.card {π : PlanePartition // π.IsInBox a b c ∧ π.size = k} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
  simp [boxPoly, coeff_X_pow, eq_comm, Fintype.card_subtype]

/-- The generating polynomial is symmetric in the first two sides of the box, by transposition. -/
theorem boxPoly_swap_left : boxPoly R b a c = boxPoly R a b c :=
  Fintype.sum_equiv
    { toFun := fun π => ⟨π.val.transpose, isInBox_transpose.2 π.property⟩
      invFun := fun π => ⟨π.val.transpose, isInBox_transpose.2 π.property⟩
      left_inv := fun π => by simp
      right_inv := fun π => by simp } _ _ fun π => by simp

/-- The generating polynomial is symmetric in the last two sides of the box, by row conjugation.
With `TauCeti.PlanePartition.boxPoly_swap_left` it is unchanged by every permutation of the three
sides. -/
theorem boxPoly_swap_right : boxPoly R a c b = boxPoly R a b c :=
  Fintype.sum_equiv
    { toFun := fun π => ⟨π.val.rowConj, isInBox_rowConj.2 π.property⟩
      invFun := fun π => ⟨π.val.rowConj, isInBox_rowConj.2 π.property⟩
      left_inv := fun π => by simp
      right_inv := fun π => by simp } _ _ fun π => by simp

variable {a b c}

/-- **The generating polynomial is palindromic**: there are as many plane partitions of size
`a * b * c - k` as of size `k` in the `a × b × c` box, by the box complement. -/
theorem coeff_boxPoly_sub {k : ℕ} (hk : k ≤ a * b * c) :
    (boxPoly R a b c).coeff (a * b * c - k) = (boxPoly R a b c).coeff k := by
  simp only [boxPoly, finsetSum_coeff, coeff_X_pow]
  refine Fintype.sum_equiv (boxCompl a b c) _ _ fun π => ?_
  have := size_add_size_boxCompl π
  exact if_congr (by omega) rfl rfl

variable (a b c)

/-- Only the empty plane partition has size zero, so the constant coefficient is one. -/
@[simp]
theorem coeff_zero_boxPoly : (boxPoly R a b c).coeff 0 = 1 := by
  simp only [boxPoly, finsetSum_coeff, coeff_X_pow]
  rw [Fintype.sum_eq_single (⟨0, isInBox_zero⟩ : {π : PlanePartition // π.IsInBox a b c})
    fun π hπ => ite_eq_right fun h => hπ (Subtype.ext ?_)]
  · simp
  · exact size_eq_zero.1 h.symm

/-- The generating polynomial has degree at most `a * b * c`, over any semiring. -/
theorem natDegree_boxPoly_le : (boxPoly R a b c).natDegree ≤ a * b * c :=
  natDegree_sum_le_of_forall_le _ _ fun π _ =>
    (natDegree_X_pow_le _).trans π.property.size_le

/-- Only the full box has size `a * b * c`, so the generating polynomial is monic. -/
theorem monic_boxPoly : (boxPoly R a b c).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_boxPoly_le R a b c) <| by
    simpa using coeff_boxPoly_sub R (Nat.zero_le (a * b * c))

/-- The generating polynomial of the plane partitions in the `a × b × c` box has degree
`a * b * c`, the number of cubes in the box. -/
@[simp]
theorem natDegree_boxPoly [Nontrivial R] : (boxPoly R a b c).natDegree = a * b * c :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_boxPoly_le R a b c) <| by
    simpa using (coeff_boxPoly_sub R (Nat.zero_le (a * b * c))).trans_ne (by simp)

end BoxPoly

end PlanePartition

end TauCeti
