/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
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
`TauCeti.Combinatorics.Young.PlanePartition.MacMahon`.

## Main definitions

* `TauCeti.PlanePartition.IsInBox`: the plane partition lies in the `a × b × c` box.
* `TauCeti.BoxPlanePartition.zeroExtend`: the extension by zero of an antitone map
  `Fin a × Fin b → Fin (c + 1)` to a plane partition.
* `TauCeti.PlanePartition.boxEquiv`: the plane partitions in the box are the antitone maps
  `Fin a × Fin b → Fin (c + 1)`.
* `TauCeti.PlanePartition.boxCompl`: the complement in the box, as a permutation of the plane
  partitions in the box.
* `TauCeti.PlanePartition.boxPoly`: the generating polynomial by size of the plane partitions in
  the box.

## Main results

* `TauCeti.PlanePartition.isInBox_iff_solid_subset`: the box lemma.
* `TauCeti.PlanePartition.isInBox_iff`: a plane partition lies in the box if and only if its nonzero
  entries lie in the first `a` rows and `b` columns and are at most `c`.
* `TauCeti.PlanePartition.sum_boxEquiv`, `TauCeti.BoxPlanePartition.size_zeroExtend`: restriction to
  the rectangle and extension by zero preserve the size.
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
  `EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean`, and
  `TauCeti.PlanePartition.isInBox_iff` follows its
  `PlanePartition.diagram_subset_box_iff_forall_pos`.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {a b c : ℕ}

namespace PlanePartition

variable {π : PlanePartition}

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

/-- A plane partition lies in the `a × b × c` box if and only if each nonzero entry lies in the
first `a` rows and in the first `b` columns and is at most `c`. -/
theorem isInBox_iff :
    π.IsInBox a b c ↔ ∀ i j, π (i, j) ≠ 0 → i < a ∧ j < b ∧ π (i, j) ≤ c := by
  rw [isInBox_def, numRows_le_iff, numCols_le_iff, maxPart_le_iff]
  grind

/-- A plane partition in a box lies in every larger box. -/
theorem IsInBox.mono {a' b' c' : ℕ} (h : π.IsInBox a b c) (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') : π.IsInBox a' b' c' :=
  ⟨h.1.trans ha, h.2.1.trans hb, h.2.2.trans hc⟩

/-- A box with a side equal to zero contains only the empty plane partition. -/
theorem isInBox_iff_eq_zero (h : a = 0 ∨ b = 0 ∨ c = 0) : π.IsInBox a b c ↔ π = 0 := by
  refine ⟨fun hπ => ?_, fun hπ => hπ ▸ isInBox_zero⟩
  obtain ⟨ha, hb, hc⟩ := hπ
  rcases h with rfl | rfl | rfl
  exacts [numRows_eq_zero.1 (Nat.le_zero.1 ha), numCols_eq_zero.1 (Nat.le_zero.1 hb),
    maxPart_eq_zero.1 (Nat.le_zero.1 hc)]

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

/-- The size of a plane partition in the box is the sum of its entries in the first `a` rows and
`b` columns. -/
theorem IsInBox.size_eq_sum (h : π.IsInBox a b c) :
    π.size = ∑ p : Fin a × Fin b, π (p.1, p.2) := by
  rw [PlanePartition.size_eq_sum (s := range a ×ˢ range b) fun x hx =>
    h.apply_eq_zero (by simpa using hx), sum_product, Fintype.sum_prod_type]
  simp [Finset.sum_range]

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

end PlanePartition

/-! ### The antitone maps on the rectangle -/

namespace BoxPlanePartition

/-- The **extension by zero** of an antitone map `π : Fin a × Fin b → Fin (c + 1)`: the plane
partition with the values of `π` in the first `a` rows and `b` columns, and zero elsewhere. -/
noncomputable def zeroExtend (π : BoxPlanePartition a b c) : PlanePartition where
  entries := Finsupp.indicator (YoungDiagram.rect a b).cells fun x hx =>
    have h := YoungDiagram.mem_rect.1 ((YoungDiagram.mem_cells x).1 hx)
    π.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩)
  antitone_entries x y hxy := by
    simp only [Finsupp.indicator_apply, YoungDiagram.mem_cells, YoungDiagram.mem_rect]
    by_cases hy : y.1 < a ∧ y.2 < b
    · have hx : x.1 < a ∧ x.2 < b := ⟨hxy.1.trans_lt hy.1, hxy.2.trans_lt hy.2⟩
      rw [dite_eq_left hx, dite_eq_left hy]
      exact Fin.le_def.1 (π.property ⟨hxy.1, hxy.2⟩)
    · rw [dite_eq_right hy]
      exact Nat.zero_le _

theorem zeroExtend_apply (π : BoxPlanePartition a b c) (x : ℕ × ℕ) :
    π.zeroExtend x =
      if h : x.1 < a ∧ x.2 < b then (π.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) : ℕ) else 0 :=
  (congrFun (PlanePartition.coe_mk _ _) x).trans <| by
    simp only [Finsupp.indicator_apply, YoungDiagram.mem_cells, YoungDiagram.mem_rect]

/-- The extension by zero has the values of the given map in the first `a` rows and `b`
columns. -/
@[simp]
theorem zeroExtend_apply_val (π : BoxPlanePartition a b c) (i : Fin a) (j : Fin b) :
    π.zeroExtend (i, j) = π.val (i, j) :=
  (zeroExtend_apply π _).trans (dite_eq_left ⟨i.isLt, j.isLt⟩)

/-- A map is determined by its extension by zero. -/
@[simp]
theorem zeroExtend_inj {π ρ : BoxPlanePartition a b c} : π.zeroExtend = ρ.zeroExtend ↔ π = ρ := by
  refine ⟨fun h => Subtype.ext (funext fun p => Fin.ext ?_), congrArg _⟩
  rw [← zeroExtend_apply_val π p.1 p.2, h, zeroExtend_apply_val]

/-- The extension by zero lies in the box. -/
@[simp]
theorem isInBox_zeroExtend (π : BoxPlanePartition a b c) : π.zeroExtend.IsInBox a b c := by
  refine PlanePartition.isInBox_iff.2 fun i j h => ?_
  rw [zeroExtend_apply] at h ⊢
  split_ifs at h ⊢ with hij
  · exact ⟨hij.1, hij.2, Nat.le_of_lt_succ (Fin.isLt _)⟩
  · exact absurd rfl h

/-- **The extension by zero preserves the size.** -/
@[simp]
theorem size_zeroExtend (π : BoxPlanePartition a b c) :
    π.zeroExtend.size = ∑ p, (π.val p : ℕ) := by
  simp [π.isInBox_zeroExtend.size_eq_sum]

end BoxPlanePartition

namespace PlanePartition

variable {π : PlanePartition}

/-- **Plane partitions in a box as antitone maps on a rectangle.** Restriction to
`[0, a) × [0, b)` identifies the plane partitions in the `a × b × c` box with the antitone maps
`Fin a × Fin b → Fin (c + 1)`; the inverse extends a map by zero. -/
noncomputable def boxEquiv (a b c : ℕ) :
    {π : PlanePartition // π.IsInBox a b c} ≃ BoxPlanePartition a b c where
  toFun π := ⟨fun p => ⟨π.val (p.1, p.2), Nat.lt_succ_of_le (π.property.apply_le _)⟩,
    fun _ _ h => π.val.antitone ⟨h.1, h.2⟩⟩
  invFun f := ⟨f.zeroExtend, f.isInBox_zeroExtend⟩
  left_inv π := Subtype.ext <| ext fun i j => by
    rw [BoxPlanePartition.zeroExtend_apply]
    split_ifs with h
    exacts [rfl, (π.property.apply_eq_zero h).symm]
  right_inv f := Subtype.ext <| funext fun p => Fin.ext (f.zeroExtend_apply_val p.1 p.2)

@[simp]
theorem val_boxEquiv_apply (π : {π : PlanePartition // π.IsInBox a b c}) (p : Fin a × Fin b) :
    ((boxEquiv a b c π).val p : ℕ) = π.val (p.1, p.2) := (rfl)

/-- The plane partition with a given restriction to the rectangle is the extension by zero. -/
@[simp]
theorem val_boxEquiv_symm_apply (f : BoxPlanePartition a b c) :
    ((boxEquiv a b c).symm f).val = f.zeroExtend := (rfl)

/-- The restriction of a plane partition in the box to the rectangle has the same size. -/
theorem sum_boxEquiv (π : {π : PlanePartition // π.IsInBox a b c}) :
    ∑ p, ((boxEquiv a b c π).val p : ℕ) = π.val.size := by
  simp only [val_boxEquiv_apply, π.property.size_eq_sum]

/-- There are finitely many plane partitions in a box. -/
noncomputable instance (a b c : ℕ) : Fintype {π : PlanePartition // π.IsInBox a b c} :=
  Fintype.ofEquiv _ (boxEquiv a b c).symm

/-! ### The complement in the box -/

/-- The **box complement**, as a permutation of the plane partitions in the `a × b × c` box: the
cubes of the box missing from the solid diagram, seen after a half turn of the box. The entry of
the complement of `π` at a cell `(i, j)` of `[0, a) × [0, b)` is `c - π (a - 1 - i, b - 1 - j)`. -/
noncomputable def boxCompl (a b c : ℕ) : Equiv.Perm {π : PlanePartition // π.IsInBox a b c} :=
  (boxEquiv a b c).symm.permCongr
    (Function.Involutive.toPerm _ BoxPlanePartition.compl_compl)

@[simp]
theorem boxEquiv_boxCompl (π : {π : PlanePartition // π.IsInBox a b c}) :
    boxEquiv a b c (boxCompl a b c π) = (boxEquiv a b c π).compl :=
  (boxEquiv a b c).apply_symm_apply _

theorem val_boxCompl_apply (π : {π : PlanePartition // π.IsInBox a b c}) {i j : ℕ} (hi : i < a)
    (hj : j < b) : (boxCompl a b c π).val (i, j) = c - π.val (a - 1 - i, b - 1 - j) := by
  rw [← val_boxEquiv_apply _ (⟨i, hi⟩, ⟨j, hj⟩), boxEquiv_boxCompl]
  simp only [BoxPlanePartition.val_compl_apply, Fin.val_rev, val_boxEquiv_apply]
  rw [show a - (i + 1) = a - 1 - i by omega, show b - (j + 1) = b - 1 - j by omega]
  omega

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

/-- The value of the generating polynomial at an element `q` of an algebra is the sum of `q ^ |π|`
over the plane partitions `π` in the box. -/
@[simp]
theorem aeval_boxPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (a b c : ℕ)
    (q : A) : aeval q (boxPoly R a b c) =
      ∑ π : {π : PlanePartition // π.IsInBox a b c}, q ^ π.val.size := by
  simp [boxPoly_def]

/-- The value of the generating polynomial at an element `q` of the coefficient semiring is the sum
of `q ^ |π|` over the plane partitions `π` in the box. -/
@[simp]
theorem eval_boxPoly {R : Type*} [Semiring R] (a b c : ℕ) (q : R) :
    (boxPoly R a b c).eval q =
      ∑ π : {π : PlanePartition // π.IsInBox a b c}, q ^ π.val.size := by
  simp [boxPoly_def, eval_finsetSum, eval_X_pow]

/-- The coefficient of `X ^ k` in the generating polynomial is the number of plane partitions of
size `k` in the box. -/
theorem coeff_boxPoly (k : ℕ) : (boxPoly R a b c).coeff k =
    Nat.card {π : PlanePartition // π.IsInBox a b c ∧ π.size = k} := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun π : PlanePartition => π.IsInBox a b c) fun π => π.size = k), Nat.card_eq_fintype_card,
    Fintype.card_subtype, boxPoly_def, finsetSum_coeff]
  simp only [coeff_X_pow, @eq_comm _ k, Finset.sum_boole]

/-- The generating polynomial is symmetric in the first two sides of the box, by transposition. -/
theorem boxPoly_swap_left : boxPoly R b a c = boxPoly R a b c :=
  Fintype.sum_equiv ((Function.Involutive.toPerm _ transpose_transpose).subtypeEquiv
    fun _ => isInBox_transpose.symm) _ _ fun π => congrArg (X ^ ·) (size_transpose π.val).symm

/-- The generating polynomial is symmetric in the last two sides of the box, by row conjugation.
With `TauCeti.PlanePartition.boxPoly_swap_left` it is unchanged by every permutation of the three
sides. -/
theorem boxPoly_swap_right : boxPoly R a c b = boxPoly R a b c :=
  Fintype.sum_equiv ((Function.Involutive.toPerm _ rowConj_rowConj).subtypeEquiv
    fun _ => isInBox_rowConj.symm) _ _ fun π => congrArg (X ^ ·) (size_rowConj π.val).symm

variable {a b c}

/-- If a side of the box is zero, the generating polynomial is `1`, the contribution of the empty
plane partition. -/
theorem boxPoly_eq_one (h : a = 0 ∨ b = 0 ∨ c = 0) : boxPoly R a b c = 1 := by
  rw [boxPoly_def]
  exact (Fintype.sum_eq_single ⟨0, isInBox_zero⟩ fun π hπ =>
    absurd (Subtype.ext ((isInBox_iff_eq_zero h).1 π.property)) hπ).trans (by simp)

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
  simp only [boxPoly_def, finsetSum_coeff, coeff_X_pow]
  refine (Fintype.sum_eq_single ⟨0, isInBox_zero⟩ fun π hπ => ?_).trans ?_
  · exact ite_eq_right fun h => hπ (Subtype.ext (size_eq_zero.1 h.symm))
  · simp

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
