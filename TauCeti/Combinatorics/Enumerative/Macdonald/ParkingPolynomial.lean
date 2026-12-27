/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence
public import TauCeti.Combinatorics.Enumerative.Macdonald.AttackCharacteristic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite parking polynomials

This file defines finite-alphabet parking polynomials using Dyck area sequences,
decreasing vertical labels, and ordered attacks. The parking words on one Dyck
path are counted by the characteristic function of the attacks of the path, with
a corner of weight zero for each pair of successive north steps
(`sum_wordParking_eq_attackCharacteristic`). It follows that the parking
polynomial is symmetric (`parkingPolynomial_isSymmetric`), homogeneous
(`parkingPolynomial_isHomogeneous`) and stable in the alphabet
(`aeval_snoc_zero_parkingPolynomial`), and that labels increasing in the columns
give the same polynomials (`sum_increasing_eq_attackCharacteristic`). The functions satisfying the
area-sequence predicate `DyckArea` are identified with the structure
`TauCeti.DyckArea n` of area sequences by `dyckAreaEquiv`. The file also proves
that the parking polynomial of size zero is `1`, and the size-one formula
identifying the parking polynomial with the sum of the alphabet variables.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.2.
* J. Haglund, M. Haiman, N. Loehr, J. B. Remmel and A. Ulyanov, *A combinatorial formula for
  the character of the diagonal coinvariants*, arXiv:math/0310424.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open scoped BigOperators

/-- Integer polynomial coefficients in the two independent parameters `q` and `t`. -/
abbrev Coefficients := MvPolynomial (Fin 2) ℤ

/-- Finite-alphabet polynomials over the `q,t` coefficient ring. -/
abbrev ParkingPoly (m : ℕ) := MvPolynomial (Fin m) Coefficients

/-- The dinv parameter. -/
def q : Coefficients := MvPolynomial.X 0

/-- The area parameter. -/
def t : Coefficients := MvPolynomial.X 1

/-- The dinv parameter is the first coefficient variable. -/
theorem q_def : q = MvPolynomial.X 0 :=
  (rfl)

/-- The area parameter is the second coefficient variable. -/
theorem t_def : t = MvPolynomial.X 1 :=
  (rfl)

/-- Area sequences of paths above the diagonal, indexed by zero-based rows. -/
def DyckArea {n : ℕ} (a : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (a i).val ≤ i.val) ∧
  ∀ i j : Fin n, j.val = i.val + 1 → (a j).val ≤ (a i).val + 1

/-- Decreasing labels on successive vertical north steps. -/
def wordParking {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    i.val + 1 - (a i).val = j.val + 1 - (a j).val → w j < w i

/-- The ordered primary and secondary attacks between two rows of an area sequence. -/
def attack {n : ℕ} (a : Fin n → Fin n) (i j : Fin n) : Prop :=
  (i < j ∧ a i = a j) ∨ (j < i ∧ (a j).val = (a i).val + 1)

/-- The sum of a Dyck area sequence. -/
def area {n : ℕ} (a : Fin n → Fin n) : ℕ := ∑ i, (a i).val

/-- The number of ordered attacks whose word labels are strictly decreasing. -/
def wordDinv {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : Fin n × Fin n ↦
    attack a ij.fst ij.snd ∧ w ij.snd < w ij.fst)).card

/-- The finite parking polynomial weighted by dinv, area, and word-label monomials. -/
def parkingPolynomial (n m : ℕ) : ParkingPoly m := by
  classical
  exact ∑ a ∈ (Finset.univ.filter (fun a : Fin n → Fin n ↦ DyckArea a)),
    ∑ w ∈ (Finset.univ.filter (fun w : Fin n → Fin m ↦ wordParking a w)),
      MvPolynomial.C (q ^ wordDinv a w * t ^ area a) * ∏ i, MvPolynomial.X (w i)

/-- Unfolding `DyckArea` into its row and adjacent-row bounds. -/
theorem dyckArea_iff {n : ℕ} (a : Fin n → Fin n) :
    DyckArea a ↔ (∀ i : Fin n, (a i).val ≤ i.val) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → (a j).val ≤ (a i).val + 1 :=
  (Iff.rfl)

/-- Unfolding `wordParking`: labels decrease along successive vertical steps. -/
theorem wordParking_iff {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordParking a w ↔ ∀ i j : Fin n, j.val = i.val + 1 →
      i.val + 1 - (a i).val = j.val + 1 - (a j).val → w j < w i :=
  (Iff.rfl)

/-- Unfolding `attack` into primary and secondary attacks. -/
theorem attack_iff {n : ℕ} (a : Fin n → Fin n) (i j : Fin n) :
    attack a i j ↔ (i < j ∧ a i = a j) ∨ (j < i ∧ (a j).val = (a i).val + 1) :=
  (Iff.rfl)

/-- `area` is the sum of the area sequence. -/
theorem area_def {n : ℕ} (a : Fin n → Fin n) : area a = ∑ i, (a i).val :=
  (rfl)

open Classical in
/-- `wordDinv` counts the attacks whose labels decrease. -/
theorem wordDinv_eq_card {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordDinv a w = (Finset.univ.filter (fun ij : Fin n × Fin n ↦
      attack a ij.fst ij.snd ∧ w ij.snd < w ij.fst)).card :=
  (rfl)

open Classical in
/-- `parkingPolynomial` as a double sum over Dyck area sequences and parking words. -/
theorem parkingPolynomial_eq_sum (n m : ℕ) :
    parkingPolynomial n m =
      ∑ a ∈ (Finset.univ.filter (fun a : Fin n → Fin n ↦ DyckArea a)),
        ∑ w ∈ (Finset.univ.filter (fun w : Fin n → Fin m ↦ wordParking a w)),
          MvPolynomial.C (q ^ wordDinv a w * t ^ area a) * ∏ i, MvPolynomial.X (w i) :=
  (rfl)

/-! ### The two carriers of area sequences -/

section Carriers

variable {n : ℕ}

/-- An area sequence, with values in `Fin n`, satisfies the area-sequence predicate. -/
theorem dyckArea_toFin (a : TauCeti.DyckArea n) : DyckArea a.toFin :=
  (dyckArea_iff _).mpr ⟨fun j ↦ by simpa using a.apply_le j,
    fun _ _ hij ↦ by simpa using a.apply_le_apply_add_one hij⟩

/-- The area sequences of size `n` are the functions `Fin n → Fin n` satisfying the area-sequence
predicate. -/
def dyckAreaEquiv (n : ℕ) : TauCeti.DyckArea n ≃ {a : Fin n → Fin n // DyckArea a} where
  toFun a := ⟨a.toFin, dyckArea_toFin a⟩
  invFun a :=
    { toFun := fun j ↦ a.val j
      toFun_eq_zero' := fun j hj ↦ Nat.le_zero.mp (hj ▸ ((dyckArea_iff _).mp a.property).1 j)
      toFun_le_add_one' := fun i j hij ↦ ((dyckArea_iff _).mp a.property).2 i j hij }
  left_inv a := TauCeti.DyckArea.ext fun _ ↦ by simp
  right_inv a := Subtype.ext (funext fun _ ↦ Fin.ext (by simp))

@[simp]
theorem coe_dyckAreaEquiv_apply (a : TauCeti.DyckArea n) : (dyckAreaEquiv n a : Fin n → Fin n) =
    a.toFin := by
  simp [dyckAreaEquiv]

@[simp]
theorem dyckAreaEquiv_symm_apply_apply (a : {a : Fin n → Fin n // DyckArea a}) (j : Fin n) :
    (dyckAreaEquiv n).symm a j = a.val j := by
  simp [dyckAreaEquiv]

/-- The area of an area sequence agrees with the area of its values in `Fin n`. -/
@[simp]
theorem area_toFin (a : TauCeti.DyckArea n) : area a.toFin = a.area := by
  simp [area_def, TauCeti.DyckArea.area_def]

/-- A sum over the functions satisfying the area-sequence predicate is a sum over area
sequences. -/
theorem sum_filter_dyckArea {M : Type*} [AddCommMonoid M] [DecidablePred (DyckArea (n := n))]
    (f : (Fin n → Fin n) → M) :
    ∑ a : Fin n → Fin n with DyckArea a, f a = ∑ a : TauCeti.DyckArea n, f a.toFin := by
  rw [Finset.sum_subtype (Finset.univ.filter DyckArea) (p := DyckArea) (by simp),
    ← (dyckAreaEquiv n).sum_comp]
  simp

end Carriers

-- The two-row area sequence `[0, 1]` satisfies both Dyck-area conditions.
example : DyckArea (fun i : Fin 2 ↦ i) := by
  constructor
  · intro i
    exact le_rfl
  · intro i j _hij
    omega

-- The sequence `[0, 0, 2]` satisfies every row bound but fails the adjacent-row bound.
example :
    (∀ i : Fin 3, ((if i = 2 then 2 else 0 : Fin 3)).val ≤ i.val) ∧
      ¬ DyckArea (fun i : Fin 3 ↦ if i = 2 then 2 else 0) := by
  constructor
  · intro i
    split_ifs <;> omega
  · intro h
    have hadj := h.2 (1 : Fin 3) (2 : Fin 3) (by decide)
    simp at hadj

-- On area sequence `[0, 1]`, decreasing labels `[1, 0]` form a parking word.
example :
    wordParking (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ 1 - i) := by
  intro i j hij _
  have hi : i = 0 := by
    apply Fin.ext
    omega
  have hj : j = 1 := by
    apply Fin.ext
    omega
  subst i
  subst j
  decide

-- On area sequence `[0, 1]`, increasing labels `[0, 1]` do not form a parking word.
example :
    ¬ wordParking (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i) := by
  intro h
  have hlabels := h (0 : Fin 2) (1 : Fin 2) (by decide) (by decide)
  simp at hlabels

-- Rows zero and one form a primary attack in the constant two-row area sequence.
example : attack (fun _ : Fin 2 ↦ 0) 0 1 := by
  exact Or.inl ⟨by decide, rfl⟩

-- Rows two and one form a secondary attack in area sequence `[0, 1, 0]`.
example :
    attack (fun i : Fin 3 ↦ if i = 1 then 1 else 0) 2 1 := by
  exact Or.inr ⟨by decide, by decide⟩

/-- Every size-one sequence is a Dyck area sequence. -/
@[simp]
theorem dyckArea_fin_one (a : Fin 1 → Fin 1) : DyckArea a := by
  constructor
  · intro i
    omega
  · intro i j hij
    omega

/-- Every size-one word is a parking word. -/
@[simp]
theorem wordParking_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordParking a w := by
  intro i j hij _
  omega

/-- There are no attacks in a size-one area sequence. -/
@[simp]
theorem not_attack_fin_one (a : Fin 1 → Fin 1) (i j : Fin 1) :
    ¬ attack a i j := by
  simp only [attack, not_or, not_and]
  constructor <;> intro _ <;> omega

/-- Size-one parking words have dinv zero. -/
@[simp]
theorem wordDinv_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordDinv a w = 0 := by
  classical
  simp [wordDinv, not_attack_fin_one]

/-- Size-one area sequences have area zero. -/
@[simp]
theorem area_fin_one (a : Fin 1 → Fin 1) : area a = 0 := by
  simp [area]

/-- The parking polynomial of size `0` is `1`. -/
@[simp]
theorem parkingPolynomial_zero (m : ℕ) : parkingPolynomial 0 m = 1 := by
  classical
  simp [parkingPolynomial_eq_sum, dyckArea_iff, wordParking_iff, wordDinv_eq_card, area_def]

/-- The size-one parking polynomial is the sum of the finite alphabet variables. -/
@[simp]
theorem parkingPolynomial_one (m : ℕ) :
    parkingPolynomial 1 m = ∑ i : Fin m, MvPolynomial.X i := by
  classical
  have hlabels :
      (∑ w : Fin 1 → Fin m, (MvPolynomial.X (w 0) : ParkingPoly m)) =
        ∑ i : Fin m, (MvPolynomial.X i : ParkingPoly m) := by
    simpa using
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m))
        (fun i : Fin m ↦ (MvPolynomial.X i : ParkingPoly m)))
  simpa [parkingPolynomial, dyckArea_fin_one, wordParking_fin_one,
    wordDinv_fin_one, area_fin_one, Fin.prod_univ_one] using hlabels

/-! ### Attack sets of area sequences -/

section AttackSet

variable {n m : ℕ} (a : Fin n → Fin n)

open Classical in
/-- The finite set of ordered attacks between the rows of an area sequence. -/
def attackSet : Finset (Fin n × Fin n) :=
  {e | attack a e.1 e.2}

@[simp]
theorem mem_attackSet {e : Fin n × Fin n} : e ∈ attackSet a ↔ attack a e.1 e.2 := by
  simp [attackSet]

/-- The pairs of successive rows of an area sequence whose north steps lie in the same column:
those along which the area increases by one. -/
def columnSet : Finset (Fin n × Fin n) :=
  {e | e.2.val = e.1.val + 1 ∧ (a e.2).val = (a e.1).val + 1}

@[simp]
theorem mem_columnSet {e : Fin n × Fin n} :
    e ∈ columnSet a ↔ e.2.val = e.1.val + 1 ∧ (a e.2).val = (a e.1).val + 1 := by
  simp [columnSet]

/-- The attacks of an area sequence are interval-closed when the rows are read by increasing area,
and from the bottom up within one area. -/
theorem isAttackSet_attackSet : IsAttackSet (fun i ↦ toLex (a i, i)) (attackSet a) where
  lt i j h := by
    simp only [mem_attackSet, attack_iff, Prod.Lex.toLex_lt_toLex] at h ⊢
    omega
  mem_of_le i j i' j' h h₁ h₂ h₃ := by
    simp only [mem_attackSet, attack_iff, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex] at *
    omega

/-- Adding to the attacks of an area sequence a pair of successive rows in the same column leaves
them interval-closed. -/
theorem isAttackSet_insert_attackSet {c : Fin n × Fin n} (hc : c ∈ columnSet a) :
    IsAttackSet (fun i ↦ toLex (a i, i)) (insert c (attackSet a)) where
  lt i j h := by
    rcases Finset.mem_insert.mp h with rfl | h
    · simp only [mem_columnSet, Prod.Lex.toLex_lt_toLex] at hc ⊢
      omega
    · exact (isAttackSet_attackSet a).lt h
  mem_of_le i j i' j' h h₁ h₂ h₃ := by
    rcases Finset.mem_insert.mp h with rfl | h
    · have hne : i' = j' → a i' = a j' := congrArg a
      simp only [Finset.mem_insert, Prod.mk.injEq, mem_attackSet, mem_columnSet, attack_iff,
        Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex] at *
      omega
    · exact Finset.mem_insert_of_mem ((isAttackSet_attackSet a).mem_of_le h h₁ h₂ h₃)

/-- Successive rows in the same column do not attack each other. -/
theorem disjoint_columnSet_attackSet : Disjoint (columnSet a) (attackSet a) := by
  refine Finset.disjoint_left.mpr fun c hc hc' ↦ ?_
  simp only [mem_columnSet, mem_attackSet, attack_iff] at hc hc'
  omega

/-- The dinv of a word is its number of inversions along the attacks. -/
theorem wordDinv_eq_attackInv (w : Fin n → Fin m) : wordDinv a w = attackInv (attackSet a) w := by
  classical
  rw [wordDinv_eq_card, attackInv_def]
  congr 1
  ext e
  simp

variable {a} in
/-- A parking word is a word whose labels decrease along successive rows in the same column. -/
theorem wordParking_iff_forall_mem_columnSet (ha : ∀ i, (a i).val ≤ i.val) (w : Fin n → Fin m) :
    wordParking a w ↔ ∀ c ∈ columnSet a, w c.2 < w c.1 := by
  simp only [wordParking_iff, mem_columnSet, Prod.forall, and_imp]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun hij ↦
    imp_congr_left ?_
  have hi := ha i
  have hj := ha j
  omega

open Classical in
variable {a} in
/-- The parking words on one Dyck path, weighted by dinv, are counted by the characteristic
function of its attacks, with a corner of weight zero for each pair of successive rows in the same
column. -/
theorem sum_wordParking_eq_attackCharacteristic {R : Type*} [CommSemiring R]
    (ha : ∀ i, (a i).val ≤ i.val) (r : R) :
    (∑ w : Fin n → Fin m with wordParking a w,
      MvPolynomial.C (r ^ wordDinv a w) * ∏ i, MvPolynomial.X (w i)) =
        attackCharacteristic m (attackSet a) (columnSet a) 0 r := by
  rw [attackCharacteristic_zero]
  simp only [wordParking_iff_forall_mem_columnSet ha, wordDinv_eq_attackInv]

open Classical in
variable {a} in
/-- The parking words on one Dyck path, weighted by dinv and area, are counted by the
characteristic function of its attacks scaled by the area weight, with a corner of weight zero for
each pair of successive rows in the same column. -/
theorem sum_wordParking_area_eq_attackCharacteristic (ha : ∀ i, (a i).val ≤ i.val) :
    (∑ w : Fin n → Fin m with wordParking a w,
      MvPolynomial.C (q ^ wordDinv a w * t ^ area a) * ∏ i, MvPolynomial.X (w i)) =
        MvPolynomial.C (t ^ area a) *
          attackCharacteristic m (attackSet a) (columnSet a) 0 q := by
  rw [← sum_wordParking_eq_attackCharacteristic ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_comm (q ^ _), MvPolynomial.C_mul, mul_assoc]

/-- The characteristic function of the attacks of an area sequence is symmetric, for all weights of
the pairs of successive rows in the same column. -/
theorem attackCharacteristic_attackSet_isSymmetric {R : Type*} [CommRing R]
    (wt : Fin n × Fin n → R) (r : R) :
    (attackCharacteristic m (attackSet a) (columnSet a) wt r).IsSymmetric :=
  attackCharacteristic_isSymmetric (isAttackSet_attackSet a)
    (fun _ _ h ↦ congrArg Prod.snd (toLex.injective h))
    (fun _ ↦ isAttackSet_insert_attackSet a) (disjoint_columnSet_attackSet a) wt r

/-- The words whose labels increase along each pair of successive rows in the same column, weighted
by `r` to the number of attacks along which the labels increase, are counted by the characteristic
function of the attacks, with a corner of weight zero for each such pair. For an area sequence this
is the same polynomial as for labels decreasing in the columns
(`sum_wordParking_eq_attackCharacteristic`). -/
theorem sum_increasing_eq_attackCharacteristic {R : Type*} [CommRing R] (r : R) :
    (∑ w : Fin n → Fin m with ∀ c ∈ columnSet a, w c.1 < w c.2,
      MvPolynomial.C (r ^ ((attackSet a).filter fun e ↦ w e.1 < w e.2).card) *
        ∏ i, MvPolynomial.X (w i)) =
        attackCharacteristic m (attackSet a) (columnSet a) 0 r := by
  -- Reversing the alphabet exchanges increasing and decreasing labels, both in the columns and
  -- along the attacks, and fixes the characteristic function because it is symmetric.
  rw [← attackCharacteristic_attackSet_isSymmetric (m := m) a 0 r Fin.revPerm,
    attackCharacteristic_zero, map_sum]
  refine Finset.sum_equiv ((Equiv.refl _).arrowCongr Fin.revPerm) (fun w ↦ ?_) fun w _ ↦ ?_
  · simp
  · simp [attackInv_def]

end AttackSet

/-! ### Symmetry, homogeneity and stability -/

section SumAttackCharacteristic

variable {ι R : Type*} {n : ℕ} (s : Finset ι) (a : ι → Fin n → Fin n)

/-- A linear combination of characteristic functions of attack sets of area sequences is
symmetric. -/
theorem sum_C_mul_attackCharacteristic_isSymmetric [CommRing R] {m : ℕ} (c : ι → R)
    (wt : Fin n × Fin n → R) (r : R) :
    (∑ i ∈ s, MvPolynomial.C (c i) *
      attackCharacteristic m (attackSet (a i)) (columnSet (a i)) wt r).IsSymmetric :=
  (MvPolynomial.symmetricSubalgebra (Fin m) R).sum_mem fun i _ ↦
    (MvPolynomial.IsSymmetric.C _).mul (attackCharacteristic_attackSet_isSymmetric (a i) wt r)

/-- A linear combination of characteristic functions of attack sets of area sequences of size `n`
is homogeneous of degree `n`. -/
theorem sum_C_mul_attackCharacteristic_isHomogeneous [CommSemiring R] {m : ℕ} (c : ι → R)
    (wt : Fin n × Fin n → R) (r : R) :
    (∑ i ∈ s, MvPolynomial.C (c i) *
      attackCharacteristic m (attackSet (a i)) (columnSet (a i)) wt r).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (attackCharacteristic_isHomogeneous (m := m) (attackSet (a i)) (columnSet (a i))
    wt r).C_mul (c i)

/-- Linear combinations of characteristic functions of attack sets of area sequences are stable:
setting the last of `m + 1` variables to zero gives the same combination in `m` variables. -/
theorem aeval_snoc_zero_sum_C_mul_attackCharacteristic [CommSemiring R] {m : ℕ} (c : ι → R)
    (wt : Fin n × Fin n → R) (r : R) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin m → MvPolynomial (Fin m) R) 0)
      (∑ i ∈ s, MvPolynomial.C (c i) *
        attackCharacteristic (m + 1) (attackSet (a i)) (columnSet (a i)) wt r) =
      ∑ i ∈ s, MvPolynomial.C (c i) *
        attackCharacteristic m (attackSet (a i)) (columnSet (a i)) wt r := by
  simp only [map_sum, map_mul, aeval_snoc_zero_attackCharacteristic, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]

end SumAttackCharacteristic

open Classical in
/-- The parking polynomial as a sum over Dyck paths of characteristic functions of attack sets,
weighted by area. -/
theorem parkingPolynomial_eq_sum_attackCharacteristic (n m : ℕ) :
    parkingPolynomial n m = ∑ a : Fin n → Fin n with DyckArea a,
      MvPolynomial.C (t ^ area a) * attackCharacteristic m (attackSet a) (columnSet a) 0 q := by
  rw [parkingPolynomial_eq_sum]
  exact Finset.sum_congr rfl fun a ha ↦
    sum_wordParking_area_eq_attackCharacteristic (Finset.mem_filter.mp ha).2.1

/-- **The parking polynomial is symmetric** in the variables of the alphabet. -/
theorem parkingPolynomial_isSymmetric (n m : ℕ) : (parkingPolynomial n m).IsSymmetric := by
  classical
  rw [parkingPolynomial_eq_sum_attackCharacteristic]
  exact sum_C_mul_attackCharacteristic_isSymmetric _ _ _ 0 q

/-- The parking polynomial of size `n` is homogeneous of degree `n`. -/
theorem parkingPolynomial_isHomogeneous (n m : ℕ) : (parkingPolynomial n m).IsHomogeneous n := by
  classical
  rw [parkingPolynomial_eq_sum_attackCharacteristic]
  exact sum_C_mul_attackCharacteristic_isHomogeneous _ _ _ 0 q

/-- The parking polynomials are stable: setting the last of `m + 1` variables to zero gives the
parking polynomial in `m` variables. -/
theorem aeval_snoc_zero_parkingPolynomial (n m : ℕ) :
    MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin m → ParkingPoly m) 0)
      (parkingPolynomial n (m + 1)) = parkingPolynomial n m := by
  classical
  simp only [parkingPolynomial_eq_sum_attackCharacteristic]
  exact aeval_snoc_zero_sum_C_mul_attackCharacteristic _ _ _ 0 q

end

end TauCeti.MacdonaldParkingFunctions
