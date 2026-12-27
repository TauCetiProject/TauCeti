/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Data.Fin.Tuple.Standardize
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition.Fundamental
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finset.Card
import TauCeti.Order.Preorder.Finite
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Adjacent

/-!
# Characteristic functions of attack sets

Let `E` be a finite set of ordered pairs, the *attacks*, on a finite set of positions. A word `w`
gives each position a letter of a finite alphabet, and an attack `(i, j)` is an inversion of `w`
when `w j < w i`. The characteristic function of `E` is the sum over all words of
`q ^ (number of inversions)` times the monomial of the word. More generally, each pair of a second
set `K` of *corners* carries a weight, and a word is multiplied by the weights of the corners
`(i, j)` with `w i ≤ w j`. At weight zero this imposes the strict condition `w j < w i` at every
corner, which is the condition that labels decrease in the columns of a Dyck path. The generating
functions of parking words on a fixed Dyck path are of this form.

The main result is that these polynomials are symmetric when `E` is *interval-closed* for a linear
ordering of the positions, and stays so when a corner is added to it. The proof is elementary:

* the words in two letters satisfy a recurrence that deletes a maximal attack `(a, b)`; its
  correction term carries one factor `q` for each position strictly between `a` and `b`, which
  makes exactly one inversion with them whatever its letter (`twoLetterSum_eq_erase_add`);
* fixing the positions of all other letters reduces the exchange of two adjacent variables to the
  case of two letters (`attackCharacteristic_empty_isSymmetric`);
* a corner is removed by comparing `E` with the attack set to which the corner is added
  (`sub_one_mul_attackCharacteristic_insert`), and dividing by `q - 1` over a universal
  coefficient ring (`attackCharacteristic_isSymmetric`).

The displayed two-letter recurrence of Carlsson and Mellit omits the power of `q` from the
intermediate positions; it is included here, as their preceding inversion count requires.

## Main definitions

* `attackInv`: the number of attacks that are inversions of a word.
* `attackCharacteristic`: the characteristic function of an attack set with weighted corners.
* `IsAttackSet`: interval-closed sets of attacks.
* `twoLetterSum`: the generating function of the words in two letters.

## Main results

* `attackCharacteristic_isSymmetric`: symmetry of the characteristic function with weighted
  corners.
* `attackCharacteristic_eq_sum_fundamentalQuasisymmetric`: when all attacks and corners point
  forwards in a reading order, grouping words by their standardization in that order expands the
  characteristic function in fundamental quasisymmetric polynomials, indexed by inverse descent
  sets. This needs neither interval closure nor symmetry; the standardization classes are
  evaluated by `TauCeti.sum_prod_X_filter_standardize_eq`.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §3.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  arXiv:math/0409538v1, §10.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open Finset MvPolynomial

variable {ι κ α R S : Type*} {m : ℕ}

/-! ### Definitions -/

section Definitions

section AttackInv

variable [LT α] [DecidableLT α]

/-- The number of attacks `(i, j)` in `E` that are inversions of the word `w`, that is, whose
labels strictly decrease: `w j < w i`. -/
def attackInv (E : Finset (ι × ι)) (w : ι → α) : ℕ :=
  #{e ∈ E | w e.2 < w e.1}

theorem attackInv_def (E : Finset (ι × ι)) (w : ι → α) :
    attackInv E w = #{e ∈ E | w e.2 < w e.1} :=
  (rfl)

@[simp]
theorem attackInv_empty (w : ι → α) : attackInv ∅ w = 0 := by
  simp [attackInv]

/-- Adding a new attack adds one inversion exactly when the labels of the attack decrease. -/
theorem attackInv_insert [DecidableEq ι] {E : Finset (ι × ι)} {e : ι × ι} (he : e ∉ E)
    (w : ι → α) :
    attackInv (insert e E) w = attackInv E w + if w e.2 < w e.1 then 1 else 0 := by
  rw [attackInv, attackInv, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [he])]
  · rw [add_zero]

end AttackInv

variable [Fintype ι] [DecidableEq ι] [CommSemiring R]

variable (m) in
/-- The characteristic function of the attack set `E` with corners `K` weighted by `wt`, in the
alphabet `Fin m`: the sum over all words `w` of `q` to the number of inversions among the attacks,
times the weights of the corners `(i, j)` with `w i ≤ w j`, times the monomial of `w`. -/
def attackCharacteristic (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    MvPolynomial (Fin m) R :=
  ∑ w : ι → Fin m, C (q ^ attackInv E w * ∏ c ∈ K with w c.1 ≤ w c.2, wt c) * ∏ i, X (w i)

theorem attackCharacteristic_def (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    attackCharacteristic m E K wt q = ∑ w : ι → Fin m,
      C (q ^ attackInv E w * ∏ c ∈ K with w c.1 ≤ w c.2, wt c) * ∏ i, X (w i) :=
  (rfl)

/-- Without corners, the characteristic function counts all words by their inversions. -/
theorem attackCharacteristic_empty_right (E : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    attackCharacteristic m E ∅ wt q =
      ∑ w : ι → Fin m, C (q ^ attackInv E w) * ∏ i, X (w i) := by
  simp [attackCharacteristic]

/-- With all corner weights zero, the characteristic function is the sum over the words whose
labels strictly decrease at every corner. -/
theorem attackCharacteristic_zero (E K : Finset (ι × ι)) (q : R) :
    attackCharacteristic m E K 0 q =
      ∑ w : ι → Fin m with ∀ c ∈ K, w c.2 < w c.1, C (q ^ attackInv E w) * ∏ i, X (w i) := by
  rw [attackCharacteristic, sum_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  have hc (c : ι × ι) : (if w c.1 ≤ w c.2 then (0 : ι × ι → R) c else 1) =
      if w c.2 < w c.1 then 1 else 0 := by
    simp only [← not_lt, ite_not, Pi.zero_apply]
  simp only [prod_filter, hc, prod_boole]
  split_ifs <;> simp

/-- A corner of weight one can be removed. -/
theorem attackCharacteristic_insert_of_eq_one (E K : Finset (ι × ι)) {wt : ι × ι → R} {c : ι × ι}
    (hc : wt c = 1) (q : R) :
    attackCharacteristic m E (insert c K) wt q = attackCharacteristic m E K wt q := by
  refine sum_congr rfl fun w _ ↦ ?_
  rw [filter_insert]
  split_ifs
  · rw [prod_insert_one hc]
  · rfl

/-- With all corner weights one, the corners impose no condition: the characteristic function is
the one without corners. -/
theorem attackCharacteristic_one (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    attackCharacteristic m E K 1 q = attackCharacteristic m E ∅ wt q := by
  simp [attackCharacteristic]

/-- The characteristic function commutes with a change of coefficients. -/
@[simp]
theorem map_attackCharacteristic [CommSemiring S] (f : R →+* S) (E K : Finset (ι × ι))
    (wt : ι × ι → R) (q : R) :
    map f (attackCharacteristic m E K wt q) = attackCharacteristic m E K (f ∘ wt) (f q) := by
  simp [attackCharacteristic, map_sum, map_prod]

/-- The characteristic function is homogeneous, of degree the number of positions. -/
theorem attackCharacteristic_isHomogeneous (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    (attackCharacteristic m E K wt q).IsHomogeneous (Fintype.card ι) :=
  IsHomogeneous.sum _ _ _ fun w _ ↦ (isHomogeneous_prod_X (R := R) w).C_mul _

/-- The characteristic functions in the alphabets `Fin m` are stable: setting the last of `m + 1`
variables to zero gives the characteristic function in `m` variables. -/
theorem aeval_snoc_zero_attackCharacteristic (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) :
    aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0)
      (attackCharacteristic (m + 1) E K wt q) = attackCharacteristic m E K wt q := by
  simp only [attackCharacteristic, map_sum, map_mul, map_prod, aeval_X, algHom_C]
  symm
  refine Fintype.sum_of_injective (fun w : ι → Fin m ↦ Fin.castSucc ∘ w)
    (Fin.castSucc_injective m).comp_left _ _ (fun w hw ↦ ?_) (fun w ↦ ?_)
  · obtain ⟨i, hi⟩ : ∃ i, w i = Fin.last m := by
      by_contra! h
      exact hw ⟨fun i ↦ (w i).castPred (h i), funext fun i ↦ Fin.castSucc_castPred _ (h i)⟩
    rw [prod_eq_zero (mem_univ i) (by rw [hi, Fin.snoc_last]), mul_zero]
  · simp [attackInv, algebraMap_eq]

/-- **Changing a corner into an attack**: `q - 1` times the characteristic function with an
additional corner `c` is a combination of those of `E` and of `E` with the attack `c` added, both
without the corner `c`. -/
theorem sub_one_mul_attackCharacteristic_insert {R : Type*} [CommRing R] {E K : Finset (ι × ι)}
    {c : ι × ι} (hE : c ∉ E) (hK : c ∉ K) (wt : ι × ι → R) (q : R) :
    C (q - 1) * attackCharacteristic m E (insert c K) wt q =
      C (q * wt c - 1) * attackCharacteristic m E K wt q +
        C (1 - wt c) * attackCharacteristic m (insert c E) K wt q := by
  simp only [attackCharacteristic, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [← mul_assoc, ← C_mul, ← add_mul, ← C_add]
  congr 2
  rw [attackInv_insert hE, filter_insert]
  split_ifs with h₁ h₂ h₂
  · exact absurd h₂ (not_lt.mpr h₁)
  · rw [prod_insert (by simp [hK])]
    ring
  · ring
  · exact absurd (not_le.mp h₁) h₂

end Definitions

/-! ### Interval-closed attack sets -/

section IsAttackSet

variable [Preorder κ]

/-- A set `E` of attacks is interval-closed for the reading positions `p` when every attack goes
forward, and with an attack `(i, j)` it contains every pair of positions, in increasing order,
that lie between `i` and `j`. When finitely many positions are read in a linear order and `p` is
injective, so that distinct positions are read at distinct places, these are the sets of cells
between a Dyck path and the diagonal. -/
structure IsAttackSet (p : ι → κ) (E : Finset (ι × ι)) : Prop where
  /-- Every attack goes forward in the reading order. -/
  lt : ∀ ⦃i j⦄, (i, j) ∈ E → p i < p j
  /-- The pairs nested inside an attack are attacks. -/
  mem_of_le : ∀ ⦃i j i' j'⦄, (i, j) ∈ E → p i ≤ p i' → p i' < p j' → p j' ≤ p j → (i', j') ∈ E

variable {p : ι → κ} {E F : Finset (ι × ι)}

@[simp]
theorem isAttackSet_empty (p : ι → κ) : IsAttackSet p ∅ where
  lt := by simp
  mem_of_le := by simp

theorem IsAttackSet.union [DecidableEq ι] (hE : IsAttackSet p E) (hF : IsAttackSet p F) :
    IsAttackSet p (E ∪ F) where
  lt _ _ h := (mem_union.mp h).elim (fun h ↦ hE.lt h) (fun h ↦ hF.lt h)
  mem_of_le _ _ _ _ h h₁ h₂ h₃ := mem_union.mpr <| (mem_union.mp h).imp
    (fun h ↦ hE.mem_of_le h h₁ h₂ h₃) (fun h ↦ hF.mem_of_le h h₁ h₂ h₃)

/-- Deleting an attack that is not nested inside another one leaves an interval-closed set. -/
theorem IsAttackSet.erase [DecidableEq ι] (hE : IsAttackSet p E) {a b : ι}
    (hab : ∀ i j, (i, j) ∈ E → p i ≤ p a → p b ≤ p j → (i, j) = (a, b)) :
    IsAttackSet p (E.erase (a, b)) where
  lt i j h := hE.lt (mem_of_mem_erase h)
  mem_of_le i j i' j' h h₁ h₂ h₃ := by
    refine mem_erase.mpr ⟨fun h' ↦ ?_, hE.mem_of_le (mem_of_mem_erase h) h₁ h₂ h₃⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ne_of_mem_erase h (hab i j (mem_of_mem_erase h) h₁ h₃)

end IsAttackSet

/-! ### Words in two letters -/

section TwoLetter

variable [DecidableEq ι] [LinearOrder κ]

/-- The generating function of the words in two letters `x < y` on the finite set `s` of
positions, by inversions along the attacks in `E`. A word is recorded by the set `A` of positions
of the larger letter `y`. -/
def twoLetterSum [CommSemiring R] (E : Finset (ι × ι)) (s : Finset ι) (q x y : R) : R :=
  ∑ A ∈ s.powerset, q ^ #{e ∈ E | e.1 ∈ A ∧ e.2 ∈ s \ A} * (x ^ #(s \ A) * y ^ #A)

theorem twoLetterSum_def [CommSemiring R] (E : Finset (ι × ι)) (s : Finset ι) (q x y : R) :
    twoLetterSum E s q x y =
      ∑ A ∈ s.powerset, q ^ #{e ∈ E | e.1 ∈ A ∧ e.2 ∈ s \ A} * (x ^ #(s \ A) * y ^ #A) :=
  (rfl)

@[simp]
theorem map_twoLetterSum {F : Type*} [CommSemiring R] [CommSemiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (E : Finset (ι × ι)) (s : Finset ι) (q x y : R) :
    f (twoLetterSum E s q x y) = twoLetterSum E s (f q) (f x) (f y) := by
  simp [twoLetterSum]

/-- Attacks that leave `s` do not contribute to the words on `s`. -/
theorem twoLetterSum_erase_of_notMem [CommSemiring R] (E : Finset (ι × ι)) {s : Finset ι}
    {a b : ι} (h : a ∉ s ∨ b ∉ s) (q x y : R) :
    twoLetterSum (E.erase (a, b)) s q x y = twoLetterSum E s q x y := by
  refine sum_congr rfl fun A hA ↦ ?_
  have hA := mem_powerset.mp hA
  congr 3
  ext ⟨i, j⟩
  simp only [mem_filter, mem_erase, mem_sdiff, ne_eq, Prod.mk.injEq]
  grind

variable {p : ι → κ} {E : Finset (ι × ι)} {s : Finset ι} {a b : ι}

/-- The inversions, other than `(a, b)`, of a word in two letters with the larger letter at `a` and
the smaller letter at `b`, for a maximal attack `(a, b)`: every position strictly between `a` and
`b` contributes exactly one, and the others avoid `a` and `b`. -/
private theorem card_filter_erase_insert (hE : IsAttackSet p E) (hab : (a, b) ∈ E)
    (hmax : ∀ i j, (i, j) ∈ E → p i ≤ p a → p b ≤ p j → (i, j) = (a, b))
    (hb : b ∈ s) {A : Finset ι} (hA : A ⊆ s \ {a, b}) :
    #{e ∈ E.erase (a, b) | e.1 ∈ insert a A ∧ e.2 ∈ s \ insert a A} =
      #{c ∈ s | p a < p c ∧ p c < p b} +
        #{e ∈ E.erase (a, b) | e.1 ∈ A ∧ e.2 ∈ (s \ {a, b}) \ A} := by
  have hlt := hE.lt hab
  have hsplit : {e ∈ E.erase (a, b) | e.1 ∈ insert a A ∧ e.2 ∈ s \ insert a A} =
      {c ∈ s | p a < p c ∧ p c < p b}.image (fun c ↦ if c ∈ A then (c, b) else (a, c)) ∪
        {e ∈ E.erase (a, b) | e.1 ∈ A ∧ e.2 ∈ (s \ {a, b}) \ A} := by
    ext ⟨i, j⟩
    have hmem : ∀ c, p a < p c → p c < p b → (a, c) ∈ E ∧ (c, b) ∈ E := fun c h₁ h₂ ↦
      ⟨hE.mem_of_le hab le_rfl h₁ h₂.le, hE.mem_of_le hab h₁.le h₂ le_rfl⟩
    have hleft : ∀ c, (a, c) ∈ E → c ≠ b → p a < p c ∧ p c < p b := fun c hc hcb ↦
      ⟨hE.lt hc, not_le.mp fun h ↦ hcb (Prod.mk.inj (hmax a c hc le_rfl h)).2⟩
    have hright : ∀ c, (c, b) ∈ E → c ≠ a → p a < p c ∧ p c < p b := fun c hc hca ↦
      ⟨not_le.mp fun h ↦ hca (Prod.mk.inj (hmax c b hc h le_rfl)).1, hE.lt hc⟩
    simp only [mem_filter, mem_union, mem_image, mem_erase, mem_insert, mem_sdiff, ne_eq,
      Prod.mk.injEq, mem_singleton]
    constructor
    · grind
    · rintro (⟨c, ⟨hcs, h₁, h₂⟩, hc⟩ | h)
      · have := hmem c h₁ h₂
        grind
      · grind
  rw [hsplit, card_union_of_disjoint, card_image_of_injOn]
  · intro c hc d _
    grind
  · rw [disjoint_left]
    simp only [mem_image, mem_filter, mem_sdiff, mem_insert, mem_singleton]
    grind

/-- **The two-letter recurrence.** Deleting a maximal attack `(a, b)` changes the generating
function of the words in two letters by `(q - 1) q ^ k x y` times that of the words on the
remaining positions, where `k` is the number of positions strictly between `a` and `b`. -/
theorem twoLetterSum_eq_erase_add [CommRing R] (hE : IsAttackSet p E) (hab : (a, b) ∈ E)
    (hmax : ∀ i j, (i, j) ∈ E → p i ≤ p a → p b ≤ p j → (i, j) = (a, b))
    (ha : a ∈ s) (hb : b ∈ s) (q x y : R) :
    twoLetterSum E s q x y = twoLetterSum (E.erase (a, b)) s q x y +
      (q - 1) * q ^ #{c ∈ s | p a < p c ∧ p c < p b} * (x * y) *
        twoLetterSum (E.erase (a, b)) (s \ {a, b}) q x y := by
  have hne : a ≠ b := fun h ↦ (hE.lt hab).ne (congrArg p h)
  rw [← sub_eq_iff_eq_add', twoLetterSum, twoLetterSum, ← sum_sub_distrib,
    ← sum_filter_of_ne (p := fun A ↦ a ∈ A ∧ b ∉ A), twoLetterSum, mul_sum]
  swap
  · refine fun A _ ↦ Not.imp_symm fun hA ↦ ?_
    have hnot : (a, b) ∉ {e ∈ E | e.1 ∈ A ∧ e.2 ∈ s \ A} := fun h ↦
      hA (by simpa [hb] using (mem_filter.mp h).2)
    rw [filter_erase, erase_eq_of_notMem hnot, sub_self]
  symm
  have hsub : ∀ A ∈ (s \ {a, b}).powerset, a ∉ A ∧ b ∉ A := fun A hA ↦
    ⟨fun h ↦ by simpa using mem_powerset.mp hA h, fun h ↦ by simpa using mem_powerset.mp hA h⟩
  refine sum_nbij' (insert a) (·.erase a) ?_ ?_ ?_ ?_ ?_ <;> intro A hA
  · simp only [mem_filter, mem_powerset, insert_subset_iff, mem_insert_self, mem_insert, true_and]
    exact ⟨⟨ha, (mem_powerset.mp hA).trans sdiff_subset⟩, by simp [hne.symm, (hsub A hA).2]⟩
  · simp only [mem_filter, mem_powerset] at hA
    refine mem_powerset.mpr fun c hc ↦ ?_
    obtain ⟨hca, hcA⟩ := mem_erase.mp hc
    have hcb : c ≠ b := fun h ↦ hA.2.2 (h ▸ hcA)
    simp [hA.1 hcA, hca, hcb]
  · exact erase_insert (hsub A hA).1
  · exact insert_erase (mem_filter.mp hA).2.1
  · obtain ⟨haA, hbA⟩ := hsub A hA
    have hA := mem_powerset.mp hA
    have hE' : #{e ∈ E | e.1 ∈ insert a A ∧ e.2 ∈ s \ insert a A} =
        #{e ∈ E.erase (a, b) | e.1 ∈ insert a A ∧ e.2 ∈ s \ insert a A} + 1 := by
      rw [filter_erase, card_erase_add_one]
      simp [hab, hb, hbA, hne.symm]
    have hx : #(s \ insert a A) = #((s \ {a, b}) \ A) + 1 := by
      have : (s \ {a, b}) \ A = s \ insert b (insert a A) := by
        rw [sdiff_sdiff, insert_union, singleton_union, insert_comm]
      rw [this, card_sdiff_insert_add_one (by simp [hb, hbA, hne.symm])]
    rw [hE', card_filter_erase_insert hE hab hmax hb hA, hx, card_insert_of_notMem haA]
    ring

/-- **Symmetry in two letters**: for an attack set that is interval-closed for an injective reading
order `p`, the generating function of the words in two letters is unchanged when the two variables
are exchanged. -/
theorem twoLetterSum_comm [CommRing R] (hE : IsAttackSet p E) (hp : Function.Injective p)
    (s : Finset ι) (q x y : R) : twoLetterSum E s q x y = twoLetterSum E s q y x := by
  induction hn : #E generalizing E s with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    have hpow (u v : R) : twoLetterSum ∅ s q u v = (v + u) ^ #s := by
      simpa [twoLetterSum, mul_comm] using (prod_add (fun _ ↦ v) (fun _ ↦ u) s).symm
    rw [hpow, hpow, add_comm]
  | succ n ih =>
    obtain ⟨a, b, hab, hmax⟩ := hp.exists_maximal_pair (card_pos.mp (by omega : 0 < #E))
    have hcard : #(E.erase (a, b)) = n := by rw [card_erase_of_mem hab, hn, Nat.add_sub_cancel]
    by_cases hs : a ∈ s ∧ b ∈ s
    · rw [twoLetterSum_eq_erase_add hE hab hmax hs.1 hs.2,
        twoLetterSum_eq_erase_add hE hab hmax hs.1 hs.2, ih (hE.erase hmax) s hcard,
        ih (hE.erase hmax) (s \ {a, b}) hcard, mul_comm x y]
    · have hs := not_and_or.mp hs
      rw [← twoLetterSum_erase_of_notMem E hs, ← twoLetterSum_erase_of_notMem E hs,
        ih (hE.erase hmax) s hcard]

end TwoLetter

/-! ### Symmetry -/

section Symmetry

variable [Fintype ι] [DecidableEq ι] [LinearOrder κ] {p : ι → κ} {E : Finset (ι × ι)}

/-- Raising the letter `c` to the next letter `d` at the positions in `A` adds the inversions from
the letters `d` in `A` to the remaining letters `c`. -/
private theorem attackInv_piecewise (E : Finset (ι × ι)) {c d : Fin m} (hcd : c ⋖ d)
    {v : ι → Fin m} (hv : ∀ i, v i ≠ d) {A : Finset ι} (hA : A ⊆ ({i | v i = c} : Finset ι)) :
    attackInv E (A.piecewise (fun _ ↦ d) v) = attackInv E v +
      #{e ∈ E | e.1 ∈ A ∧ e.2 ∈ ({i | v i = c} : Finset ι) \ A} := by
  have hlt := hcd.lt
  have hbetween : ∀ e : Fin m, c < e → d ≤ e := fun e ↦ hcd.ge_of_gt
  rw [attackInv, attackInv, ← card_union_of_disjoint]
  · congr 1
    ext ⟨i, j⟩
    have h₁ := hbetween (v i)
    have h₂ := hbetween (v j)
    simp only [piecewise, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]
    grind
  · rw [disjoint_left]
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    grind

/-- The characteristic function without corners, grouped by the positions of all letters other
than two consecutive letters `c` and `d`. The words `v` avoid the letter `d`, and the positions of
`c` in `v` carry the words in the two letters `c` and `d`. -/
private theorem attackCharacteristic_eq_sum_twoLetterSum [CommSemiring R] (E : Finset (ι × ι))
    (wt : ι × ι → R) (q : R) {c d : Fin m} (hcd : c ⋖ d) :
    attackCharacteristic m E ∅ wt q = ∑ v : ι → Fin m with ∀ i, v i ≠ d,
      C (q ^ attackInv E v) * (∏ i with v i ≠ c, X (v i)) *
        twoLetterSum E {i | v i = c} (C q) (X c) (X d) := by
  have hne := hcd.ne
  rw [attackCharacteristic_empty_right]
  simp only [twoLetterSum, mul_sum]
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ ↦ x.2.piecewise (fun _ ↦ d) x.1)
    (fun w _ ↦ ⟨fun i ↦ if w i = d then c else w i, ({i | w i = d} : Finset ι)⟩) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro w _
    simp only [mem_sigma, mem_filter_univ, mem_powerset]
    grind
  · rintro ⟨v, A⟩ hx
    simp only [mem_sigma, mem_filter_univ, mem_powerset] at hx
    obtain ⟨hv, hA⟩ := hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    constructor
    · ext1 i
      simp only [piecewise]
      grind
    · ext i
      simp only [piecewise, mem_filter_univ]
      grind
  · intro w _
    ext1 i
    simp only [piecewise, mem_filter_univ]
    grind
  · rintro ⟨v, A⟩ hx
    simp only [mem_sigma, mem_filter_univ, mem_powerset] at hx
    obtain ⟨hv, hA⟩ := hx
    dsimp only
    rw [attackInv_piecewise E hcd hv hA, prod_comp_piecewise_const X d hA, pow_add,
      C_mul, C_pow, C_pow]
    ring

/-- In the alphabet with two letters, the characteristic function without corners is the generating
function of the words in two letters on all positions. -/
theorem attackCharacteristic_two_empty_right [CommSemiring R] (E : Finset (ι × ι))
    (wt : ι × ι → R) (q : R) :
    attackCharacteristic 2 E ∅ wt q = twoLetterSum E univ (C q) (X 0) (X 1) := by
  have h01 : (0 : Fin 2) ⋖ 1 := Fin.covBy_of_val_add_one_eq rfl
  have hv : ({v : ι → Fin 2 | ∀ i, v i ≠ 1} : Finset (ι → Fin 2)) = {0} := by
    ext v
    simp only [mem_filter_univ, mem_singleton, funext_iff, Pi.zero_apply]
    exact forall_congr' fun i ↦ by omega
  rw [attackCharacteristic_eq_sum_twoLetterSum E wt q h01, hv, sum_singleton]
  simp [attackInv]

/-- **Symmetry without corners**: the characteristic function of an attack set that is
interval-closed for an injective reading order `p` is a symmetric polynomial. -/
theorem attackCharacteristic_empty_isSymmetric [CommRing R] (hE : IsAttackSet p E)
    (hp : Function.Injective p) (wt : ι × ι → R) (q : R) :
    (attackCharacteristic m E ∅ wt q).IsSymmetric := by
  rw [isSymmetric_iff_rename_adjacent_swap_eq]
  intro i
  set c : Fin m := ⟨i, by omega⟩
  set d : Fin m := ⟨i + 1, by omega⟩
  have hcd : c ⋖ d := Fin.covBy_of_val_add_one_eq rfl
  rw [attackCharacteristic_eq_sum_twoLetterSum E wt q hcd, map_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  have hv := mem_filter_univ _ |>.mp hv
  rw [map_mul, map_mul, map_prod, map_twoLetterSum]
  simp only [rename_C, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [twoLetterSum_comm hE hp]
  congr 2
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Equiv.swap_apply_of_ne_of_ne (mem_filter.mp hj).2 (hv j)]

/-- The case of `attackCharacteristic_isSymmetric` over a coefficient ring in which `q - 1` can be
cancelled. -/
private theorem attackCharacteristic_isSymmetric_of_isDomain [CommRing R] [IsDomain R]
    (hp : Function.Injective p) {q : R} (hq : q ≠ 1) (wt : ι × ι → R) (K : Finset (ι × ι))
    (hE : IsAttackSet p E) (hK : ∀ c ∈ K, IsAttackSet p (insert c E)) (hdisj : Disjoint K E) :
    (attackCharacteristic m E K wt q).IsSymmetric := by
  induction K using Finset.induction_on generalizing E with
  | empty => exact attackCharacteristic_empty_isSymmetric hE hp wt q
  | insert c K hc ih =>
    have hcE : c ∉ E := disjoint_left.mp hdisj (mem_insert_self c K)
    have hKE : Disjoint K E := hdisj.mono_left (subset_insert c K)
    have h₁ := ih hE (fun e he ↦ hK e (mem_insert_of_mem he)) hKE
    have h₂ := ih (hK c (mem_insert_self c K)) (fun e he ↦ by
      have := (hK e (mem_insert_of_mem he)).union (hK c (mem_insert_self c K))
      rwa [insert_union, union_eq_right.mpr (subset_insert c E)] at this)
      (disjoint_insert_right.mpr ⟨hc, hKE⟩)
    intro σ
    refine mul_left_cancel₀ (C_ne_zero.mpr (sub_ne_zero.mpr hq)) ?_
    have h := sub_one_mul_attackCharacteristic_insert (m := m) hcE hc wt q
    calc C (q - 1) * rename σ (attackCharacteristic m E (insert c K) wt q)
        = rename σ (C (q - 1) * attackCharacteristic m E (insert c K) wt q) := by simp
      _ = C (q - 1) * attackCharacteristic m E (insert c K) wt q := by
        rw [h, map_add, map_mul, map_mul, h₁ σ, h₂ σ, rename_C, rename_C]

/-- **Symmetry with weighted corners**: let `E` be an attack set that is interval-closed for an
injective reading order `p`, and let `K` be a set of corners, that is, of pairs outside `E` whose
addition to `E` leaves it interval-closed. Then the characteristic function of `E` is a symmetric
polynomial, for all weights of the corners and all values of `q`, including `q = 1`. -/
theorem attackCharacteristic_isSymmetric [CommRing R] (hE : IsAttackSet p E)
    (hp : Function.Injective p) {K : Finset (ι × ι)}
    (hK : ∀ c ∈ K, IsAttackSet p (insert c E)) (hdisj : Disjoint K E) (wt : ι × ι → R) (q : R) :
    (attackCharacteristic m E K wt q).IsSymmetric := by
  -- Specialize the parameter and the weights from independent variables over `ℤ`.
  let f : MvPolynomial (Option (ι × ι)) ℤ →+* R :=
    (aeval (fun o ↦ o.elim q wt : Option (ι × ι) → R)).toRingHom
  have hX : (X none : MvPolynomial (Option (ι × ι)) ℤ) ≠ 1 := fun h ↦ by
    simpa using congrArg (eval (0 : Option (ι × ι) → ℤ)) h
  have h := (attackCharacteristic_isSymmetric_of_isDomain (m := m) hp hX
    (fun e ↦ X (some e)) K hE hK hdisj).map f
  rw [map_attackCharacteristic] at h
  have hq : f (X none) = q := by simp [f]
  have hwt : f ∘ (fun e ↦ X (some e)) = wt := by ext; simp [f]
  rwa [hq, hwt] at h

end Symmetry

/-! ### Fundamental expansion in a reading order -/

section Fundamental

variable {n : ℕ}

/-- Standardization preserves attack inversions if all attacks point forwards in the
reading order `ρ`. Here `ρ` sends reading positions to the original positions. -/
theorem attackInv_standardize_comp_symm {α : Type*} [LinearOrder α]
    (E : Finset (ι × ι)) (ρ : Fin n ≃ ι)
    (hE : ∀ e ∈ E, ρ.symm e.1 ≤ ρ.symm e.2) (w : ι → α) :
    attackInv E (Tuple.standardize (w ∘ ρ) ∘ ρ.symm) = attackInv E w := by
  classical
  simp only [attackInv_def]
  congr 1
  apply filter_congr
  intro e he
  exact Tuple.standardize_comp_lt_standardize_comp_iff_of_symm_le w ρ (hE e he)

/-- The fundamental expansion of an attack characteristic function with weighted corners.
The enumeration `ρ` sends reading positions to original positions; both attacks and corners
must point forwards in this order. No interval-closure or symmetry hypothesis is required. -/
theorem attackCharacteristic_eq_sum_fundamentalQuasisymmetric
    [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (E K : Finset (ι × ι)) (wt : ι × ι → R) (q : R) (ρ : Fin n ≃ ι)
    (hE : ∀ e ∈ E, ρ.symm e.1 ≤ ρ.symm e.2)
    (hK : ∀ e ∈ K, ρ.symm e.1 ≤ ρ.symm e.2) :
    attackCharacteristic m E K wt q = ∑ σ : Equiv.Perm (Fin n),
      C (q ^ attackInv E (σ ∘ ρ.symm) *
        ∏ c ∈ K with σ (ρ.symm c.1) ≤ σ (ρ.symm c.2), wt c) *
      fundamentalQuasisymmetric (Fin m) R
        (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  have hweight (w : ι → Fin m) :
      (∏ c ∈ K with Tuple.standardize (w ∘ ρ) (ρ.symm c.1) ≤
          Tuple.standardize (w ∘ ρ) (ρ.symm c.2), wt c) =
        ∏ c ∈ K with w c.1 ≤ w c.2, wt c := by
    apply prod_congr
    · apply filter_congr
      intro c hc
      exact Tuple.standardize_comp_le_standardize_comp_iff_of_symm_le (hK c hc)
    · intros; rfl
  rw [attackCharacteristic_def, ← sum_fiberwise univ (fun w : ι → Fin m =>
    Tuple.standardize (w ∘ ρ))]
  apply sum_congr rfl
  intro σ _
  calc
    _ = C (q ^ attackInv E (σ ∘ ρ.symm) *
          ∏ c ∈ K with σ (ρ.symm c.1) ≤ σ (ρ.symm c.2), wt c) *
        ∑ w : ι → Fin m with Tuple.standardize (w ∘ ρ) = σ, ∏ i, X (w i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [← (mem_filter_univ _).mp hw, attackInv_standardize_comp_symm E ρ hE, hweight]
    _ = _ := by
      congr 1
      rw [← sum_prod_X_filter_standardize_eq]
      have harrow (w : ι → Fin m) :
          Equiv.arrowCongr ρ.symm (Equiv.refl (Fin m)) w = w ∘ ρ := by
        ext i
        rw [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.id_comp]
      refine sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl (Fin m))) ?_ ?_
      · intro w
        rw [mem_filter_univ, mem_filter_univ, harrow]
      · intro w _
        rw [harrow]
        exact (Equiv.prod_comp ρ fun i => X (w i)).symm

end Fundamental

end

end TauCeti.MacdonaldParkingFunctions
