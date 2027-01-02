/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringDegree
import Mathlib.Algebra.GroupWithZero.Indicator
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.RecursiveIn

/-!
# The parity join of sets

The join of two sets of naturals is `A ⊕ B = {2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`: the even numbers
carry `A` and the odd numbers carry `B`. Its degree is the least upper bound of the degrees of `A`
and `B`: each of `A` and `B` reduces to `A ⊕ B`, by a computable injective change of input, and
an oracle computing both `A` and `B` computes `A ⊕ B`, by consulting `A` or `B` at `n / 2`
according to the parity of `n`.

The join is the standard way to combine two sets into one oracle. For instance, the two halves
of a disjoint c.e. splitting of `B` have join of the same degree as `B`.

## Main definitions

* `Set.join`: the parity join `A ⊕ B` of two sets of naturals.
* `List.joinLeftPrefix`: extracts the length-`k` left (even-index) prefix from a finite prefix
  of a parity join.

## Main results

* `Computable.oneOneReducible_image`: a set one-one reduces to its image under a computable
  injection.
* `Set.mem_join`: membership in the join, read off from the parity and the half of a number.
* `Set.mem_join_iff_of_lt`: agreement of two joins below `2 * min N K` from agreement of their
  components below `N` and `K`.
* `Set.getD_map_range_indicator_join_two_mul_add_one_eq_one_iff`: odd coordinates of a prefix of
  the indicator of `A.join B` decide membership in `B`.
* `Set.oneOneReducible_join_left`, `Set.oneOneReducible_join_right`: each set one-one reduces to
  the join.
* `Set.join_turingReducible_iff`: the join reduces to an oracle exactly when both sets do.
* `Set.isLUB_degree_join`: in Mathlib's quotient of partial functions, the degree of the join is
  the least upper bound of the degrees of the two sets.
* `List.joinLeftPrefix_def`, `List.length_joinLeftPrefix`, `List.getElem_joinLeftPrefix`,
  `List.primrec₂_joinLeftPrefix`, `List.joinLeftPrefix_map_range_indicator`: characterization,
  primitive recursiveness, and correctness of `List.joinLeftPrefix`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter III.2.
* T. Duve, [Mathlib PR #37062](https://github.com/leanprover-community/mathlib4/pull/37062),
  *feat(Computability): Turing join and semilattice structure on Turing degrees*. The shape of
  this API (left and right reductions to the join, and its least upper bound property) follows
  the join of partial functions proposed there; here everything is stated for set oracles.
-/

public section

namespace Computable

/-- A set one-one reduces to its image under a computable injection. -/
theorem oneOneReducible_image {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    {A : Set α} (hf : Computable f) (hi : Function.Injective f) :
    OneOneReducible (· ∈ A) (· ∈ f '' A) :=
  ⟨f, hf, hi, fun _ => hi.mem_set_image.symm⟩

end Computable

namespace Set

/-- The **parity join** `A ⊕ B = {2x : x ∈ A} ∪ {2x + 1 : x ∈ B}` of two sets of naturals. -/
def join (A B : Set ℕ) : Set ℕ :=
  (fun x => 2 * x) '' A ∪ (fun x => 2 * x + 1) '' B

variable {A B : Set ℕ}

/-- An even number `n` is in `A ⊕ B` when `n / 2 ∈ A`, and an odd number when `n / 2 ∈ B`. -/
theorem mem_join {n : ℕ} : n ∈ A.join B ↔ n % 2 = 0 ∧ n / 2 ∈ A ∨ n % 2 = 1 ∧ n / 2 ∈ B := by
  simp only [join, mem_union, mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨by omega, by simpa using hx⟩
    · exact Or.inr ⟨by omega, by simpa [Nat.mul_add_div] using hx⟩
  · rintro (⟨hn, h⟩ | ⟨hn, h⟩)
    · exact Or.inl ⟨n / 2, h, by omega⟩
    · exact Or.inr ⟨n / 2, h, by omega⟩

/-- `2x ∈ A ⊕ B` exactly when `x ∈ A`. -/
@[simp]
theorem two_mul_mem_join {x : ℕ} : 2 * x ∈ A.join B ↔ x ∈ A := by
  simp [mem_join]

/-- `2x + 1 ∈ A ⊕ B` exactly when `x ∈ B`. -/
@[simp]
theorem two_mul_add_one_mem_join {x : ℕ} : 2 * x + 1 ∈ A.join B ↔ x ∈ B := by
  simp [mem_join, Nat.mul_add_div]

/-- If `A` agrees with `A'` below `N` and `B` agrees with `B'` below `K`, then their parity
joins `A ⊕ B` and `A' ⊕ B'` agree below `2 * min N K`. -/
theorem mem_join_iff_of_lt {A A' B B' : Set ℕ} {N K : ℕ}
    (hA : ∀ x < N, x ∈ A ↔ x ∈ A') (hB : ∀ y < K, y ∈ B ↔ y ∈ B')
    {p : ℕ} (hp : p < 2 * min N K) :
    p ∈ A.join B ↔ p ∈ A'.join B' := by
  simp only [mem_join, hA (p / 2) (by omega), hB (p / 2) (by omega)]

/-- The odd coordinate `2 * q + 1` of a length-`L` prefix of `(A.join B).indicator 1` equals `1`
iff `q ∈ B`, whenever `2 * q + 1 < L`. -/
theorem getD_map_range_indicator_join_two_mul_add_one_eq_one_iff {q L : ℕ}
    (hL : 2 * q + 1 < L) :
    ((List.range L).map ((A.join B).indicator (1 : ℕ → ℕ))).getD (2 * q + 1) 0 = 1 ↔
      q ∈ B := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hL,
    Option.map_some, Option.getD_some, Set.indicator_eq_one_iff_mem ℕ,
    two_mul_add_one_mem_join]

/-- `A` one-one reduces to `A ⊕ B`, by `x ↦ 2x`. -/
theorem oneOneReducible_join_left : OneOneReducible (· ∈ A) (· ∈ A.join B) :=
  ⟨fun x => 2 * x, (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp,
    fun x y (h : 2 * x = 2 * y) => by omega, fun _ => two_mul_mem_join.symm⟩

/-- `B` one-one reduces to `A ⊕ B`, by `x ↦ 2x + 1`. -/
theorem oneOneReducible_join_right : OneOneReducible (· ∈ B) (· ∈ A.join B) :=
  ⟨fun x => 2 * x + 1,
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp,
    fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega, fun _ => two_mul_add_one_mem_join.symm⟩

/-- `A` is Turing reducible to `A ⊕ B`. -/
theorem turingReducible_join_left : TuringReducible A.oracle (A.join B).oracle :=
  oneOneReducible_join_left.to_many_one.turingReducible_oracle

/-- `B` is Turing reducible to `A ⊕ B`. -/
theorem turingReducible_join_right : TuringReducible B.oracle (A.join B).oracle :=
  oneOneReducible_join_right.to_many_one.turingReducible_oracle

/-- If `A` and `B` are Turing reducible to an oracle `g`, so is `A ⊕ B`: consult `A` or `B` at
`n / 2` according to the parity of `n`. -/
theorem join_turingReducible {g : ℕ →. ℕ} (hA : TuringReducible A.oracle g)
    (hB : TuringReducible B.oracle g) : TuringReducible (A.join B).oracle g := by
  classical
  have hhalf : Nat.Primrec fun n => n / 2 :=
    Primrec.nat_iff.1 (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
  -- on `Nat.pair n (Nat.pair a b)`, return `a` for even `n` and `b` for odd `n`
  have hsel := Primrec.nat_iff.1 Primrec.unpair_parity_select
  have h := (Nat.Primrec.id.recursiveIn.pair (((RecursiveIn.iff_nat.1 hA).comp_primrec hhalf).pair
    ((RecursiveIn.iff_nat.1 hB).comp_primrec hhalf))).map_primrec hsel
  refine RecursiveIn.iff_nat.2 (h.of_eq fun n => ?_)
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [Seq.seq, indicator_apply, mem_join, hn]

/-- `A ⊕ B` is Turing reducible to an oracle `g` exactly when both `A` and `B` are. -/
theorem join_turingReducible_iff {g : ℕ →. ℕ} :
    TuringReducible (A.join B).oracle g ↔
      TuringReducible A.oracle g ∧ TuringReducible B.oracle g :=
  ⟨fun h => ⟨turingReducible_join_left.trans h, turingReducible_join_right.trans h⟩,
    fun h => join_turingReducible h.1 h.2⟩

/-- `A ∪ B` is Turing reducible to `A ⊕ B`. -/
theorem union_turingReducible_join : TuringReducible (A ∪ B).oracle (A.join B).oracle :=
  union_turingReducible turingReducible_join_left turingReducible_join_right

/-- In Mathlib's quotient of partial functions, the degree represented by `A ⊕ B` is the least
upper bound of the degrees represented by `A` and `B`, among all degrees. -/
theorem isLUB_degree_join (A B : Set ℕ) :
    IsLUB {toAntisymmetrization TuringReducible A.oracle,
        toAntisymmetrization TuringReducible B.oracle}
      (toAntisymmetrization TuringReducible (A.join B).oracle) := by
  refine ⟨?_, fun d hd => ?_⟩
  · rintro _ (rfl | rfl)
    · exact TauCeti.turingDegree_le_iff.2 turingReducible_join_left
    · exact TauCeti.turingDegree_le_iff.2 turingReducible_join_right
  · induction d using Antisymmetrization.induction_on with | h g => ?_
    simp only [upperBounds_insert, upperBounds_singleton, mem_inter_iff, mem_Ici,
      TauCeti.turingDegree_le_iff] at hd
    exact TauCeti.turingDegree_le_iff.2 (join_turingReducible hd.1 hd.2)

end Set

namespace List

/-- Extract the length-`k` left (even-index) prefix from a finite prefix `l` of a parity join,
defaulting out-of-range entries to `0`. -/
def joinLeftPrefix (l : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun x => l.getD (2 * x) 0

/-- Definitional unfolding of `List.joinLeftPrefix`. -/
theorem joinLeftPrefix_def (l : List ℕ) (k : ℕ) :
    l.joinLeftPrefix k = (List.range k).map fun x => l.getD (2 * x) 0 := by
  rw [joinLeftPrefix]

/-- `l.joinLeftPrefix k` has length `k`. -/
@[simp]
theorem length_joinLeftPrefix (l : List ℕ) (k : ℕ) : (l.joinLeftPrefix k).length = k := by
  simp [joinLeftPrefix]

/-- Entry `i` of `l.joinLeftPrefix k` is `l.getD (2 * i) 0`. -/
@[simp]
theorem getElem_joinLeftPrefix {l : List ℕ} {k i : ℕ} (hi : i < (l.joinLeftPrefix k).length) :
    (l.joinLeftPrefix k)[i] = l.getD (2 * i) 0 := by
  simp [joinLeftPrefix]

/-- Extracting the left (even-index) prefix of a parity join is primitive recursive. -/
theorem primrec₂_joinLeftPrefix : Primrec₂ joinLeftPrefix :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_double.comp Primrec.snd)).to₂).to₂

/-- On a prefix of `(A.join B).indicator 1` of length `L` with `2 * k ≤ L + 1`, `joinLeftPrefix`
recovers the length-`k` prefix of `A.indicator 1`. -/
theorem joinLeftPrefix_map_range_indicator {A B : Set ℕ} {k L : ℕ} (hL : 2 * k ≤ L + 1) :
    ((List.range L).map ((A.join B).indicator (1 : ℕ → ℕ))).joinLeftPrefix k =
      (List.range k).map (A.indicator (1 : ℕ → ℕ)) := by
  refine List.ext_getElem (by simp) fun x h1 h2 => ?_
  have hx : x < k := by simpa only [List.length_map, List.length_range] using h2
  have hxL : 2 * x < L := by omega
  classical
  simp only [getElem_joinLeftPrefix, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hxL,
    Option.map_some, Option.getD_some, Set.indicator_apply, Set.two_mul_mem_join, Pi.one_apply]

end List
