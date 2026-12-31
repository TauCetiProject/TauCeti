/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.CdIndex.AbIndex
public import TauCeti.Combinatorics.Enumerative.CdIndex.Substitution

/-!
# The expansion of cd-words into ab-words

Under the substitution `c = a + b`, `d = ab + ba` (`TauCeti.cdSubst`), a word `w` in `c` and `d` of
weight `n - 1`, where `c` has weight `1` and `d` has weight `2`, becomes a sum of words `u_S` in `a`
and `b`, for certain sets `S ⊆ {1, …, n - 1}`. Here `u_S = e₁ ⋯ e_{n-1}` has `e_i = b` for `i ∈ S`
and `e_i = a` otherwise (`TauCeti.abWord`). A letter `d` of `w` that takes the places `q` and
`q + 1` asks that exactly one of `q` and `q + 1` is in `S`, and a letter `c` asks nothing. So, with
`ω(S)` the set of all `q ∈ {1, …, n - 2}` such that exactly one of `q` and `q + 1` is in `S`, the
word `u_S` occurs in the expansion exactly when the first places of the letters `d` of `w` all lie
in `ω(S)`.

Hence, when `∑_S v(S) u_S` is a polynomial `Φ` in `c` and `d`, the number `v(S)` is the sum of the
coefficients in `Φ` of the words of weight `n - 1` whose letters `d` have their first places in
`ω(S)`. This applies to the flag h-vector of an Eulerian poset and to the numbers of permutations
with a given descent set.

## Main definitions

* `Nat.omegaSet n S`: the set `ω(S)` of the `q ∈ {1, …, n - 2}` such that exactly one of `q` and
  `q + 1` is in `S`.
* `List.dPositions w`: the first places of the letters `d` of a word `w` in `c` and `d`.

## Main results

* `Nat.omegaSet_eq_omegaSet_iff`: `ω(S) = ω(T)` exactly when `S` and `T` have the same or
  complementary elements in `{1, …, n - 1}`.
* `Nat.omegaSet_eq_Ioo_iff`: for `S ⊆ {1, …, n - 1}`, `ω(S) = {1, …, n - 2}` exactly when `S`
  consists of the odd or of the even elements of `{1, …, n - 1}`.
* `Nat.omegaSet_subset_omegaSet_filter_odd`: every `ω(S)` is contained in the set `ω` of the odd
  numbers in `{1, …, n - 1}`.
* `TauCeti.prod_map_add_mul_add_mul_eq_sum_abWord`, `TauCeti.cdSubst_prod_map_ι`: the expansion of
  a word in `c` and `d`, for elements `a` and `b` of any semiring and in the free algebra.
* `List.card_filter_dPositions_subset_omegaSet`: a word with `k` letters expands into `2 ^ k`
  words in `a` and `b`.
* `FreeAlgebra.basisFreeMonoid_repr_cdSubst_abWord`: the coefficients of the image of a
  polynomial in `c` and `d`.
* `TauCeti.apply_eq_sum_of_flagPolynomial_eq_cdSubst`: the formula for `v(S)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.3, p. 61: the set
  `ω(S)`, (1.65), and the proof of Proposition 1.6.4.
* `omegaSet` and `omegaSet_eq_Ioo_iff` follow `omega` in `EnumerativeCombinatorics/Definitions.lean`
  and `omega_eq_Icc_iff` in `EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean`, and the
  expansion follows `cdSubst_prod`, `card_cdSubstSupport` and
  `IsMinMaxPatterns.abWordOfSet_mem_cdSubstSupport_iff` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MEquivalence.lean`, of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant). `List.dPositions`
  and the formula for `v(S)` are the versions for words of `dPositions`, `mem_dPositions_iff`,
  `dPositions_subset_omega_iff` and `betaDes_eq_card_dPositions` in `BetaDescent.lean`. There the
  condition that the places of the letters `d` lie in `ω(S)` is stated only for the words that come
  from the min-max trees of permutations.
-/

public section

open Finset FreeAlgebra TauCeti
open TauCeti.GradedAlgebra (mem_wordSpan_ι_iff)

namespace Nat

variable {n q : ℕ} {S T : Finset ℕ}

/-- Stanley's set `ω(S)`: the `q ∈ {1, …, n - 2}` such that exactly one of `q` and `q + 1` is in
`S`. -/
def omegaSet (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  {q ∈ Ioo 0 (n - 1) | q ∈ S ↔ q + 1 ∉ S}

theorem omegaSet_def (n : ℕ) (S : Finset ℕ) :
    omegaSet n S = {q ∈ Ioo 0 (n - 1) | q ∈ S ↔ q + 1 ∉ S} := by
  rw [omegaSet]

@[simp, grind =]
theorem mem_omegaSet : q ∈ omegaSet n S ↔ (0 < q ∧ q < n - 1) ∧ (q ∈ S ↔ q + 1 ∉ S) := by
  simp [omegaSet]

theorem omegaSet_subset_Ioo (n : ℕ) (S : Finset ℕ) : omegaSet n S ⊆ Ioo 0 (n - 1) :=
  fun _ hq ↦ mem_Ioo.2 (mem_omegaSet.1 hq).1

@[simp]
theorem omegaSet_empty (n : ℕ) : omegaSet n ∅ = ∅ := by
  ext; simp

/-- The set `omegaSet n S` only depends on the elements of `S` in `(0, n)`. -/
theorem omegaSet_congr (h : ∀ i ∈ Ioo 0 n, i ∈ S ↔ i ∈ T) : omegaSet n S = omegaSet n T := by
  ext q
  rw [mem_omegaSet, mem_omegaSet]
  refine and_congr_right fun hq ↦ ?_
  rw [h q (by grind), h (q + 1) (by grind)]

/-- Restricting `S` to `(0, n)` does not change `ω(S)`. -/
@[simp]
theorem omegaSet_inter_Ioo (n : ℕ) (S : Finset ℕ) : omegaSet n (S ∩ Ioo 0 n) = omegaSet n S :=
  omegaSet_congr fun i hi ↦ by simp [mem_Ioo.1 hi]

/-- A set and its complement in `(0, n)` have the same `ω`. -/
@[simp]
theorem omegaSet_Ioo_sdiff (n : ℕ) (S : Finset ℕ) : omegaSet n (Ioo 0 n \ S) = omegaSet n S := by
  ext q
  grind

/-- The full set of places has empty `ω`, like the empty set. -/
@[simp]
theorem omegaSet_Ioo (n : ℕ) : omegaSet n (Ioo 0 n) = ∅ := by
  simpa using omegaSet_Ioo_sdiff n ∅

/-- For `m ≤ n`, the elements of `ω(S)` below `m - 1` are the same for `m` and for `n`. -/
theorem omegaSet_inter_Ioo_sub_one {m : ℕ} (hmn : m ≤ n) (S : Finset ℕ) :
    omegaSet n S ∩ Ioo 0 (m - 1) = omegaSet m S := by
  ext q
  grind

/-- **The set `ω(S)` determines `S` up to complement**: `ω(S) = ω(T)` exactly when `S` and `T` have
the same elements in `(0, n)`, or complementary ones. -/
theorem omegaSet_eq_omegaSet_iff :
    omegaSet n S = omegaSet n T ↔ S ∩ Ioo 0 n = T ∩ Ioo 0 n ∨ S ∩ Ioo 0 n = Ioo 0 n \ T := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key (i : ℕ) (hi : i + 1 < n) : (i + 1 ∈ S ↔ i + 1 ∈ T) ↔ (1 ∈ S ↔ 1 ∈ T) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := Finset.ext_iff.1 h (i + 1)
        grind
    by_cases h1 : 1 ∈ S ↔ 1 ∈ T
    · exact .inl <| by ext (_ | i) <;> grind
    · exact .inr <| by ext (_ | i) <;> grind
  · rintro (h | h)
    · rw [← omegaSet_inter_Ioo, h, omegaSet_inter_Ioo]
    · rw [← omegaSet_inter_Ioo, h, omegaSet_Ioo_sdiff]

/-- **The sets with largest `ω`**: for `S ⊆ (0, n)`, the set `ω(S)` is all of `{1, …, n - 2}`
exactly when `S` consists of the odd or of the even elements of `(0, n)`. -/
theorem omegaSet_eq_Ioo_iff (hS : S ⊆ Ioo 0 n) :
    omegaSet n S = Ioo 0 (n - 1) ↔ S = {i ∈ Ioo 0 n | Odd i} ∨ S = {i ∈ Ioo 0 n | Even i} := by
  have hodd : omegaSet n {i ∈ Ioo 0 n | Odd i} = Ioo 0 (n - 1) := by
    ext q
    grind
  rw [← hodd, omegaSet_eq_omegaSet_iff, inter_eq_left.2 hS, inter_eq_left.2 (filter_subset _ _),
    ← filter_not]
  simp

/-- For every `S`, the set `ω(S)` is contained in the set `ω` of the odd numbers in
`{1, …, n - 1}`. -/
theorem omegaSet_subset_omegaSet_filter_odd (n : ℕ) (S : Finset ℕ) :
    n.omegaSet S ⊆ n.omegaSet {s ∈ Icc 1 (n - 1) | Odd s} := by
  have hIcc : Icc 1 (n - 1) = Ioo 0 n := Icc_add_one_sub_one_eq_Ioo 0 n
  rw [hIcc, (omegaSet_eq_Ioo_iff (filter_subset _ _)).2 (.inl rfl)]
  exact n.omegaSet_subset_Ioo S

end Nat

namespace List

/-- The first places of the letters `d` in a word in the letters `c = 0` and `d = 1`, when `c` takes
one place, `d` takes two, and the places are counted from `1`. -/
def dPositions : List (Fin 2) → Finset ℕ
  | [] => ∅
  | x :: w => (if x = 1 then {1} else ∅) ∪ w.dPositions.image (· + ![1, 2] x)

@[simp]
theorem dPositions_nil : dPositions [] = ∅ := by
  rw [dPositions]

/-- The places of the letters `d` in a word with first letter `x`. -/
theorem dPositions_cons (x : Fin 2) (w : List (Fin 2)) :
    dPositions (x :: w) = (if x = 1 then {1} else ∅) ∪ w.dPositions.image (· + ![1, 2] x) := by
  rw [dPositions]

@[simp]
theorem dPositions_zero_cons (w : List (Fin 2)) :
    dPositions (0 :: w) = w.dPositions.image (· + 1) := by
  simp [dPositions_cons]

@[simp]
theorem dPositions_one_cons (w : List (Fin 2)) :
    dPositions (1 :: w) = insert 1 (w.dPositions.image (· + 2)) := by
  simp [dPositions_cons]

/-- The places of the letters `d` in a concatenation. -/
@[simp]
theorem dPositions_append (v w : List (Fin 2)) :
    (v ++ w).dPositions = v.dPositions ∪ w.dPositions.image (· + (v.map ![1, 2]).sum) := by
  induction v with
  | nil => simp
  | cons x v ih =>
    simp [dPositions_cons, ih, image_union, image_image, Function.comp_def, add_assoc, add_comm]

/-- A number is the first place of a letter `d` exactly when it is one more than the weight of the
part of the word before some letter `d`. -/
theorem mem_dPositions_iff {w : List (Fin 2)} {q : ℕ} :
    q ∈ w.dPositions ↔ ∃ u v, w = u ++ 1 :: v ∧ q = (u.map ![1, 2]).sum + 1 := by
  constructor
  · intro hq
    induction w generalizing q with
    | nil => simp at hq
    | cons x w ih =>
      rw [dPositions_cons, mem_union, mem_image] at hq
      rcases hq with hq | ⟨q, hq, rfl⟩
      · obtain ⟨rfl, rfl⟩ : x = 1 ∧ q = 1 := by grind
        exact ⟨[], w, by simp⟩
      · obtain ⟨u, v, rfl, rfl⟩ := ih hq
        exact ⟨x :: u, v, rfl, by simp [add_comm, add_assoc]⟩
  · rintro ⟨u, v, rfl, rfl⟩
    simp [add_comm]

/-- The letters `d` of a word of weight `m` have their first places in `{1, …, m - 1}`. -/
theorem dPositions_subset_Ioo (w : List (Fin 2)) : w.dPositions ⊆ Ioo 0 (w.map ![1, 2]).sum := by
  intro q hq
  obtain ⟨u, v, rfl, rfl⟩ := mem_dPositions_iff.1 hq
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, mem_Ioo,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  omega

end List

namespace TauCeti

section Expansion

/-- For `D ⊆ (0, m - 1)`, whether `D ⊆ ω(S)` only depends on the elements of `S` in `(0, m)`. -/
private theorem subset_omegaSet_congr {m n : ℕ} (hmn : m ≤ n) {D S T : Finset ℕ}
    (hD : D ⊆ Ioo 0 (m - 1)) (h : ∀ i ∈ Ioo 0 m, i ∈ S ↔ i ∈ T) :
    D ⊆ n.omegaSet S ↔ D ⊆ m.omegaSet T := by
  rw [← Nat.omegaSet_congr h, ← Nat.omegaSet_inter_Ioo_sub_one hmn, subset_inter_iff,
    and_iff_left hD]

variable {A : Type*} [Semiring A]

/-- Multiplying a sum of words `u_S` by `a + b` lengthens the words by one letter, which is free. -/
private theorem sum_abWord_mul_add (a b : A) {n : ℕ} (hn : 0 < n) {D : Finset ℕ}
    (hD : D ⊆ Ioo 0 (n - 1)) :
    (∑ S ∈ (Ioo 0 n).powerset with D ⊆ n.omegaSet S, abWord a b n S) * (a + b) =
      ∑ S ∈ (Ioo 0 (n + 1)).powerset with D ⊆ (n + 1).omegaSet S, abWord a b (n + 1) S := by
  have h₀ (S : Finset ℕ) : D ⊆ (n + 1).omegaSet S ↔ D ⊆ n.omegaSet S :=
    subset_omegaSet_congr n.le_succ hD fun _ _ ↦ .rfl
  have h₁ (S : Finset ℕ) : D ⊆ n.omegaSet (insert n S) ↔ D ⊆ n.omegaSet S :=
    subset_omegaSet_congr le_rfl hD (by grind)
  simp only [sum_abWord_succ a b hn, h₀, h₁, mul_add]

/-- Multiplying a sum of words `u_S` by `ab + ba` lengthens the words by two letters, exactly one
of which is `b`. -/
private theorem sum_abWord_mul_add_mul (a b : A) {n : ℕ} (hn : 0 < n) {D : Finset ℕ}
    (hD : D ⊆ Ioo 0 (n - 1)) :
    (∑ S ∈ (Ioo 0 n).powerset with D ⊆ n.omegaSet S, abWord a b n S) * (a * b + b * a) =
      ∑ S ∈ (Ioo 0 (n + 2)).powerset with insert n D ⊆ (n + 2).omegaSet S,
        abWord a b (n + 2) S := by
  -- For `S ⊆ (0, n)`, the place `n` is in `ω` exactly when one of `n` and `n + 1` is added to `S`.
  have h₀ : ∀ S ∈ (Ioo 0 n).powerset, ¬ insert n D ⊆ (n + 2).omegaSet S := fun S hS h ↦ by
    have := h (mem_insert_self n D)
    grind
  have h₁ (i : ℕ) (hi : i = n ∨ i = n + 1) : ∀ S ∈ (Ioo 0 n).powerset,
      insert n D ⊆ (n + 2).omegaSet (insert i S) ↔ D ⊆ n.omegaSet S := fun S hS ↦ by
    rw [insert_subset_iff, subset_omegaSet_congr (by omega) hD (T := S) (by grind)]
    grind
  have h₂ : ∀ S ∈ (Ioo 0 n).powerset,
      ¬ insert n D ⊆ (n + 2).omegaSet (insert (n + 1) (insert n S)) := by
    grind
  rw [sum_abWord_succ a b n.succ_pos, sum_abWord_succ a b hn, sum_abWord_succ a b hn]
  rw [filter_false_of_mem h₀, filter_congr (h₁ n (.inl rfl)),
    filter_congr (h₁ (n + 1) (.inr rfl)), filter_false_of_mem h₂]
  simp [mul_add, mul_assoc, add_comm]

/-- In a semiring, a word `w` of weight `n - 1` in `c = a + b` and `d = ab + ba` is the sum of the
words `u_S` in `a` and `b` over the sets `S ⊆ {1, …, n - 1}` such that the letters `d` of `w` have
their first places in `ω(S)`. -/
theorem prod_map_add_mul_add_mul_eq_sum_abWord (a b : A) (w : List (Fin 2)) {n : ℕ}
    (hn : (w.map ![1, 2]).sum = n - 1) :
    (w.map ![a + b, a * b + b * a]).prod =
      ∑ S ∈ (Ioo 0 n).powerset with w.dPositions ⊆ n.omegaSet S, abWord a b n S := by
  induction w using List.reverseRecOn generalizing n with
  | nil =>
    have h₀ : n - 1 = 0 := by simpa [eq_comm] using hn
    have h : Ioo 0 n = ∅ := by grind
    simp [h, h₀]
  | append_singleton w x ih =>
    have hD := w.dPositions_subset_Ioo
    rw [List.map_append, List.prod_append, ih (Nat.add_sub_cancel _ 1).symm]
    rw [List.map_append, List.sum_append] at hn
    fin_cases x
    · obtain rfl : n = (w.map ![1, 2]).sum + 1 + 1 := by
        simp at hn
        omega
      simpa using sum_abWord_mul_add a b (n := (w.map ![1, 2]).sum + 1) (by omega) hD
    · obtain rfl : n = (w.map ![1, 2]).sum + 1 + 2 := by
        simp at hn
        omega
      simpa [add_comm 1] using
        sum_abWord_mul_add_mul a b (n := (w.map ![1, 2]).sum + 1) (by omega) hD

variable (R : Type*) [CommSemiring R]

/-- **The expansion of a word in `c` and `d`**: if `w` has weight `n - 1`, the substitution
`c ↦ a + b`, `d ↦ ab + ba` sends it to the sum of the words `u_S` in `a` and `b` over the sets
`S ⊆ {1, …, n - 1}` such that the letters `d` of `w` have their first places in `ω(S)`. -/
theorem cdSubst_prod_map_ι (w : List (Fin 2)) {n : ℕ} (hn : (w.map ![1, 2]).sum = n - 1) :
    cdSubst R (w.map (ι R)).prod =
      ∑ S ∈ (Ioo 0 n).powerset with w.dPositions ⊆ n.omegaSet S, abWord (ι R 0) (ι R 1) n S := by
  rw [← prod_map_add_mul_add_mul_eq_sum_abWord _ _ w hn, map_list_prod, List.map_map,
    cdSubst_def, ι_comp_lift]

end Expansion

end TauCeti

namespace List

/-- A word of weight `n - 1` with `k` letters `c` and `d` expands into `2 ^ k` words in `a` and `b`:
there are `2 ^ k` sets `S ⊆ {1, …, n - 1}` such that the letters `d` have their first places in
`ω(S)`. -/
theorem card_filter_dPositions_subset_omegaSet (w : List (Fin 2)) {n : ℕ}
    (hn : (w.map ![1, 2]).sum = n - 1) :
    #{S ∈ (Ioo 0 n).powerset | w.dPositions ⊆ n.omegaSet S} = 2 ^ w.length := by
  have h := prod_map_add_mul_add_mul_eq_sum_abWord 1 1 w hn
  have h2 : ![1 + 1, 1 * 1 + 1 * 1] = Function.const (Fin 2) 2 := by
    ext i
    fin_cases i <;> rfl
  simpa [abWord_def, h2] using h.symm

end List

namespace FreeAlgebra

variable {R : Type*} [CommSemiring R]

/-- **The coefficients of a polynomial in `c = a + b` and `d = ab + ba`**: the coefficient of the
word `u_S` in `a` and `b` is the sum of the coefficients of the words `w` in `c` and `d` of weight
`n - 1` whose letters `d` have their first places in `ω(S)`. -/
theorem basisFreeMonoid_repr_cdSubst_abWord (f : FreeAlgebra R (Fin 2)) (n : ℕ) (S : Finset ℕ) :
    (basisFreeMonoid R (Fin 2)).repr (cdSubst R f)
        (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) =
      ((basisFreeMonoid R (Fin 2)).repr f).sum fun w r ↦
        if (w.toList.map ![1, 2]).sum = n - 1 ∧ w.toList.dPositions ⊆ n.omegaSet S
        then r else 0 := by
  have key (w : FreeMonoid (Fin 2)) :
      (basisFreeMonoid R (Fin 2)).repr (cdSubst R (basisFreeMonoid R (Fin 2) w))
          (abWord (FreeMonoid.of 0) (FreeMonoid.of 1) n S) =
        if (w.toList.map ![1, 2]).sum = n - 1 ∧ w.toList.dPositions ⊆ n.omegaSet S
        then 1 else 0 := by
    rw [basisFreeMonoid_apply]
    by_cases hw : (w.toList.map ![1, 2]).sum = n - 1
    · have hf : ∑ T ∈ (Ioo 0 n).powerset with w.toList.dPositions ⊆ n.omegaSet T,
          abWord (ι R 0) (ι R 1) n T =
            flagPolynomial R n fun T ↦ if w.toList.dPositions ⊆ n.omegaSet T then 1 else 0 := by
        simp [flagPolynomial_apply, sum_filter]
      -- The coefficients of `flagPolynomial` are known at subsets of `(0, n)`. Replacing `S` by
      -- `S ∩ (0, n)` changes neither its word nor `ω(S)`.
      rw [cdSubst_prod_map_ι R _ hw, hf, ← abWord_inter_Ioo _ _ n S,
        basisFreeMonoid_repr_flagPolynomial R n _ inter_subset_right, Nat.omegaSet_inter_Ioo]
      simp [hw]
    · rw [ite_eq_right fun h ↦ hw h.1]
      refine (mem_wordSpan_ι_iff (deg := fun _ ↦ 1) (n := (w.toList.map ![1, 2]).sum)).1 ?_ _ ?_
      · rw [cdSubst_prod_map_ι R _ (Nat.add_sub_cancel _ 1).symm]
        exact sum_mem fun S _ ↦ abWord_mem_wordSpan R (_ + 1) S
      · simpa [toList_abWord, Function.comp_def] using Ne.symm hw
  conv_lhs => rw [← (basisFreeMonoid R (Fin 2)).linearCombination_repr f]
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, Finsupp.sum_apply,
    smul_apply, key]
  simp

end FreeAlgebra

namespace TauCeti

/-- If `∑_S v(S) u_S`, over the sets `S ⊆ {1, …, n - 1}`, is a polynomial `f` in `c = a + b` and
`d = ab + ba`, then `v(S)` is the sum of the coefficients in `f` of the words of weight `n - 1`
whose letters `d` have their first places in `ω(S)`. -/
theorem apply_eq_sum_of_flagPolynomial_eq_cdSubst {R : Type*} [CommSemiring R]
    {f : FreeAlgebra R (Fin 2)} {n : ℕ} {v : Finset ℕ → R}
    (h : flagPolynomial R n v = cdSubst R f) {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    v S = ((basisFreeMonoid R (Fin 2)).repr f).sum fun w r ↦
      if (w.toList.map ![1, 2]).sum = n - 1 ∧ w.toList.dPositions ⊆ n.omegaSet S
      then r else 0 := by
  rw [← f.basisFreeMonoid_repr_cdSubst_abWord, ← h, basisFreeMonoid_repr_flagPolynomial R n v hS]

end TauCeti
