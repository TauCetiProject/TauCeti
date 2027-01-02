/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.List.DropRight
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Chains on words and van der Kallen's gluing lemma

A set `F` of words in an alphabet `V` which is closed under deleting letters is a semi-simplicial
set, whose `(p - 1)`-simplices are its words of length `p` and whose `i`-th face deletes the `i`-th
letter. Its augmented chain complex is the subcomplex, spanned by `F`, of the free module on all
words `List V` with the boundary `[x₁, …, x_p] ↦ ∑ᵢ (-1)ⁱ [x₁, …, x̂ᵢ₊₁, …, x_p]`
(`TauCeti.wordBoundary`). Working with all words at once, instead of one module for each length,
makes concatenation of words an operation on chains, for which the boundary is a graded derivation:
`∂(x w) = (∂x) w + (-1)^|x| x (∂w)` (`TauCeti.wordBoundary_mapDomain_append` for a word `w` and
`TauCeti.wordBoundary_wordConcat` for a chain `w`).

`TauCeti.IsWordExactAt k F p` says that the cycles on the words of `F` of length `p` are boundaries
of chains on the words of `F` of length `p + 1`. This is the vanishing of the reduced homology of
the semi-simplicial set in degree `p - 1`.

The main results are the two halves of van der Kallen's gluing lemma, which deduces the acyclicity
of `F` from that of its words in a smaller alphabet `X`. A word `u` of `F` which starts with a
letter outside `X` has a *link* in `X`, the set of words `x` in `X` for which `x u` is in `F`. Every
word is uniquely of the form `x u`, with `x` a word in `X` and `u` empty or starting outside `X`,
and filtering chains by the length of `u` reduces a cycle on `F` to one on the words in `X`, when
the links are acyclic in a suitable range. The same filtration, applied to a chain whose boundary
only involves letters of `X`, compares `F` with its words in `X` in the other direction
(`TauCeti.exists_mem_supported_wordBoundary_eq`). Van der Kallen states the lemma for the
connectivity of the geometric realisations of posets of sequences; this is its homological form.

## Main definitions

* `TauCeti.wordBoundary k V`: the alternating sum of the deletions of one letter.
* `TauCeti.wordConcat k V`: the concatenation of words, extended bilinearly to chains.
* `TauCeti.IsWordExactAt k F p`: the augmented chain complex of `F` is exact in degree `p`.

## Main results

* `TauCeti.wordBoundary_wordBoundary`: `∂ ∘ ∂ = 0`.
* `TauCeti.wordBoundary_wordConcat`: the Leibniz rule for the concatenation of chains.
* `TauCeti.IsWordExactAt.of_exists_cons_mem`: exactness when finitely many words always have a
  common letter which can be prepended to them.
* `TauCeti.exists_wordBoundary_eq_of_append_singleton_mem`: a cycle is a boundary when a letter can
  be appended to all its words.
* `TauCeti.IsWordExactAt.of_map`: exactness passes to a retract, for maps given letter by letter.
* `TauCeti.IsWordExactAt.of_link`: if the words of `F` in the alphabet `X` are exact in degree `p`,
  and the links in `X` of the words `u` of `F` starting outside `X` are exact in degree `p - |u|`,
  then `F` is exact in degree `p`.
* `TauCeti.IsWordExactAt.of_link_of_append_singleton_mem`: the same conclusion when, instead of the
  first hypothesis, some letter can be appended to every word of `F` in `X`.
* `TauCeti.exists_mem_supported_wordBoundary_eq`: a cycle on the words in `X` which bounds in `F`
  bounds in the words in `X`, when the links in `X` of the longer words starting outside `X` are
  exact and the cycles on the links of letters bound.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Lemma 2.13.
-/

public section

noncomputable section

open Finsupp

namespace TauCeti

variable (k : Type*) [Ring k] {V W : Type*}

variable (V) in
/-- The boundary on the free module on all words in the alphabet `V`: the alternating sum
`∑ᵢ (-1)ⁱ [x₀, …, x̂ᵢ, …]` of the words obtained by deleting one letter. -/
def wordBoundary : (List V →₀ k) →ₗ[k] (List V →₀ k) :=
  linearCombination k fun l ↦ ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • single (l.eraseIdx i) 1

theorem wordBoundary_single (l : List V) (r : k) :
    wordBoundary k V (single l r) =
      ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • single (l.eraseIdx i) r := by
  simp only [wordBoundary, linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm r, smul_single, smul_eq_mul, mul_one]

/-- The empty word has no faces. -/
@[simp]
theorem wordBoundary_single_nil (r : k) : wordBoundary k V (single [] r) = 0 := by
  simp [wordBoundary_single]

/-- The boundary of a word with first letter `v`: `∂(v l) = l - v ∂l`. -/
theorem wordBoundary_single_cons (v : V) (l : List V) (r : k) :
    wordBoundary k V (single (v :: l) r) =
      single l r - mapDomain (v :: ·) (wordBoundary k V (single l r)) := by
  rw [wordBoundary_single, wordBoundary_single, List.length_cons, Finset.sum_range_succ',
    ← lmapDomain_apply k k, map_sum]
  simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, pow_zero, one_smul,
    List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, map_zsmul, lmapDomain_apply, mapDomain_single]
  abel

/-- The boundary of the chain obtained by prepending a letter `v`: `∂(v z) = z - v ∂z`. -/
theorem wordBoundary_mapDomain_cons (v : V) (z : List V →₀ k) :
    wordBoundary k V (mapDomain (v :: ·) z) = z - mapDomain (v :: ·) (wordBoundary k V z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, hx, hy, map_add, mapDomain_add]; abel
  | single l r => rw [mapDomain_single, wordBoundary_single_cons]

/-- The boundary squares to zero. -/
@[simp]
theorem wordBoundary_wordBoundary (z : List V →₀ k) :
    wordBoundary k V (wordBoundary k V z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single l r =>
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [wordBoundary_single_cons, map_sub, wordBoundary_mapDomain_cons, ih, mapDomain_zero,
        sub_zero, sub_self]

/-- Changing the letters of words by a map which fixes every letter does not change a chain. -/
theorem mapDomain_map_eq_self {M : Type*} [AddCommMonoid M] {φ : V → V} (hφ : ∀ v, φ v = v)
    (z : List V →₀ M) : mapDomain (List.map φ) z = z :=
  (mapDomain_congr rfl fun l _ ↦ List.map_id'' hφ l).trans mapDomain_id

/-- The boundary commutes with changing the letters of words. -/
theorem wordBoundary_mapDomain_map (φ : V → W) (z : List V →₀ k) :
    wordBoundary k W (mapDomain (List.map φ) z) =
      mapDomain (List.map φ) (wordBoundary k V z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, hx, hy, map_add, mapDomain_add]
  | single l r =>
    rw [mapDomain_single, wordBoundary_single, wordBoundary_single, ← lmapDomain_apply k k, map_sum]
    simp [mapDomain_single, List.eraseIdx_map]

/-- **The boundary is a graded derivation for concatenation.** For a chain `z` on words of length
`p` and a word `w`, `∂(z w) = (∂z) w + (-1)^p z (∂w)`. -/
theorem wordBoundary_mapDomain_append {p : ℕ} {z : List V →₀ k}
    (hz : z ∈ supported k k {l : List V | l.length = p}) (w : List V) :
    wordBoundary k V (mapDomain (· ++ w) z) = mapDomain (· ++ w) (wordBoundary k V z) +
      (-1 : ℤ) ^ p • ∑ i ∈ Finset.range w.length,
        (-1 : ℤ) ^ i • mapDomain (· ++ w.eraseIdx i) z := by
  simp only [← lmapDomain_apply k k]
  rw [supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, rfl, rfl⟩ := hz
    simp only [lmapDomain_apply, mapDomain_single, wordBoundary_single, List.length_append]
    rw [Finset.sum_range_add, ← lmapDomain_apply k k, map_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
    · rw [List.eraseIdx_append_of_lt_length (Finset.mem_range.1 hi), map_zsmul, lmapDomain_apply,
        mapDomain_single]
    · rw [List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        pow_add, mul_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    abel
  | smul r x _ hx =>
    simp only [map_smul, hx, smul_add, Finset.smul_sum, smul_comm r]

/-- If deleting any letter from a word of `S` gives a word of `T`, then the boundary of a chain on
`S` is a chain on `T`. -/
theorem wordBoundary_mem_supported {S T : Set (List V)}
    {z : List V →₀ k} (hz : z ∈ supported k k S)
    (hST : ∀ l ∈ S, ∀ i < l.length, l.eraseIdx i ∈ T) : wordBoundary k V z ∈ supported k k T := by
  refine map_mem_supported_of_forall_single_mem k (wordBoundary k V) (fun l hl r ↦ ?_) hz
  rw [wordBoundary_single]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_of_tower_mem _ _
    (single_mem_supported k _ (hST l hl i (Finset.mem_range.1 hi)))

/-! ### Concatenation of chains -/

section Concat

variable (K : Type*) [CommSemiring K] {V W : Type*}

variable (V) in
/-- The concatenation of words, extended bilinearly to chains: the product `z w` of two chains on
the words in the alphabet `V`. It is the product of the monoid algebra of the free monoid on `V`,
for the chains as they occur in `TauCeti.wordBoundary`, as finitely supported functions on lists.
-/
def wordConcat : (List V →₀ K) →ₗ[K] (List V →₀ K) →ₗ[K] (List V →₀ K) :=
  linearCombination K fun l ↦ lmapDomain K K (l ++ ·)

@[simp]
theorem wordConcat_single_single (l l' : List V) (r s : K) :
    wordConcat K V (single l r) (single l' s) = single (l ++ l') (r * s) := by
  simp [wordConcat, mapDomain_single]

/-- The product of a word and a chain prepends the word to those of the chain. -/
theorem wordConcat_single_left (l : List V) (r : K) (z : List V →₀ K) :
    wordConcat K V (single l r) z = r • mapDomain (l ++ ·) z := by
  simp [wordConcat]

/-- The empty word is a left unit for concatenation. -/
@[simp]
theorem wordConcat_single_nil_left (z : List V →₀ K) : wordConcat K V (single [] 1) z = z := by
  simp [wordConcat_single_left]

/-- The product of a chain and a word appends the word to those of the chain. -/
theorem wordConcat_single_right (z : List V →₀ K) (w : List V) (r : K) :
    wordConcat K V z (single w r) = r • mapDomain (· ++ w) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, mapDomain_add, smul_add]
  | single l s => simp [mapDomain_single, mul_comm]

/-- The empty word is a right unit for concatenation. -/
@[simp]
theorem wordConcat_single_nil_right (z : List V →₀ K) : wordConcat K V z (single [] 1) = z := by
  simp [wordConcat_single_right]

/-- Concatenation of chains is associative. -/
theorem wordConcat_assoc (x y z : List V →₀ K) :
    wordConcat K V (wordConcat K V x y) z = wordConcat K V x (wordConcat K V y z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | single l r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single l' s =>
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | single l'' t => simp [mul_assoc]

/-- Concatenation of chains commutes with changing the letters of words. -/
theorem mapDomain_map_wordConcat (φ : V → W) (z w : List V →₀ K) :
    mapDomain (List.map φ) (wordConcat K V z w) =
      wordConcat K W (mapDomain (List.map φ) z) (mapDomain (List.map φ) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, mapDomain_add, hx, hy]
  | single l r =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, mapDomain_add, hx, hy]
    | single l' s => simp [mapDomain_single]

/-- **The Leibniz rule for concatenation.** For a chain `z` on words of length `p` and any chain
`w`, `∂(z w) = (∂z) w + (-1)^p z (∂w)`. -/
theorem wordBoundary_wordConcat (K : Type*) [CommRing K] {p : ℕ} {z : List V →₀ K}
    (hz : z ∈ supported K K {l : List V | l.length = p}) (w : List V →₀ K) :
    wordBoundary K V (wordConcat K V z w) =
      wordConcat K V (wordBoundary K V z) w + (-1 : ℤ) ^ p • wordConcat K V z
        (wordBoundary K V w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | single l r =>
    rw [wordConcat_single_right, map_smul, wordBoundary_mapDomain_append K hz,
      wordConcat_single_right, wordBoundary_single]
    simp only [map_sum, map_zsmul, wordConcat_single_right, smul_add, Finset.smul_sum,
      smul_comm r]

end Concat

/-! ### Exactness -/

/-- The augmented chain complex of a set `F` of words is **exact in degree `p`** when every cycle on
the words of `F` of length `p` is the boundary of a chain on the words of `F` of length `p + 1`.
When `F` is closed under deleting letters it is a semi-simplicial set, and this is the vanishing of
its reduced homology in degree `p - 1`. -/
def IsWordExactAt (F : Set (List V)) (p : ℕ) : Prop :=
  ∀ z ∈ supported k k {l ∈ F | l.length = p}, wordBoundary k V z = 0 →
    ∃ y ∈ supported k k {l ∈ F | l.length = p + 1}, wordBoundary k V y = z

variable {k}

theorem isWordExactAt_iff {F : Set (List V)} {p : ℕ} :
    IsWordExactAt k F p ↔ ∀ z ∈ supported k k {l ∈ F | l.length = p}, wordBoundary k V z = 0 →
      ∃ y ∈ supported k k {l ∈ F | l.length = p + 1}, wordBoundary k V y = z :=
  Iff.rfl

/-- **Coning off cycles.** If for every finite set of words of `F` of length `p` some letter `v` can
be prepended to each of them within `F`, then `F` is exact in degree `p`: a cycle `z` is the
boundary of its cone `v z`, by `∂(v z) = z - v ∂z`. -/
theorem IsWordExactAt.of_exists_cons_mem {F : Set (List V)} {p : ℕ}
    (h : ∀ s : Finset (List V), (∀ l ∈ s, l ∈ F ∧ l.length = p) → ∃ v, ∀ l ∈ s, v :: l ∈ F) :
    IsWordExactAt k F p := by
  intro z hz hdz
  have hzF (l : List V) (hl : l ∈ z.support) : l ∈ F ∧ l.length = p := (mem_supported k z).1 hz hl
  obtain ⟨v, hv⟩ := h z.support hzF
  refine ⟨mapDomain (v :: ·) z, mapDomain_mem_supported k (s := z.support)
    ((mem_supported k z).2 subset_rfl) fun l hl ↦ ⟨hv l hl, by simp [(hzF l hl).2]⟩, ?_⟩
  rw [wordBoundary_mapDomain_cons, hdz, mapDomain_zero, sub_zero]

/-- **Coning off a cycle at the last letter.** If the letter `a` can be appended within `G` to every
word of `F`, then a cycle `z` on the words of `F` of length `p` is the boundary of a chain on the
words of `G`, namely of `± z a`. -/
theorem exists_wordBoundary_eq_of_append_singleton_mem {F G : Set (List V)} {p : ℕ} {a : V}
    (ha : ∀ l ∈ F, l ++ [a] ∈ G) {z : List V →₀ k}
    (hz : z ∈ supported k k {l ∈ F | l.length = p}) (hdz : wordBoundary k V z = 0) :
    ∃ y ∈ supported k k {l ∈ G | l.length = p + 1}, wordBoundary k V y = z := by
  refine ⟨(-1 : ℤ) ^ p • mapDomain (· ++ [a]) z, Submodule.smul_of_tower_mem _ _
    (mapDomain_mem_supported k hz fun l hl ↦ ⟨ha l hl.1, by simp [hl.2]⟩), ?_⟩
  rw [map_zsmul, wordBoundary_mapDomain_append k (supported_mono (by exact fun l hl ↦ hl.2) hz),
    hdz]
  simp [smul_smul, ← mul_pow]

/-- A set of words containing a word with one letter is exact in degree `0`. -/
theorem IsWordExactAt.zero_of_mem {F : Set (List V)} {v : V} (h : [v] ∈ F) :
    IsWordExactAt k F 0 :=
  .of_exists_cons_mem fun _ hs ↦ ⟨v, fun l hl ↦ by rwa [List.length_eq_zero_iff.1 (hs l hl).2]⟩

/-- **Exactness passes to retracts.** If maps of letters `φ` and `σ` carry `F` to `F'` and `F'` to
`F`, and `σ ∘ φ` fixes the words of `F`, then `F` is exact where `F'` is. -/
theorem IsWordExactAt.of_map {F : Set (List V)} {F' : Set (List W)} {p : ℕ}
    (h : IsWordExactAt k F' p) (φ : V → W) (σ : W → V) (hφ : ∀ l ∈ F, l.map φ ∈ F')
    (hσ : ∀ l ∈ F', l.map σ ∈ F) (hσφ : ∀ l ∈ F, (l.map φ).map σ = l) :
    IsWordExactAt k F p := by
  intro z hz hdz
  obtain ⟨y, hy, hyz⟩ := h (mapDomain (List.map φ) z)
    (mapDomain_mem_supported k hz fun l hl ↦ ⟨hφ l hl.1, by simpa using hl.2⟩)
    (by rw [wordBoundary_mapDomain_map, hdz, mapDomain_zero])
  refine ⟨mapDomain (List.map σ) y,
    mapDomain_mem_supported k hy fun l hl ↦ ⟨hσ l hl.1, by simpa using hl.2⟩, ?_⟩
  rw [wordBoundary_mapDomain_map, hyz, ← mapDomain_comp]
  conv_rhs => rw [← mapDomain_id (v := z)]
  exact mapDomain_congr rfl fun l hl ↦ hσφ l ((mem_supported k z).1 hz hl).1

/-! ### The gluing lemma -/

section Gluing

variable {F : Set (List V)} {X : Set V} {p : ℕ}

open scoped Classical in
/-- The part of a word from its first letter outside `X` on. -/
private abbrev tail (X : Set V) (l : List V) : List V := l.dropWhile (· ∈ X)

private theorem tail_append {x : List V} (hx : ∀ a ∈ x, a ∈ X) (w : List V) :
    tail X (x ++ w) = tail X w := by
  classical
  exact List.dropWhile_append_of_pos (by simpa using hx)

private theorem exists_append_tail (X : Set V) (l : List V) :
    ∃ x, (∀ a ∈ x, a ∈ X) ∧ x ++ tail X l = l := by
  classical
  exact ⟨l.takeWhile (· ∈ X), fun a ha ↦ by simpa using List.mem_takeWhile_imp ha,
    List.takeWhile_append_dropWhile⟩

/-- A word in `X` followed by `v t` with one letter deleted has a tail of length at most `|t|`. -/
private theorem length_tail_append_eraseIdx_le {x : List V} (hx : ∀ a ∈ x, a ∈ X) {v : V}
    {t : List V} {i : ℕ} (hi : i < (v :: t).length) :
    (tail X (x ++ (v :: t).eraseIdx i)).length ≤ t.length := by
  rw [tail_append hx]
  refine (List.length_dropWhile_le _ _).trans ?_
  rw [List.length_eraseIdx_of_lt hi, List.length_cons, Nat.add_sub_cancel]

/-- Splitting off from a chain `z` its part `x w` on the words with a given tail `w`. -/
private theorem exists_sub_mem_supported {S : Set (List V)} {z : List V →₀ k}
    (hz : z ∈ supported k k S) (w : List V) :
    ∃ x ∈ supported k k {l | (∀ a ∈ l, a ∈ X) ∧ l ++ w ∈ S},
      z - mapDomain (· ++ w) x ∈ supported k k {l ∈ S | tail X l ≠ w} := by
  classical
  choose q hqX hq using exists_append_tail X
  have hzw : z.filter (tail X · = w) ∈ supported k k {l ∈ S | tail X l = w} := by
    simpa using (Finsupp.filterSupported (R := k)
      (t := {l ∈ S | tail X l = w}) (tail X · = w) (fun _ ha hp ↦ ⟨ha, hp⟩) ⟨z, hz⟩).property
  refine ⟨mapDomain q (z.filter (tail X · = w)),
    mapDomain_mem_supported k hzw fun l hl ↦ ⟨hqX l, ?_⟩, ?_⟩
  · obtain ⟨hl, rfl⟩ := hl
    rwa [hq]
  · have : mapDomain (· ++ w) (mapDomain q (z.filter (tail X · = w))) =
        z.filter (tail X · = w) := by
      rw [← mapDomain_comp]
      conv_rhs => rw [← mapDomain_id (v := z.filter (tail X · = w))]
      refine mapDomain_congr rfl fun l hl ↦ ?_
      obtain ⟨-, rfl⟩ := (mem_supported k _).1 hzw hl
      exact hq l
    rw [this, sub_eq_of_eq_add' (filter_add_filter_not z (tail X · = w)).symm]
    simpa using (Finsupp.filterSupported (R := k)
      (t := {l ∈ S | tail X l ≠ w}) (tail X · ≠ w) (fun _ ha hp ↦ ⟨ha, hp⟩) ⟨z, hz⟩).property

/-- Deleting a letter from a word whose tail is at most as long as `w`, and is not `w`, does not
produce the tail `w`: the deletion either leaves the tail or shortens it. -/
private theorem tail_eraseIdx_ne {l w : List V} (hle : (tail X l).length ≤ w.length)
    (hne : tail X l ≠ w) {i : ℕ} (hi : i < l.length) : tail X (l.eraseIdx i) ≠ w := by
  intro h
  obtain ⟨q, hq, hql⟩ := exists_append_tail X l
  rw [← hql] at h hi
  rcases lt_or_ge i q.length with hiq | hiq
  · rw [List.eraseIdx_append_of_lt_length hiq, tail_append fun a ha ↦
      hq a ((List.eraseIdx_sublist q i).subset ha)] at h
    exact hne ((List.dropWhile_idempotent _ _).symm.trans h)
  · rw [List.eraseIdx_append_of_length_le hiq, tail_append hq] at h
    rw [List.length_append] at hi
    have : (tail X ((tail X l).eraseIdx (i - q.length))).length ≤ _ :=
      List.length_dropWhile_le _ _
    rw [h, List.length_eraseIdx_of_lt (by omega)] at this
    omega

/-- Let `x` be a chain on words in `X` of a fixed length, let `w` start outside `X`, and let the
words of `z'` have tails other than `w` and not longer. If no word of `∂(z' + x w)` has tail `w`,
then `x` is a cycle: the words of `(∂x) w` have tail `w`, and the other terms of `∂(z' + x w)` do
not. -/
private theorem wordBoundary_eq_zero_of_tail {v : V} (hv : v ∉ X) {t : List V} {n : ℕ}
    {x z' : List V →₀ k} (hx : x ∈ supported k k {l | (∀ a ∈ l, a ∈ X) ∧ l.length = n})
    (hz' : z' ∈ supported k k {l | (tail X l).length ≤ t.length + 1 ∧ tail X l ≠ v :: t})
    (h : wordBoundary k V (z' + mapDomain (· ++ v :: t) x) ∈
      supported k k {l | tail X l ≠ v :: t}) : wordBoundary k V x = 0 := by
  classical
  set w := v :: t
  have htail : tail X w = w := List.dropWhile_cons_of_neg (by simpa using hv)
  have hX : mapDomain (· ++ w) (wordBoundary k V x) ∈ supported k k {l | tail X l = w} :=
    mapDomain_mem_supported k (s := {l | ∀ a ∈ l, a ∈ X})
      (wordBoundary_mem_supported k hx
        fun l hl i _ a ha ↦ hl.1 a ((List.eraseIdx_sublist l i).subset ha))
      fun l hl ↦ (tail_append hl w).trans htail
  have hne : mapDomain (· ++ w) (wordBoundary k V x) ∈ supported k k {l | tail X l ≠ w} := by
    rw [map_add, wordBoundary_mapDomain_append k (supported_mono (by exact fun l hl ↦ hl.2) hx),
      add_left_comm (wordBoundary k V z')] at h
    have hw (i) (hi : i ∈ Finset.range w.length) :
        mapDomain (· ++ w.eraseIdx i) x ∈ supported k k {l | tail X l ≠ w} := by
      refine mapDomain_mem_supported k hx fun l hl h ↦ ?_
      have := length_tail_append_eraseIdx_le hl.1 (Finset.mem_range.1 hi)
      rw [h] at this
      exact absurd this (by simp [w])
    exact (Submodule.add_mem_iff_left _ (add_mem
      (wordBoundary_mem_supported k hz' fun l hl i hi ↦ tail_eraseIdx_ne hl.1 hl.2 hi)
      (Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_of_tower_mem _ _ (hw i hi))))).1 h
  refine mapDomain_injective (List.append_left_injective w) ?_
  rw [mapDomain_zero]
  exact Submodule.disjoint_def.1 (disjoint_supported_supported (M := k) (R := k)
    (s := {l | tail X l = w}) (t := {l | tail X l ≠ w}) (Set.disjoint_left.2 fun l h h' ↦ h' h))
    _ hX hne

/-- Clearing one tail `w = v t` from a chain whose boundary is a chain on words in `X`: the part
`x w` of `z` on the words with tail `w` has `∂x = 0`, and by hypothesis it agrees modulo `K` with a
chain on words with shorter tails. -/
private theorem exists_sub_mem_of_tail {K : Submodule k (List V →₀ k)} {v : V} (hv : v ∉ X)
    {t : List V}
    (hK : ∀ x ∈ supported k k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F ∧
      x.length = p - (t.length + 1)}, wordBoundary k V x = 0 →
        ∃ z' ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length},
          mapDomain (· ++ v :: t) x - z' ∈ K)
    {S : Set (List V)} {z : List V →₀ k} (hz : z ∈ supported k k S)
    (hS : ∀ l ∈ S, l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length + 1)
    (hdz : wordBoundary k V z ∈ supported k k {l | ∀ a ∈ l, a ∈ X}) :
    ∃ z' ∈ supported k k ({l ∈ S | tail X l ≠ v :: t} ∪
        {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length}), z - z' ∈ K := by
  obtain ⟨x, hx, hzx⟩ := exists_sub_mem_supported (X := X) hz (v :: t)
  have hlen {l : List V} (hl : l ++ v :: t ∈ S) : l.length = p - (t.length + 1) := by
    have := (hS _ hl).2.1
    rw [List.length_append, List.length_cons] at this
    omega
  have hdx : wordBoundary k V x = 0 := by
    refine wordBoundary_eq_zero_of_tail hv
      (supported_mono (by exact fun l hl ↦ ⟨hl.1, hlen hl.2⟩) hx)
      (supported_mono (by exact fun l hl ↦ ⟨(hS l hl.1).2.2, hl.2⟩) hzx) ?_
    rw [sub_add_cancel]
    have hsub : {l : List V | ∀ a ∈ l, a ∈ X} ⊆ {l | tail X l ≠ v :: t} := fun l hl h ↦ by
      have : tail X l = [] := List.dropWhile_eq_nil_iff.2 (by simpa using hl)
      simp [this] at h
    exact supported_mono hsub hdz
  obtain ⟨z', hz', hxz'⟩ := hK x
    (supported_mono (by exact fun l hl ↦ ⟨hl.1, (hS _ hl.2).1, hlen hl.2⟩) hx) hdx
  refine ⟨z - mapDomain (· ++ v :: t) x + z',
    add_mem (supported_mono Set.subset_union_left hzx) (supported_mono Set.subset_union_right hz'),
    ?_⟩
  rwa [← sub_sub, sub_sub_cancel]

/-- Shortening the tails of a chain whose boundary is a chain on words in `X`, by clearing its
finitely many tails of the greatest length `m + 1` one after the other. -/
private theorem exists_sub_mem_length_tail_le {K : Submodule k (List V →₀ k)}
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F)
    (hKd : K ≤ LinearMap.ker (wordBoundary k V))
    (hK : ∀ v ∉ X, ∀ t : List V, v :: t ∈ F → t.length < p →
      ∀ x ∈ supported k k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F ∧
        x.length = p - (t.length + 1)}, wordBoundary k V x = 0 →
          ∃ z' ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length},
            mapDomain (· ++ v :: t) x - z' ∈ K)
    {m : ℕ} {z : List V →₀ k}
    (hz : z ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ m + 1})
    (hdz : wordBoundary k V z ∈ supported k k {l | ∀ a ∈ l, a ∈ X}) :
    ∃ z' ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ m}, z - z' ∈ K := by
  classical
  -- induction on the finite set `T` of the tails of length `m + 1` of the words of `z`
  suffices h : ∀ T : Finset (List V), ∀ z ∈ supported k k {l | l ∈ F ∧ l.length = p ∧
      ((tail X l).length ≤ m ∨ (tail X l).length = m + 1 ∧ tail X l ∈ T)},
      wordBoundary k V z ∈ supported k k {l | ∀ a ∈ l, a ∈ X} →
        ∃ z' ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ m}, z - z' ∈ K by
    refine h (z.support.image (tail X)) z (fun l hl ↦ ?_) hdz
    obtain ⟨h₁, h₂, h₃⟩ := (mem_supported k z).1 hz hl
    exact ⟨h₁, h₂, (Nat.le_succ_iff.1 h₃).imp_right fun h ↦ ⟨h, Finset.mem_image_of_mem _ hl⟩⟩
  clear! z
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun z hz _ ↦ ⟨z, by simpa using hz, by simp⟩
  | insert w T _ ihT =>
    intro z hz hdz
    by_cases hw : ∃ l ∈ z.support, tail X l = w ∧ w.length = m + 1
    · obtain ⟨l, hl, hlw, hwm⟩ := hw
      obtain ⟨hlF, hlp, -⟩ := (mem_supported k z).1 hz hl
      obtain ⟨v, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hwm
      have hv : v ∉ X := by
        have := List.dropWhile_get_zero_not (p := (· ∈ X)) l (by simp [hlw])
        simpa [hlw] using this
      obtain rfl : t.length = m := by simpa using hwm
      have hsub : (v :: t).Sublist l := hlw ▸ List.dropWhile_sublist _
      have htp : t.length < p := hlp ▸ hsub.length_le
      obtain ⟨z₁, hz₁, hzz₁⟩ := exists_sub_mem_of_tail hv (hK v hv t (hF l hlF _ hsub) htp) hz
        (fun l hl ↦ ⟨hl.1, hl.2.1, hl.2.2.elim (fun h ↦ h.trans (Nat.le_succ _)) fun h ↦ h.1.le⟩)
        hdz
      obtain ⟨z₂, hz₂, hzz₂⟩ := ihT z₁
        (supported_mono (by
          rintro l (⟨⟨h₁, h₂, h₃⟩, hne⟩ | ⟨h₁, h₂, h₃⟩)
          · exact ⟨h₁, h₂, h₃.imp_right fun h ↦ ⟨h.1, Finset.mem_of_mem_insert_of_ne h.2 hne⟩⟩
          · exact ⟨h₁, h₂, Or.inl h₃⟩) hz₁)
        (by rwa [← LinearMap.sub_mem_ker_iff.1 (hKd hzz₁)])
      exact ⟨z₂, hz₂, by simpa using add_mem hzz₁ hzz₂⟩
    · push Not at hw
      refine ihT z (fun l hl ↦ ?_) hdz
      obtain ⟨h₁, h₂, h₃⟩ := (mem_supported k z).1 hz hl
      exact ⟨h₁, h₂, h₃.imp_right fun h ↦ ⟨h.1, Finset.mem_of_mem_insert_of_ne h.2 fun h' ↦
        hw l hl h' (h' ▸ h.1)⟩⟩

/-- Moving a chain on the words of `F` whose boundary is a chain on words in `X` into the words in
`X`, modulo a module `K` of cycles. The hypothesis `hK` does this, for one tail `v t` starting
outside `X`, up to words with shorter tails. -/
private theorem exists_sub_mem {K : Submodule k (List V →₀ k)}
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F)
    (hKd : K ≤ LinearMap.ker (wordBoundary k V))
    (hK : ∀ v ∉ X, ∀ t : List V, v :: t ∈ F → t.length < p →
      ∀ x ∈ supported k k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F ∧
        x.length = p - (t.length + 1)}, wordBoundary k V x = 0 →
          ∃ z' ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length},
            mapDomain (· ++ v :: t) x - z' ∈ K)
    {z : List V →₀ k} (hz : z ∈ supported k k {l ∈ F | l.length = p})
    (hdz : wordBoundary k V z ∈ supported k k {l | ∀ a ∈ l, a ∈ X}) :
    ∃ z' ∈ supported k k {l ∈ {l ∈ F | ∀ a ∈ l, a ∈ X} | l.length = p}, z - z' ∈ K := by
  classical
  -- induction on a bound `m` for the lengths of the tails of the words of `z`
  suffices h : ∀ m, ∀ z ∈ supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ m},
      wordBoundary k V z ∈ supported k k {l | ∀ a ∈ l, a ∈ X} →
        ∃ z' ∈ supported k k {l ∈ {l ∈ F | ∀ a ∈ l, a ∈ X} | l.length = p}, z - z' ∈ K from
    h p z (supported_mono (by exact fun l hl ↦
      ⟨hl.1, hl.2, hl.2 ▸ List.length_dropWhile_le _ l⟩) hz) hdz
  clear! z
  intro m
  induction m with
  | zero =>
    refine fun z hz _ ↦ ⟨z, ?_, by simp⟩
    refine supported_mono (fun l hl ↦ ?_) hz
    refine ⟨⟨hl.1, ?_⟩, hl.2.1⟩
    simpa using List.dropWhile_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hl.2.2))
  | succ m ih =>
    intro z hz hdz
    obtain ⟨z₁, hz₁, hzz₁⟩ := exists_sub_mem_length_tail_le hF hKd hK hz hdz
    obtain ⟨z₂, hz₂, hzz₂⟩ := ih z₁ hz₁
      (by rwa [← LinearMap.sub_mem_ker_iff.1 (hKd hzz₁)])
    exact ⟨z₂, hz₂, by simpa using add_mem hzz₁ hzz₂⟩

/-- If the link in `X` of a word `w = v t` is exact, then a cycle `x = ∂y` on it gives a chain
`x w` which differs by the boundary `∂(y w)` from a chain on words with shorter tails. -/
private theorem exists_sub_wordBoundary_mem_of_isWordExactAt
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F) {v : V} {t : List V} (htp : t.length < p)
    (hlink : IsWordExactAt k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F} (p - (t.length + 1)))
    {x : List V →₀ k} (hx : x ∈ supported k k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F ∧
      x.length = p - (t.length + 1)}) (hdx : wordBoundary k V x = 0) :
    ∃ y ∈ supported k k {l ∈ F | l.length = p + 1},
      mapDomain (· ++ v :: t) x - wordBoundary k V y ∈
        supported k k {l | l ∈ F ∧ l.length = p ∧ (tail X l).length ≤ t.length} := by
  obtain ⟨y, hy, rfl⟩ := hlink x (supported_mono (by exact fun l hl ↦
    ⟨⟨hl.1, hl.2.1⟩, hl.2.2⟩) hx) hdx
  refine ⟨mapDomain (· ++ v :: t) y, mapDomain_mem_supported k hy fun l hl ↦ ⟨hl.1.2, ?_⟩, ?_⟩
  · rw [List.length_append, hl.2, List.length_cons]
    omega
  rw [wordBoundary_mapDomain_append k (supported_mono (by exact fun l hl ↦ hl.2) hy),
    sub_add_cancel_left]
  refine neg_mem (Submodule.smul_of_tower_mem _ _
    (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_of_tower_mem _ _
      (mapDomain_mem_supported k hy fun l hl ↦ ⟨?_, ?_, ?_⟩)))
  · exact hF _ hl.1.2 _ ((List.eraseIdx_sublist _ i).append_left l)
  · rw [List.length_append, hl.2, List.length_eraseIdx_of_lt (Finset.mem_range.1 hi),
      List.length_cons]
    omega
  · exact length_tail_append_eraseIdx_le hl.1.1 (Finset.mem_range.1 hi)

/-- **Reduction of cycles to a smaller alphabet.** Let `F` be a set of words closed under passing to
subwords. If the link in `X` of every word `u` of `F` of length at most `p` which starts outside `X`
is exact in degree `p - |u|`, then every cycle on the words of `F` of length `p` differs by a
boundary from one on the words of `F` in the alphabet `X`. -/
theorem exists_sub_wordBoundary_mem_supported
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F)
    (hlink : ∀ v ∉ X, ∀ t : List V, v :: t ∈ F → t.length < p →
      IsWordExactAt k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F} (p - (t.length + 1)))
    {z : List V →₀ k} (hz : z ∈ supported k k {l ∈ F | l.length = p})
    (hdz : wordBoundary k V z = 0) :
    ∃ y ∈ supported k k {l ∈ F | l.length = p + 1}, z - wordBoundary k V y ∈
      supported k k {l ∈ {l ∈ F | ∀ a ∈ l, a ∈ X} | l.length = p} := by
  obtain ⟨z', hz', hzz'⟩ := exists_sub_mem (X := X)
    (K := (supported k k {l ∈ F | l.length = p + 1}).map (wordBoundary k V)) hF
    (Submodule.map_le_iff_le_comap.2 fun y _ ↦
      Submodule.mem_comap.2 (LinearMap.mem_ker.2 (wordBoundary_wordBoundary k y)))
    (fun v hv t ht htp x hx hdx ↦ by
      obtain ⟨y, hy, h⟩ :=
        exists_sub_wordBoundary_mem_of_isWordExactAt hF htp (hlink v hv t ht htp) hx hdx
      exact ⟨_, h, Submodule.mem_map.2 ⟨y, hy, (sub_sub_cancel _ _).symm⟩⟩) hz
    (by rw [hdz]; exact zero_mem _)
  obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 hzz'
  exact ⟨y, hy, by rwa [hyz, sub_sub_cancel]⟩

/-- **Reduction of fillings to a smaller alphabet.** Let `F` be a set of words closed under passing
to subwords, and let `y` be a chain on the words of `F` of length `p + 1` whose boundary is a chain
on words in the alphabet `X`. Suppose that the link in `X` of every word `u` of `F` with
`2 ≤ |u| ≤ p + 1` which starts outside `X` is exact in degree `p + 1 - |u|`, and that the cycles of
length `p` on the link in `X` of a letter outside `X` are boundaries of chains on the words of `F`
in `X`, not necessarily in the link. Then `∂y` is the boundary of a chain on the words of `F` in
`X`. -/
theorem exists_mem_supported_wordBoundary_eq
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F)
    (hletter : ∀ v ∉ X, [v] ∈ F →
      ∀ x ∈ supported k k {x ∈ {x | (∀ a ∈ x, a ∈ X) ∧ x ++ [v] ∈ F} | x.length = p},
        wordBoundary k V x = 0 →
          ∃ y ∈ supported k k {l ∈ {l ∈ F | ∀ a ∈ l, a ∈ X} | l.length = p + 1},
            wordBoundary k V y = x)
    (hlink : ∀ v ∉ X, ∀ t : List V, t ≠ [] → v :: t ∈ F → t.length ≤ p →
      IsWordExactAt k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F} (p - t.length))
    {y : List V →₀ k} (hy : y ∈ supported k k {l ∈ F | l.length = p + 1})
    (hdy : wordBoundary k V y ∈ supported k k {l | ∀ a ∈ l, a ∈ X}) :
    ∃ y' ∈ supported k k {l ∈ {l ∈ F | ∀ a ∈ l, a ∈ X} | l.length = p + 1},
      wordBoundary k V y' = wordBoundary k V y := by
  obtain ⟨y', hy', h⟩ := exists_sub_mem (X := X) (K := LinearMap.ker (wordBoundary k V)) hF le_rfl
    (fun v hv t ht htp x hx hdx ↦ by
      obtain rfl | ht0 := eq_or_ne t []
      · -- replace `x v` by a filling of its boundary `± x`
        obtain ⟨y, hy, hyx⟩ := hletter v hv ht x
          (supported_mono (by exact fun l hl ↦ ⟨⟨hl.1, hl.2.1⟩, by simpa using hl.2.2⟩) hx) hdx
        refine ⟨(-1 : ℤ) ^ p • y, Submodule.smul_of_tower_mem _ _
          (supported_mono (by exact fun l hl ↦ ⟨hl.1.1, hl.2, by
            simpa [List.dropWhile_eq_nil_iff] using hl.1.2⟩) hy), ?_⟩
        rw [LinearMap.mem_ker, map_sub, map_zsmul, hyx, wordBoundary_mapDomain_append k
          (supported_mono (by exact fun l hl ↦ by simpa using hl.2.2) hx) [v], hdx]
        simp
      · obtain ⟨y, -, h⟩ := exists_sub_wordBoundary_mem_of_isWordExactAt hF htp
          (by simpa using hlink v hv t ht0 ht (Nat.lt_succ_iff.1 htp)) hx hdx
        exact ⟨_, h, by simp⟩) hy hdy
  exact ⟨y', hy', (LinearMap.sub_mem_ker_iff.1 h).symm⟩

/-- **Van der Kallen's gluing lemma**, first form. Let `F` be a set of words closed under passing to
subwords. If the words of `F` in the alphabet `X` are exact in degree `p`, and the link in `X` of
every word `u` of `F` of length at most `p` which starts outside `X` is exact in degree `p - |u|`,
then `F` is exact in degree `p`. -/
theorem IsWordExactAt.of_link (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F)
    (hX : IsWordExactAt k {l ∈ F | ∀ a ∈ l, a ∈ X} p)
    (hlink : ∀ v ∉ X, ∀ t : List V, v :: t ∈ F → t.length < p →
      IsWordExactAt k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F} (p - (t.length + 1))) :
    IsWordExactAt k F p := by
  intro z hz hdz
  obtain ⟨y, hy, hzy⟩ := exists_sub_wordBoundary_mem_supported hF hlink hz hdz
  obtain ⟨y', hy', h⟩ := hX _ hzy (by rw [map_sub, hdz, wordBoundary_wordBoundary, sub_zero])
  exact ⟨y + y', add_mem hy (supported_mono (by exact fun l hl ↦ ⟨hl.1.1, hl.2⟩) hy'), by
    rw [map_add, h, add_sub_cancel]⟩

/-- **Van der Kallen's gluing lemma**, second form. Let `F` be a set of words closed under passing
to subwords. If some letter `a` can be appended to every word of `F` in the alphabet `X`, and the
link in `X` of every word `u` of `F` of length at most `p` which starts outside `X` is exact in
degree `p - |u|`, then `F` is exact in degree `p`: a cycle `z` on the words in `X` is, up to sign,
the boundary of its cone `z a`. -/
theorem IsWordExactAt.of_link_of_append_singleton_mem
    (hF : ∀ l ∈ F, ∀ l', l'.Sublist l → l' ∈ F) {a : V}
    (ha : ∀ l ∈ F, (∀ b ∈ l, b ∈ X) → l ++ [a] ∈ F)
    (hlink : ∀ v ∉ X, ∀ t : List V, v :: t ∈ F → t.length < p →
      IsWordExactAt k {x | (∀ a ∈ x, a ∈ X) ∧ x ++ v :: t ∈ F} (p - (t.length + 1))) :
    IsWordExactAt k F p := by
  intro z hz hdz
  obtain ⟨y, hy, hzy⟩ := exists_sub_wordBoundary_mem_supported hF hlink hz hdz
  obtain ⟨y', hy', h⟩ := exists_wordBoundary_eq_of_append_singleton_mem
    (F := {l ∈ F | ∀ b ∈ l, b ∈ X}) (fun l hl ↦ ha l hl.1 hl.2) hzy
    (by rw [map_sub, hdz, wordBoundary_wordBoundary, sub_zero])
  exact ⟨y + y', add_mem hy hy', by rw [map_add, h, add_sub_cancel]⟩

end Gluing

end TauCeti
