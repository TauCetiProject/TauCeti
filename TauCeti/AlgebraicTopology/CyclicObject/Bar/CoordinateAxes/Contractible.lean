/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Simplices
public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology.WeaklyContractible
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import TauCeti.AlgebraicTopology.SimplicialObject.Pointed
import TauCeti.Data.List.Chain
import TauCeti.Data.List.DropRight
import TauCeti.Data.List.OfFn

/-!
# Contractibility of the word parts with a cyclic repetition

Let `ω` be a cyclic word with at least two different letters and with a cyclic repetition, that is,
with two equal cyclically consecutive letters. This file shows that the underlying simplicial set of
the part `B(ω)` of the reduced cyclic bar construction of the pointed monoid of the coordinate axes
(`TauCeti.CoordinateAxesMonoid.wordPart`) is weakly contractible. So its realization is contractible
and its reduced homology is zero. This is the underlying statement of Lemma 9(2) of Speirs, which
gives an equivariant contraction for the action of the circle on the realization; the action is not
considered here.

Neither condition can be dropped. If `ω` is nonempty and has no cyclic repetitions, then the reduced
homology of `B(ω)` with coefficients in `ℤ` is `ℤ` or `ℤ / 2` in degree `m - 1`, for `m` the length
of `ω` (`TauCeti/AlgebraicTopology/CyclicObject/Bar/CoordinateAxes/Homology.lean`).
For `ω = i ⋯ i`, the part `B(ω)` belongs to the cyclic bar construction of the free monoid on one
generator, and it is not contractible either.

## The proof

We show that the inclusion of the basepoint is an anodyne extension, by a pairing in the sense of
Moss. A nondegenerate simplex other than the basepoint is a list `L` of nonzero elements of `Π_ι`
whose entries after the first one are different from `1`. We call an entry short if it is `1` or a
coordinate `xᵢ`, and bad if it is not short, or if it is `xᵢ` and the product with the next entry is
nonzero. The pairing changes the list at its first bad entry.

* If this is `xᵢⁿ⁺²`, then `L` is the face of the list with `xᵢ, xᵢⁿ⁺¹` in its place.
* If it is `xᵢ`, then `L` is paired with its face which multiplies it with the next entry.
* If there is no bad entry, then `L` is paired by inserting or removing a first entry `1`.

The structure `RepetitionCell` contains a pair of such lists, `RepetitionCell.full` and its face
`RepetitionCell.merged`. If another face of `c.full` is the list `d.merged` of a pair `d`, then it
is the last one, which multiplies the last entry with the first. In this case the rank decreases
(`RepetitionCell.rank_lt`), as `ω` has at least two different letters. Here the rank is zero for the
pairs which insert a first entry `1`, and otherwise the number of entries at the end of the larger
list which have a nonzero product with its first entry. If `c.full` has no bad entry,
then the last face is not of this form, as `ω` has a cyclic repetition. So the pairing is regular.

## Main results

* `TauCeti.CoordinateAxesMonoid.anodyneExtensions_ofSimplex_point_ι`: the inclusion of the
  basepoint of `B(ω)` is an anodyne extension.
* `TauCeti.CoordinateAxesMonoid.isWeaklyContractible_wordPartCyclic`: the simplicial set `B(ω)` is
  weakly contractible.
* `TauCeti.CoordinateAxesMonoid.contractibleSpace_toTop_wordPartCyclic`: the realization of `B(ω)`
  is contractible.
* `TauCeti.CoordinateAxesMonoid.isZero_reducedHomology_wordPartCyclic_of_not_chain`: the reduced
  homology of `B(ω)` is zero.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3, Lemma 9.
* S. Moss, *Another approach to the Kan-Quillen model structure*, J. Homotopy Relat. Struct. 15
  (2020), 143–165, [doi:10.1007/s40062-019-00247-y](https://doi.org/10.1007/s40062-019-00247-y).
-/

universe u

namespace TauCeti

namespace CoordinateAxesMonoid

variable {ι : Type u} [DecidableEq ι] {u v w : CoordinateAxesMonoid ι}

/-! ### Bad entries -/

/-- Two consecutive entries are separated if the first one is `1` or their product is zero. -/
abbrev Separated (u v : CoordinateAxesMonoid ι) : Prop := u = 1 ∨ u * v = 0

/-- An entry is short if it is `1` or a coordinate. -/
def IsShort (u : CoordinateAxesMonoid ι) : Prop := u = 1 ∨ ∃ i, u = X i

/-- A product of two entries different from `1` is not short. -/
lemma not_isShort_mul (hu : u ≠ 1) (hv : v ≠ 1) : ¬ IsShort (u * v) := by
  by_cases huv : u * v = 0
  · rw [huv]
    exact not_or.2 ⟨zero_ne_one, fun ⟨i, h⟩ ↦ X_ne_zero i h.symm⟩
  obtain ⟨i, m, rfl⟩ := exists_eq_X_pow_succ (left_ne_zero_of_mul huv) hu
  obtain ⟨j, n, rfl⟩ := exists_eq_X_pow_succ (right_ne_zero_of_mul huv) hv
  rw [X_pow_succ_mul_X_pow_succ] at huv ⊢
  split_ifs at huv ⊢ with h
  · rintro (h' | ⟨k, h'⟩)
    · exact X_pow_succ_ne_one i (m + n + 1) h'
    · rw [← pow_one (X k)] at h'
      have := (X_pow_succ_eq_X_pow_succ_iff (n := 0)).1 h'
      omega
  · exact absurd rfl huv

/-- In the list `P ++ u :: S`, the entry `u` is the first bad entry. -/
structure IsFirstBad (P : List (CoordinateAxesMonoid ι)) (u : CoordinateAxesMonoid ι)
    (S : List (CoordinateAxesMonoid ι)) : Prop where
  chain : (P ++ [u]).IsChain Separated
  short : ∀ p ∈ P, IsShort p
  bad : ¬ IsShort u ∨ ∃ v ∈ S.head?, ¬ Separated u v

/-- If the first entry of a list is bad, then every other first bad entry is the first entry. -/
lemma IsFirstBad.eq_nil {P' S S' : List (CoordinateAxesMonoid ι)} (h : IsFirstBad [] u S)
    (h' : IsFirstBad P' v S') (e : u :: S = P' ++ v :: S') : P' = [] := by
  cases P' with
  | nil => rfl
  | cons p P' =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨w, hw, hsep⟩ := h.bad.resolve_left (not_not.2 (h'.short u (by simp)))
    refine absurd ((List.isChain_cons.1 h'.chain).1 w ?_) hsep
    simpa [List.head?_append] using hw

/-- The first bad entry of a list is unique. -/
lemma IsFirstBad.eq {P P' S S' : List (CoordinateAxesMonoid ι)} (h : IsFirstBad P u S)
    (h' : IsFirstBad P' v S') (e : P ++ u :: S = P' ++ v :: S') : P = P' ∧ u = v ∧ S = S' := by
  induction P generalizing P' with
  | nil =>
    obtain rfl := h.eq_nil h' e
    simpa using e
  | cons p P ih =>
    cases P' with
    | nil => exact absurd (h'.eq_nil h e.symm) (by simp)
    | cons p' P' =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := ih ⟨h.chain.tail, fun q hq ↦ h.short q (by simp [hq]), h.bad⟩
        ⟨h'.chain.tail, fun q hq ↦ h'.short q (by simp [hq]), h'.bad⟩ e
      simpa using this

/-- A list is clean if it has no bad entry. -/
structure IsClean (L : List (CoordinateAxesMonoid ι)) : Prop where
  chain : L.IsChain Separated
  short : ∀ u ∈ L, IsShort u

/-- A list with a first bad entry is not clean. -/
lemma IsFirstBad.not_isClean {P S : List (CoordinateAxesMonoid ι)} (h : IsFirstBad P u S) :
    ¬ IsClean (P ++ u :: S) := by
  intro hc
  obtain ⟨v, hv, h'⟩ := h.bad.resolve_left (not_not.2 (hc.short u (by simp)))
  exact h' ((List.isChain_cons.1 hc.chain.right_of_append).1 v hv)

/-- Inserting a first entry `1` keeps a list clean. -/
lemma IsClean.one_cons {L : List (CoordinateAxesMonoid ι)} (h : IsClean L) : IsClean (1 :: L) :=
  ⟨List.isChain_cons.2 ⟨fun _ _ ↦ .inl rfl, h.chain⟩, by simpa using ⟨.inl rfl, h.short⟩⟩

/-- A list is clean or has a first bad entry. -/
lemma isClean_or_exists_isFirstBad (L : List (CoordinateAxesMonoid ι)) :
    IsClean L ∨ ∃ P u S, L = P ++ u :: S ∧ IsFirstBad P u S := by
  induction L with
  | nil => exact .inl ⟨by simp, by simp⟩
  | cons u S ih =>
    by_cases hb : ¬ IsShort u ∨ ∃ v ∈ S.head?, ¬ Separated u v
    · exact .inr ⟨[], u, S, rfl, by simp, by simp, hb⟩
    push Not at hb
    rcases ih with ih | ⟨P, v, S, rfl, h⟩
    · exact .inl ⟨List.isChain_cons.2 ⟨hb.2, ih.chain⟩, by simpa using ⟨hb.1, ih.short⟩⟩
    · refine .inr ⟨u :: P, v, S, rfl, List.isChain_cons.2 ⟨?_, h.chain⟩,
        by simpa using ⟨hb.1, h.short⟩, h.bad⟩
      cases P <;> simpa using hb.2

/-! ### Words of lists -/

/-- The word of a list of elements of `Π_ι`: the concatenation of the words of its entries. -/
def entriesWord (L : List (CoordinateAxesMonoid ι)) : List ι :=
  L.flatMap fun u ↦ (word u).toList

omit [DecidableEq ι] in
/-- A list of short entries different from `1` is a list of coordinates. -/
lemma exists_eq_map_X {L : List (CoordinateAxesMonoid ι)} (h : ∀ u ∈ L, IsShort u)
    (h₁ : ∀ u ∈ L, u ≠ 1) : ∃ l : List ι, L = l.map X := by
  have : L ∈ Set.range (List.map (X : ι → CoordinateAxesMonoid ι)) := by
    rw [Set.range_list_map]
    exact fun u hu ↦ ((h u hu).resolve_left (h₁ u hu)).imp fun _ ↦ Eq.symm
  exact this.imp fun _ ↦ Eq.symm

/-- The word of the list of entries of a tuple is the word of the tuple. -/
lemma entriesWord_ofFn {n : ℕ} (x : Fin n → CoordinateAxesMonoid ι) :
    entriesWord (List.ofFn x) = tupleWord x := by
  rw [tupleWord_def, entriesWord, List.flatMap_def, List.map_ofFn, Function.comp_def]

/-- An entry `1` does not contribute to the word. -/
lemma entriesWord_one_cons (L : List (CoordinateAxesMonoid ι)) :
    entriesWord (1 :: L) = entriesWord L := by
  simp [entriesWord]

/-- The word of a list of coordinates. -/
lemma entriesWord_map_X (l : List ι) : entriesWord (l.map X) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [entriesWord] using ih

/-- Multiplying two consecutive entries with nonzero product does not change the word. -/
lemma entriesWord_mul_cons (huv : u * v ≠ 0) (P S : List (CoordinateAxesMonoid ι)) :
    entriesWord (P ++ (u * v) :: S) = entriesWord (P ++ u :: v :: S) := by
  simp [entriesWord, word.map_mul huv]

/-! ### The pairs of lists -/

variable (ω : Cycle ι)

/-- A pair of the pairing on the nondegenerate simplices of `B(ω)` other than the basepoint. It
consists of the list `pre ++ fst :: snd :: post` and its face `pre ++ (fst * snd) :: post`. Either
`fst` is the first bad entry of the former, or it is a first entry `1` before a clean list. -/
@[ext]
structure RepetitionCell where
  /-- The entries before the two entries to be multiplied. -/
  pre : List (CoordinateAxesMonoid ι)
  /-- The first of the two entries to be multiplied. -/
  fst : CoordinateAxesMonoid ι
  /-- The second of the two entries to be multiplied. -/
  snd : CoordinateAxesMonoid ι
  /-- The entries after the two entries to be multiplied. -/
  post : List (CoordinateAxesMonoid ι)
  ne_zero : ∀ u ∈ pre ++ fst :: snd :: post, u ≠ 0
  ne_one : ∀ u ∈ (pre ++ fst :: snd :: post).tail, u ≠ 1
  word_eq : (entriesWord (pre ++ fst :: snd :: post) : Cycle ι) = ω
  isShort_fst : IsShort fst
  mul_ne_zero : fst * snd ≠ 0
  shape : (fst ≠ 1 ∧ (pre ++ [fst]).IsChain Separated ∧ ∀ p ∈ pre, IsShort p) ∨
    (fst = 1 ∧ pre = [] ∧ IsClean (snd :: post))

namespace RepetitionCell

variable {ω} (c d : RepetitionCell ω)

/-- The larger list of a pair, with the entries `fst` and `snd`. -/
def full : List (CoordinateAxesMonoid ι) := c.pre ++ c.fst :: c.snd :: c.post

/-- The smaller list of a pair, with the entry `fst * snd`. -/
def merged : List (CoordinateAxesMonoid ι) := c.pre ++ (c.fst * c.snd) :: c.post

/-- The entries of the larger list are nonzero. -/
lemma full_ne_zero : ∀ u ∈ c.full, u ≠ 0 := by
  rw [full]
  exact c.ne_zero

/-- The entries of the larger list after the first one are different from `1`. -/
lemma full_tail_ne_one : ∀ u ∈ c.full.tail, u ≠ 1 := by
  rw [full]
  exact c.ne_one

/-- The cyclic word of the larger list is `ω`. -/
lemma entriesWord_full : (entriesWord c.full : Cycle ι) = ω := by
  rw [full]
  exact c.word_eq

variable {c d}

/-- The second of the two entries to be multiplied is not the first entry of the list, so it is
different from `1`. -/
lemma snd_ne_one : c.snd ≠ 1 :=
  c.ne_one _ (by cases c.pre <;> simp)

/-- If `fst` is not `1`, then it is the first bad entry of the larger list. -/
lemma isFirstBad_full (hc : c.fst ≠ 1) : IsFirstBad c.pre c.fst (c.snd :: c.post) := by
  obtain ⟨-, h₁, h₂⟩ := c.shape.resolve_right fun h ↦ hc h.1
  exact ⟨h₁, h₂, .inr ⟨c.snd, by simp, by simp [Separated, hc, c.mul_ne_zero]⟩⟩

/-- If `fst` is not `1`, then `fst * snd` is the first bad entry of the smaller list. -/
lemma isFirstBad_merged (hc : c.fst ≠ 1) : IsFirstBad c.pre (c.fst * c.snd) c.post := by
  obtain ⟨-, h₁, h₂⟩ := c.shape.resolve_right fun h ↦ hc h.1
  refine ⟨?_, h₂, .inl (not_isShort_mul hc snd_ne_one)⟩
  rw [List.isChain_append_singleton_iff] at h₁ ⊢
  exact ⟨h₁.1, fun x hx ↦ (h₁.2 x hx).imp_right fun h ↦ by rw [← mul_assoc, h, zero_mul]⟩

/-- If `fst` is `1`, then it is the first entry. -/
lemma pre_eq_nil (hc : c.fst = 1) : c.pre = [] :=
  (c.shape.resolve_left fun h ↦ h.1 hc).2.1

/-- If `fst` is `1`, then the entries after it form a clean list. -/
lemma isClean_snd_cons (hc : c.fst = 1) : IsClean (c.snd :: c.post) :=
  (c.shape.resolve_left fun h ↦ h.1 hc).2.2

/-- The larger list, if `fst` is `1`. -/
lemma full_eq_of_fst_eq_one (hc : c.fst = 1) : c.full = 1 :: c.snd :: c.post := by
  rw [full, pre_eq_nil hc, hc, List.nil_append]

/-- The smaller list, if `fst` is `1`. -/
lemma merged_eq_of_fst_eq_one (hc : c.fst = 1) : c.merged = c.snd :: c.post := by
  rw [merged, pre_eq_nil hc, hc, one_mul, List.nil_append]

/-- If `fst` is `1`, then the larger list is clean. -/
lemma isClean_full (hc : c.fst = 1) : IsClean c.full :=
  full_eq_of_fst_eq_one hc ▸ (isClean_snd_cons hc).one_cons

/-- If `fst` is `1`, then the smaller list is clean. -/
lemma isClean_merged (hc : c.fst = 1) : IsClean c.merged :=
  merged_eq_of_fst_eq_one hc ▸ isClean_snd_cons hc

/-- If `fst` is not `1`, then the larger list is not clean. -/
lemma not_isClean_full (hc : c.fst ≠ 1) : ¬ IsClean c.full := by
  rw [full]
  exact (isFirstBad_full hc).not_isClean

/-- If `fst` is not `1`, then the smaller list is not clean. -/
lemma not_isClean_merged (hc : c.fst ≠ 1) : ¬ IsClean c.merged := by
  rw [merged]
  exact (isFirstBad_merged hc).not_isClean

/-- No list is both the larger and the smaller list of a pair: the first bad entry of a larger list
is short, that of a smaller list is not, and a clean larger list starts with `1`. -/
lemma full_ne_merged : c.full ≠ d.merged := by
  intro h
  by_cases hc : c.fst = 1 <;> by_cases hd : d.fst = 1
  · rw [full_eq_of_fst_eq_one hc, merged_eq_of_fst_eq_one hd] at h
    exact snd_ne_one (List.cons.inj h).1.symm
  · exact not_isClean_merged hd (h ▸ isClean_full hc)
  · exact not_isClean_full hc (h ▸ isClean_merged hd)
  · rw [full, merged] at h
    have := (isFirstBad_full hc).eq (isFirstBad_merged hd) h
    exact not_isShort_mul hd snd_ne_one (this.2.1 ▸ c.isShort_fst)

/-- The larger list determines the pair. -/
lemma full_injective : Function.Injective (full : RepetitionCell ω → _) := by
  intro c d h
  by_cases hc : c.fst = 1 <;> by_cases hd : d.fst = 1
  · have h' := h
    rw [full_eq_of_fst_eq_one hc, full_eq_of_fst_eq_one hd] at h'
    simp only [List.cons.injEq, true_and] at h'
    exact RepetitionCell.ext ((pre_eq_nil hc).trans (pre_eq_nil hd).symm) (hc.trans hd.symm)
      h'.1 h'.2
  · exact absurd (h ▸ isClean_full hc) (not_isClean_full hd)
  · exact absurd (h ▸ isClean_full hd) (not_isClean_full hc)
  · rw [full, full] at h
    obtain ⟨h₁, h₂, h₃⟩ := (isFirstBad_full hc).eq (isFirstBad_full hd) h
    exact RepetitionCell.ext h₁ h₂ (List.cons.inj h₃).1 (List.cons.inj h₃).2

/-- A nonzero element is in at most one way the product of a coordinate and another element. -/
lemma eq_and_eq_of_mul_eq_mul {x y x' y' : CoordinateAxesMonoid ι} (hx : IsShort x)
    (hx' : IsShort x') (hx₁ : x ≠ 1) (hx'₁ : x' ≠ 1) (h₀ : x * y ≠ 0) (h : x * y = x' * y') :
    x = x' ∧ y = y' := by
  obtain ⟨i, rfl⟩ := hx.resolve_left hx₁
  obtain ⟨j, rfl⟩ := hx'.resolve_left hx'₁
  obtain ⟨n, rfl⟩ := exists_eq_X_pow_of_X_mul_ne_zero h₀
  obtain ⟨m, rfl⟩ := exists_eq_X_pow_of_X_mul_ne_zero (h ▸ h₀)
  rw [← pow_succ', ← pow_succ', X_pow_succ_eq_X_pow_succ_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The smaller list determines the pair. -/
lemma merged_injective : Function.Injective (merged : RepetitionCell ω → _) := by
  intro c d h
  by_cases hc : c.fst = 1 <;> by_cases hd : d.fst = 1
  · have h' := h
    rw [merged_eq_of_fst_eq_one hc, merged_eq_of_fst_eq_one hd] at h'
    exact RepetitionCell.ext ((pre_eq_nil hc).trans (pre_eq_nil hd).symm) (hc.trans hd.symm)
      (List.cons.inj h').1 (List.cons.inj h').2
  · exact absurd (h ▸ isClean_merged hc) (not_isClean_merged hd)
  · exact absurd (h ▸ isClean_merged hd) (not_isClean_merged hc)
  · rw [merged, merged] at h
    obtain ⟨h₁, h₂, h₃⟩ := (isFirstBad_merged hc).eq (isFirstBad_merged hd) h
    obtain ⟨h₄, h₅⟩ := eq_and_eq_of_mul_eq_mul c.isShort_fst d.isShort_fst hc hd
      c.mul_ne_zero h₂
    exact RepetitionCell.ext h₁ h₄ h₅ h₃

/-- The first bad entry of a smaller list is not short. -/
lemma not_isFirstBad_merged {P S : List (CoordinateAxesMonoid ι)} (h : c.merged = P ++ u :: S)
    (hu : IsShort u) : ¬ IsFirstBad P u S := by
  intro hf
  by_cases hc : c.fst = 1
  · exact hf.not_isClean (h ▸ isClean_merged hc)
  · rw [merged] at h
    exact not_isShort_mul hc snd_ne_one (((isFirstBad_merged hc).eq hf h).2.1 ▸ hu)

/-- The entries of the smaller list are nonzero. -/
lemma merged_ne_zero : ∀ u ∈ c.merged, u ≠ 0 := by
  have h := c.ne_zero
  simp only [List.forall_mem_append, List.forall_mem_cons] at h
  rw [merged, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨h.1, c.mul_ne_zero, h.2.2.2⟩

/-- The entries of the smaller list after the first one are different from `1`. -/
lemma merged_tail_ne_one : ∀ u ∈ c.merged.tail, u ≠ 1 := by
  have h := full_tail_ne_one c
  by_cases hc : c.fst = 1
  · rw [full_eq_of_fst_eq_one hc] at h
    rw [merged_eq_of_fst_eq_one hc]
    exact fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
  · have hlong : c.fst * c.snd ≠ 1 := fun h ↦
      not_isShort_mul hc snd_ne_one (.inl h)
    rw [full] at h
    rw [merged]
    rcases hp : c.pre with - | ⟨p, P⟩ <;> rw [hp] at h <;>
      simp only [List.nil_append, List.cons_append, List.tail_cons, List.forall_mem_append,
        List.forall_mem_cons] at h ⊢
    · exact h.2
    · exact ⟨h.1, hlong, h.2.2.2⟩

/-- If `ω` has two different letters, then every coordinate has product zero with an entry of the
larger list. -/
lemma exists_mem_full_X_mul_eq_zero (hω : ω.Nontrivial) (a : ι) : ∃ r ∈ c.full, X a * r = 0 := by
  by_contra! h
  have hmem (b : ι) (hb : b ∈ ω) : b = a := by
    rw [← c.entriesWord_full, Cycle.mem_coe_iff, entriesWord, List.mem_flatMap] at hb
    obtain ⟨u, hu, hb⟩ := hb
    exact ((mul_ne_zero_iff_forall_mem_word.1 (h u hu)).2.2 a (by simp) b hb).symm
  obtain ⟨x, y, hxy, hx, hy⟩ := hω
  exact hxy ((hmem x hx).trans (hmem y hy).symm)

/-- The number of entries at the end of a list after its first entry, up to the first exception,
which have a nonzero product with the first entry. -/
def _root_.TauCeti.CoordinateAxesMonoid.tailRank : List (CoordinateAxesMonoid ι) → ℕ
  | [] => 0
  | u :: L => (L.rtakeWhile (u * · ≠ 0)).length

/-- A last entry which has a nonzero product with the first entry contributes to `tailRank`. -/
lemma _root_.TauCeti.CoordinateAxesMonoid.tailRank_cons_concat (h : v * u ≠ 0)
    (R : List (CoordinateAxesMonoid ι)) :
    tailRank (u :: (R ++ [v])) = (R.rtakeWhile (u * · ≠ 0)).length + 1 := by
  rw [tailRank, List.rtakeWhile_concat_pos _ _ _ (by simpa [mul_comm] using h),
    List.length_append, List.length_singleton]

variable (c) in
/-- The rank of a pair: zero if `fst` is `1`, and otherwise the number `tailRank` of the larger
list. -/
def rank : ℕ := if c.fst = 1 then 0 else tailRank c.full

/-- The rank of a pair, if `fst` is `1`. -/
lemma rank_of_fst_eq_one (hc : c.fst = 1) : c.rank = 0 := by rw [rank, ite_eq_left hc]

/-- The rank of a pair, if `fst` is not `1`. -/
lemma rank_of_fst_ne_one (hc : c.fst ≠ 1) : c.rank = tailRank c.full := by
  rw [rank, ite_eq_right hc]

end RepetitionCell

/-! ### Faces -/

/-- The list `L'` is the face of index `i` of the list `L`: it is obtained by multiplying the
entries `i` and `i + 1` or, if `i` is the index of the last entry, the last entry and the first one.
-/
inductive Face : ℕ → List (CoordinateAxesMonoid ι) → List (CoordinateAxesMonoid ι) → Prop
  | inner (P : List (CoordinateAxesMonoid ι)) (u v : CoordinateAxesMonoid ι)
      (Q : List (CoordinateAxesMonoid ι)) :
      Face P.length (P ++ u :: v :: Q) (P ++ (u * v) :: Q)
  | last (u : CoordinateAxesMonoid ι) (R : List (CoordinateAxesMonoid ι))
      (v : CoordinateAxesMonoid ι) : Face (R.length + 1) (u :: (R ++ [v])) ((v * u) :: R)

namespace RepetitionCell

variable {ω} {c d : RepetitionCell ω}

/-- If `fst` is `1`, then no inner face other than the smaller list has only nonzero entries. -/
lemma not_inner_of_fst_eq_one (hc : c.fst = 1) {P Q : List (CoordinateAxesMonoid ι)}
    (htop : c.full = P ++ u :: v :: Q) (hP : P.length ≠ c.pre.length) (huv : u * v ≠ 0) :
    False := by
  rw [pre_eq_nil hc, List.length_nil] at hP
  rw [full_eq_of_fst_eq_one hc] at htop
  obtain ⟨p, P, rfl⟩ := List.exists_cons_of_length_pos (Nat.pos_of_ne_zero hP)
  have h := (List.cons.inj htop).2
  have hchain := (isClean_snd_cons hc).chain
  rw [h] at hchain
  refine (List.isChain_cons_cons.1 hchain.right_of_append).1.elim (fun hu ↦ ?_) huv
  refine c.full_tail_ne_one u ?_ hu
  rw [full_eq_of_fst_eq_one hc, h]
  simp

/-- No inner face of the larger list other than the smaller list is the smaller list of a pair. -/
lemma not_inner {P Q : List (CoordinateAxesMonoid ι)} (htop : c.full = P ++ u :: v :: Q)
    (hbot : d.merged = P ++ (u * v) :: Q) (hP : P.length ≠ c.pre.length) : False := by
  have huv : u * v ≠ 0 := merged_ne_zero (c := d) _ (by simp [hbot])
  by_cases hc : c.fst = 1
  · exact not_inner_of_fst_eq_one hc htop hP huv
  -- Otherwise the first bad entry of the face is `fst`, which is short.
  have hf := isFirstBad_full hc
  have hne := c.full_tail_ne_one
  have h := htop
  rw [full, List.append_eq_append_iff] at h
  rcases h with ⟨A, rfl, h⟩ | ⟨A, h, h'⟩
  · cases A with
    | nil => simp at hP
    | cons a A =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      refine not_isFirstBad_merged (c := d) (P := c.pre) (u := c.fst) (S := A ++ (u * v) :: Q)
        (by simp [hbot]) c.isShort_fst ⟨hf.chain, hf.short, .inr ?_⟩
      cases A with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj h'
        exact ⟨_, rfl, not_or.2 ⟨hc, mul_mul_ne_zero c.mul_ne_zero snd_ne_one huv⟩⟩
      | cons b A =>
        obtain ⟨rfl, -⟩ := List.cons.inj h'
        exact ⟨_, rfl, by simp [Separated, hc, c.mul_ne_zero]⟩
  · cases A with
    | nil => simp [h] at hP
    | cons a A =>
      obtain ⟨rfl, hQ⟩ := List.cons.inj h'
      have hchain := hf.chain
      rw [h, List.append_assoc] at hchain
      have hv : v ∈ (A ++ [c.fst]).head? := by
        simpa [List.head?_append] using (congrArg List.head? hQ).symm
      have hsep : Separated u v := (List.isChain_cons.1 hchain.right_of_append).1 v hv
      obtain rfl := hsep.resolve_right huv
      obtain rfl : P = [] := by
        by_contra hP'
        obtain ⟨p, P, rfl⟩ := List.exists_cons_of_ne_nil hP'
        exact hne 1 (by simp [htop]) rfl
      refine not_isFirstBad_merged (c := d) (P := A) (u := c.fst)
        (S := c.snd :: c.post) (by simpa [hbot] using hQ) c.isShort_fst
        ⟨by simpa using hchain.tail, fun p hp ↦ hf.short p (by simp [h, hp]), hf.bad⟩

/-- Let `y * s = v * u` be nonzero with `y ≠ 1`, and let `R` contain an entry which has product zero
with `y`. Then the list `y, s, R` has smaller `tailRank` than the list `u, R, v`. -/
lemma tailRank_cons_cons_lt {y s : CoordinateAxesMonoid ι} {R : List (CoordinateAxesMonoid ι)}
    (hy : y ≠ 1) (hvu : v * u ≠ 0) (h : y * s = v * u) (hR : ∃ r ∈ R, y * r = 0) :
    tailRank (y :: s :: R) < tailRank (u :: (R ++ [v])) := by
  obtain ⟨r, hr, hyr⟩ := hR
  -- An entry which has a nonzero product with `y` has a nonzero product with `u`.
  have himp (r) (hr : y * r ≠ 0) : u * r ≠ 0 := by
    have h' := mul_mul_ne_zero (mul_comm y s ▸ h ▸ hvu) hy hr
    rw [← mul_assoc, mul_comm s, h, mul_assoc] at h'
    exact right_ne_zero_of_mul h'
  rw [tailRank_cons_concat hvu, tailRank, Nat.lt_succ_iff]
  refine (List.suffix_rtakeWhile_iff.2 ⟨?_, fun x hx ↦ ?_⟩).length_le
  · refine (List.suffix_cons_iff.1 (List.rtakeWhile_suffix _ _)).resolve_left fun h ↦ ?_
    simpa [hyr] using List.rtakeWhile_eq_self_iff.1 h r (List.mem_cons_of_mem _ hr)
  · simpa using himp x (by simpa using List.mem_rtakeWhile_imp hx)

/-- If `ω` has two different letters, `c.fst` is not `1` and the last face of `c.full` is
`d.merged`, then `d` has smaller rank than `c`. -/
lemma rank_lt_of_last_of_fst_ne_one (hω : ω.Nontrivial) (hc : c.fst ≠ 1)
    {R : List (CoordinateAxesMonoid ι)} (htop : c.full = u :: (R ++ [v]))
    (hbot : d.merged = (v * u) :: R) : d.rank < c.rank := by
  have hvu : v * u ≠ 0 := merged_ne_zero _ (hbot ▸ List.mem_cons_self)
  have hv : v ≠ 1 := c.full_tail_ne_one v (by simp [htop])
  by_cases hd : d.fst = 1
  · rw [rank_of_fst_eq_one hd, rank_of_fst_ne_one hc, htop, tailRank_cons_concat hvu]
    exact Nat.succ_pos _
  rcases hpre : d.pre with - | ⟨p, D⟩
  · rw [merged, hpre, List.nil_append, List.cons.injEq] at hbot
    obtain ⟨h, rfl⟩ := hbot
    have hfull : d.full = d.fst :: d.snd :: d.post := by rw [full, hpre, List.nil_append]
    rw [rank_of_fst_ne_one hc, rank_of_fst_ne_one hd, htop, hfull]
    refine tailRank_cons_cons_lt hd hvu h ?_
    obtain ⟨a, ha⟩ := d.isShort_fst.resolve_left hd
    obtain ⟨r, hr, har⟩ := d.exists_mem_full_X_mul_eq_zero hω a
    rw [← ha] at har
    simp only [hfull, List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact absurd har (by rw [ha, ← pow_two]; exact X_pow_ne_zero a 2)
    · exact absurd har d.mul_ne_zero
    · exact ⟨r, hr, har⟩
  -- The first entry `v * u` of the last face is short, so `u = 1`. Hence `c.full` has the first bad
  -- entry of `d.merged`, which is not short.
  have hf := isFirstBad_merged hd
  have h := hbot
  rw [merged, hpre, List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hu : u = 1 := by
    by_contra hu
    exact not_isShort_mul hv hu (hf.short _ (by simp [hpre]))
  have hf' : IsFirstBad (1 :: D) (d.fst * d.snd) (d.post ++ [v]) := by
    have hchain := hf.chain
    rw [hpre] at hchain
    refine ⟨List.isChain_cons.2 ⟨fun _ _ ↦ .inl rfl, hchain.tail⟩, ?_,
      .inl (not_isShort_mul hd snd_ne_one)⟩
    simpa using ⟨.inl rfl, fun p hp ↦ hf.short p (by simp [hpre, hp])⟩
  have h : c.pre ++ c.fst :: c.snd :: c.post = 1 :: D ++ (d.fst * d.snd) :: (d.post ++ [v]) := by
    simpa [full, hu] using htop
  exact absurd (((isFirstBad_full hc).eq hf' h).2.1 ▸ c.isShort_fst)
    (not_isShort_mul hd snd_ne_one)

/-- If `ω` has two different letters and a cyclic repetition and `c.fst` is `1`, then the last face
of `c.full` is not the smaller list of a pair. -/
lemma not_last_of_fst_eq_one (hω : ω.Nontrivial) (hrep : ¬ ω.Chain (· ≠ ·)) (hc : c.fst = 1)
    {R : List (CoordinateAxesMonoid ι)} (htop : c.full = u :: (R ++ [v]))
    (hbot : d.merged = (v * u) :: R) : False := by
  -- By the cyclic repetition, the last entry of `c.full` is equal to the second one. So the last
  -- face starts with this entry twice, and its first bad entry is short.
  have hne := c.full_tail_ne_one
  have hword := c.entriesWord_full
  have hclean := isClean_snd_cons hc
  rw [htop] at hne hword
  rw [full_eq_of_fst_eq_one hc, List.cons.injEq] at htop
  obtain ⟨rfl, htop⟩ := htop
  rw [htop] at hclean
  obtain ⟨l, hl⟩ := exists_eq_map_X hclean.short hne
  replace hword : (l : Cycle ι) = ω := by
    rw [← hword, entriesWord_one_cons, hl, entriesWord_map_X]
  have hchain : l.IsChain (· ≠ ·) := by
    have h := hclean.chain
    rw [hl, List.isChain_map] at h
    refine h.imp fun a b h ↦ ?_
    rintro rfl
    exact h.elim (X_ne_one a) (by rw [← pow_two]; exact X_pow_ne_zero a 2)
  rcases List.eq_nil_or_concat' l with rfl | ⟨l, b, rfl⟩
  · simp at hl
  rw [List.map_append, List.map_singleton] at hl
  obtain ⟨rfl, hv⟩ := List.append_inj' hl rfl
  obtain rfl := List.singleton_inj.1 hv
  cases l with
  | nil => exact absurd (Cycle.length_nontrivial hω) (by simp [← hword])
  | cons a m =>
    obtain rfl : b = a := by
      by_contra hba
      refine hrep (hword ▸ ?_)
      rw [List.cons_append, Cycle.chain_coe_cons, ← List.cons_append,
        List.isChain_append_singleton_iff]
      exact ⟨hchain, by rw [← List.cons_append, List.getLast?_concat]; simpa using hba⟩
    refine not_isFirstBad_merged (c := d) (P := []) (u := X b) (S := X b :: m.map X)
      (by simp [hbot]) (.inr ⟨b, rfl⟩)
      ⟨by simp, by simp, .inr ⟨X b, rfl, not_or.2 ⟨X_ne_one b, ?_⟩⟩⟩
    rw [← pow_two]
    exact X_pow_ne_zero b 2

/-- If `ω` has two different letters and a cyclic repetition, and a face of `c.full` other than
`c.merged` is the smaller list of a pair `d`, then `d` has smaller rank than `c`. -/
theorem rank_lt (hω : ω.Nontrivial) (hrep : ¬ ω.Chain (· ≠ ·)) {i : ℕ}
    (h : Face i c.full d.merged) (hi : i ≠ c.pre.length) : d.rank < c.rank := by
  generalize ht : c.full = L, hb : d.merged = L' at h
  cases h with
  | inner P u v Q =>
    exact (not_inner ht hb hi).elim
  | last u R v =>
    by_cases hc : c.fst = 1
    · exact (not_last_of_fst_eq_one hω hrep hc ht hb).elim
    · exact rank_lt_of_last_of_fst_ne_one hω hc ht hb

end RepetitionCell

/-- If the first bad entry of a list of nonzero elements with cyclic word `ω`, whose entries after
the first one are different from `1`, is not short, then the list is the smaller list of a pair. -/
lemma exists_eq_merged_of_not_isShort {ω : Cycle ι} {P S : List (CoordinateAxesMonoid ι)}
    (h : IsFirstBad P u S) (hu : ¬ IsShort u) (h₀ : ∀ v ∈ P ++ u :: S, v ≠ 0)
    (h₁ : ∀ v ∈ (P ++ u :: S).tail, v ≠ 1) (hL : (entriesWord (P ++ u :: S) : Cycle ι) = ω) :
    ∃ c : RepetitionCell ω, P ++ u :: S = c.merged := by
  -- The pair splits the entry `u = xᵢⁿ⁺²` as the product of `xᵢ` and `xᵢⁿ⁺¹`.
  obtain ⟨i, n, rfl⟩ := exists_eq_X_pow_succ (h₀ u (by simp)) fun h ↦ hu (.inl h)
  rcases n with - | n
  · exact absurd (.inr ⟨i, by simp⟩) hu
  have hn : X i ^ (n + 1) ≠ (0 : CoordinateAxesMonoid ι) := X_pow_ne_zero i _
  have hn' : X i ^ (n + 1) ≠ (1 : CoordinateAxesMonoid ι) := X_pow_succ_ne_one i n
  have hX : X i * X i ^ (n + 1) = (X i ^ (n + 1 + 1) : CoordinateAxesMonoid ι) :=
    (pow_succ' _ _).symm
  have hX₀ : X i * X i ^ (n + 1) ≠ (0 : CoordinateAxesMonoid ι) := hX ▸ X_pow_ne_zero i _
  refine ⟨⟨P, X i, X i ^ (n + 1), S, ?_, ?_, ?_, .inr ⟨i, rfl⟩, hX₀,
    .inl ⟨X_ne_one i, ?_, h.short⟩⟩, by rw [RepetitionCell.merged, hX]⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons] at h₀ ⊢
    exact ⟨h₀.1, X_ne_zero i, hn, h₀.2.2⟩
  · rcases P with - | ⟨p, P⟩
    · simpa [hn'] using h₁
    · simp only [List.cons_append, List.tail_cons, List.forall_mem_append,
        List.forall_mem_cons] at h₁ ⊢
      exact ⟨h₁.1, X_ne_one i, hn', h₁.2.2⟩
  · rw [← entriesWord_mul_cons hX₀, hX, hL]
  · have hc := h.chain
    rw [List.isChain_append_singleton_iff] at hc ⊢
    refine ⟨hc.1, fun p hp ↦ (hc.2 p hp).imp_right fun h ↦ ?_⟩
    by_contra hne
    refine mul_mul_ne_zero hne (X_ne_one i) hX₀ ?_
    rw [hX, h]

/-- Every list of nonzero elements with nonempty cyclic word `ω` whose entries after the first one
are different from `1` is in a pair. -/
lemma exists_eq_full_or_eq_merged {ω : Cycle ι} (hω : ω ≠ Cycle.nil)
    {L : List (CoordinateAxesMonoid ι)} (h₀ : ∀ u ∈ L, u ≠ 0) (h₁ : ∀ u ∈ L.tail, u ≠ 1)
    (hL : (entriesWord L : Cycle ι) = ω) :
    ∃ c : RepetitionCell ω, L = c.full ∨ L = c.merged := by
  have hnil : entriesWord L ≠ [] := fun h ↦ hω (by rw [← hL, h, Cycle.coe_nil])
  rcases isClean_or_exists_isFirstBad L with h | ⟨P, u, S, rfl, h⟩
  · rcases L with - | ⟨u, S⟩
    · exact absurd rfl hnil
    by_cases hu : u = 1
    · subst hu
      rcases S with - | ⟨v, S⟩
      · exact absurd (by simp [entriesWord]) hnil
      · exact ⟨⟨[], 1, v, S, h₀, h₁, hL, .inl rfl, by simpa using h₀ v (by simp),
          .inr ⟨rfl, rfl, ⟨h.chain.tail, fun p hp ↦ h.short p (by simp [hp])⟩⟩⟩, .inl rfl⟩
    · refine ⟨⟨[], 1, u, S, by simpa using h₀, by simpa using ⟨hu, h₁⟩, ?_, .inl rfl,
        by simpa using h₀ u (by simp), .inr ⟨rfl, rfl, h⟩⟩, .inr (by simp [RepetitionCell.merged])⟩
      rw [List.nil_append, entriesWord_one_cons, hL]
  by_cases hu : IsShort u
  · obtain ⟨v, hv, hsep⟩ := h.bad.resolve_left (not_not.2 hu)
    rcases S with - | ⟨w, S⟩
    · simp at hv
    obtain rfl : w = v := by simpa using hv
    rw [Separated, not_or] at hsep
    exact ⟨⟨P, u, w, S, h₀, h₁, hL, hu, hsep.2, .inl ⟨hsep.1, h.chain, h.short⟩⟩, .inl rfl⟩
  · exact (exists_eq_merged_of_not_isShort h hu h₀ h₁ hL).imp fun _ ↦ .inr

/-- Multiplying two consecutive entries of a list gives a face. -/
lemma face_contractNth {L : List (CoordinateAxesMonoid ι)} {i : ℕ} (h : i + 1 < L.length) :
    Face i L (L.contractNth i (· * ·)) := by
  suffices ∃ P u v Q, L = P ++ u :: v :: Q ∧ P.length = i ∧
      L.contractNth i (· * ·) = P ++ (u * v) :: Q by
    obtain ⟨P, u, v, Q, hL, rfl, h⟩ := this
    rw [h, hL]
    exact .inner P u v Q
  induction i generalizing L with
  | zero =>
    obtain ⟨u, v, Q, rfl⟩ : ∃ u v Q, L = u :: v :: Q := by
      rcases L with - | ⟨u, - | ⟨v, Q⟩⟩ <;> simp at h ⊢
    exact ⟨[], u, v, Q, by simp⟩
  | succ i ih =>
    rcases L with - | ⟨p, L⟩
    · simp at h
    obtain ⟨P, u, v, Q, rfl, rfl, h'⟩ := ih (L := L) (by simpa using h)
    exact ⟨p :: P, u, v, Q, by simp [h']⟩

/-- The Hochschild faces of a tuple are the faces of its list of entries. -/
lemma face_ofFn {n : ℕ} (x : Fin (n + 2) → CoordinateAxesMonoid ι) (i : Fin (n + 2)) :
    Face i (List.ofFn x) (List.ofFn (hochschildFace i x)) := by
  cases i using Fin.lastCases with
  | cast j =>
    rw [hochschildFace_castSucc, List.ofFn_contractNth]
    exact face_contractNth (by simp [j.is_le])
  | last =>
    have hx : List.ofFn x =
        x 0 :: ((List.ofFn fun k : Fin n ↦ x k.castSucc.succ) ++ [x (Fin.last (n + 1))]) := by
      rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, Fin.succ_last]
    rw [hochschildFace_last, List.ofFn_cons, hx]
    simpa using Face.last (x 0) (List.ofFn fun k : Fin n ↦ x k.castSucc.succ) (x (Fin.last (n + 1)))

/-- The face of index `c.pre.length` of the larger list is the smaller one. -/
lemma RepetitionCell.eq_merged_of_face {ω : Cycle ι} {c : RepetitionCell ω}
    {L : List (CoordinateAxesMonoid ι)} (h : Face c.pre.length c.full L) : L = c.merged := by
  generalize ht : c.full = L', hi : c.pre.length = i at h
  rw [full] at ht
  cases h with
  | inner P u v Q =>
    obtain ⟨rfl, h⟩ := List.append_inj ht hi
    simp only [List.cons.injEq] at h
    rw [merged, h.1, h.2.1, h.2.2]
  | last u R v =>
    have := congrArg List.length ht
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

/-! ### Simplices and lists -/

open CategoryTheory Opposite Simplicial SSet reducedCyclicBar

variable {ω : Cycle ι}

variable (ω) in
/-- The underlying simplicial set of `B(ω)`. -/
noncomputable abbrev wordSSet : SSet.{u} := (wordPartCyclic ω).toSimplicial ⋙ forget Pointed

variable {m n : ℕ}

/-- The simplex `z` of `B(ω)` is given by the tuple with list of entries `L`. -/
def IsEntries (z : (wordSSet ω) _⦋n⦌) (L : List (CoordinateAxesMonoid ι)) : Prop :=
  ∃ x : Fin (n + 1) → CoordinateAxesMonoid ι,
    IsTuple (htr := FreeAddMonoid.coe_toList_add_comm) z x ∧ List.ofFn x = L

namespace IsEntries

variable {z z' : (wordSSet ω) _⦋n⦌} {L L' : List (CoordinateAxesMonoid ι)}

/-- The list of entries of a simplex of degree `n` has length `n + 1`. -/
lemma length_eq (hz : IsEntries z L) : L.length = n + 1 := by
  obtain ⟨x, -, rfl⟩ := hz
  simp

/-- Simplices of the same degree given by lists, the first of which has nonzero entries, are equal
exactly when the lists are. -/
lemma eq_iff (hz : IsEntries z L) (hz' : IsEntries z' L') (hL : ∀ u ∈ L, u ≠ 0) :
    z = z' ↔ L = L' := by
  obtain ⟨x, hz, rfl⟩ := hz
  obtain ⟨x', hz', rfl⟩ := hz'
  rw [List.ofFn_injective.eq_iff]
  exact hz.eq_iff hz' fun i ↦ hL _ (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- Simplices of arbitrary degrees given by lists, the first of which has nonzero entries, are equal
exactly when the lists are. -/
lemma mk_eq_mk_iff {z' : (wordSSet ω) _⦋m⦌} (hz : IsEntries z L) (hz' : IsEntries z' L')
    (hL : ∀ u ∈ L, u ≠ 0) : S.mk z = S.mk z' ↔ L = L' := by
  constructor
  · intro h
    obtain rfl : n = m := S.dim_eq_of_mk_eq h
    exact (hz.eq_iff hz' hL).1 ((S.ext_iff _ _).1 h)
  · rintro rfl
    obtain rfl : n = m := by simpa using hz.length_eq.symm.trans hz'.length_eq
    rw [(hz.eq_iff hz' hL).2 rfl]

/-- The faces of a simplex are given by the faces of its list of entries. -/
lemma exists_face {z : (wordSSet ω) _⦋n + 1⦌} (hz : IsEntries z L) (i : Fin (n + 2)) :
    ∃ L', Face i L L' ∧ IsEntries ((wordSSet ω).δ i z) L' := by
  obtain ⟨x, hz, rfl⟩ := hz
  rw [SimplicialObject.comp_forget_δ_apply]
  exact ⟨_, face_ofFn x i, _, hz.δ i, rfl⟩

/-- A simplex other than the basepoint is nondegenerate exactly when its entries after the first one
are different from `1`. -/
lemma mem_nonDegenerate_iff (hz : IsEntries z L) (hL : ∀ u ∈ L, u ≠ 0) :
    z ∈ (wordSSet ω).nonDegenerate n ↔ ∀ u ∈ L.tail, u ≠ 1 := by
  obtain ⟨x, hz, rfl⟩ := hz
  rw [hz.mem_nonDegenerate_iff fun i ↦ hL _ (List.mem_ofFn.2 ⟨i, rfl⟩), List.ofFn_succ,
    List.tail_cons, List.forall_mem_ofFn_iff]

end IsEntries

variable (ω) in
/-- The basepoint of `B(ω)`, as a subcomplex. -/
noncomputable abbrev pointSubcomplex : (wordSSet ω).Subcomplex :=
  Subcomplex.ofSimplex ((wordPartCyclic ω).toSimplicial _⦋0⦌).point

/-- A simplex other than the basepoint is given by a list of nonzero elements with cyclic word `ω`.
-/
lemma exists_isEntries_of_notMem {z : (wordSSet ω) _⦋n⦌} (hz : z ∉ (pointSubcomplex ω).obj _) :
    ∃ L, (∀ u ∈ L, u ≠ 0) ∧ (entriesWord L : Cycle ι) = ω ∧ IsEntries z L := by
  obtain ⟨x, hx, hω, hzx⟩ := exists_isTuple_tupleWord_eq_of_ne_point
    (SimplicialObject.mem_ofSimplex_point_obj_iff.not.1 hz)
  refine ⟨_, List.forall_mem_ofFn_iff.2 hx, ?_, x, hzx, rfl⟩
  rw [← hω, entriesWord_ofFn]

/-- A simplex given by a list of nonzero elements is not the basepoint. -/
lemma IsEntries.notMem {z : (wordSSet ω) _⦋n⦌} {L : List (CoordinateAxesMonoid ι)}
    (hz : IsEntries z L) (hL : ∀ u ∈ L, u ≠ 0) : z ∉ (pointSubcomplex ω).obj _ := by
  obtain ⟨x, hz, rfl⟩ := hz
  intro h
  obtain ⟨i, hi⟩ := hz.eq_point_iff.1 (SimplicialObject.mem_ofSimplex_point_obj_iff.1 h)
  exact hL _ (List.mem_ofFn.2 ⟨i, rfl⟩) hi

/-! ### The pairing -/

namespace RepetitionCell

variable (c d : RepetitionCell ω)

/-- The degree of the smaller simplex of a pair. -/
def dim : ℕ := c.pre.length + c.post.length

/-- The index of the smaller simplex as a face of the larger one. -/
def index : Fin (c.dim + 2) := ⟨c.pre.length, by rw [dim]; omega⟩

/-- The larger list of a pair gives a simplex. -/
lemma exists_isEntries_full : ∃ z : (wordSSet ω) _⦋c.dim + 1⦌, IsEntries z c.full := by
  have hl : c.full.length = c.dim + 2 := by simp [full, dim]; omega
  have hx : List.ofFn (fun i : Fin (c.dim + 2) ↦ c.full.get (i.cast hl.symm)) = c.full := by
    rw [← List.ofFn_congr hl, List.ofFn_get]
  obtain ⟨z, hz⟩ := exists_isTuple_of_coe_tupleWord_eq (ω := ω)
    (x := fun i : Fin (c.dim + 2) ↦ c.full.get (i.cast hl.symm)) (by
      rw [← entriesWord_ofFn, hx]
      exact c.entriesWord_full)
  exact ⟨z, _, hz, hx⟩

/-- The larger simplex of a pair. -/
noncomputable def simplex : (wordSSet ω) _⦋c.dim + 1⦌ := c.exists_isEntries_full.choose

/-- The larger simplex is given by the larger list. -/
lemma isEntries_simplex : IsEntries c.simplex c.full := c.exists_isEntries_full.choose_spec

/-- The smaller simplex is given by the smaller list. -/
lemma isEntries_face : IsEntries ((wordSSet ω).δ c.index c.simplex) c.merged := by
  obtain ⟨L, h, hL⟩ := c.isEntries_simplex.exists_face c.index
  exact c.eq_merged_of_face h ▸ hL

/-- The pairing on the nondegenerate simplices of `B(ω)` other than the basepoint. -/
noncomputable def pairingCore (hω : ω ≠ Cycle.nil) : (pointSubcomplex ω).PairingCore where
  ι := RepetitionCell ω
  dim := dim
  simplex := simplex
  index := index
  nonDegenerate₁ c :=
    (c.isEntries_simplex.mem_nonDegenerate_iff c.full_ne_zero).2 c.full_tail_ne_one
  nonDegenerate₂ c :=
    (c.isEntries_face.mem_nonDegenerate_iff c.merged_ne_zero).2 c.merged_tail_ne_one
  notMem₁ c := c.isEntries_simplex.notMem c.full_ne_zero
  notMem₂ c := c.isEntries_face.notMem c.merged_ne_zero
  injective_type₁' {c d} h := full_injective <|
    (c.isEntries_simplex.mk_eq_mk_iff d.isEntries_simplex c.full_ne_zero).1 h
  injective_type₂' {c d} h := merged_injective <|
    (c.isEntries_face.mk_eq_mk_iff d.isEntries_face c.merged_ne_zero).1 h
  type₁_ne_type₂' c d := (c.isEntries_simplex.mk_eq_mk_iff d.isEntries_face c.full_ne_zero).not.2
    full_ne_merged
  surjective' x := by
    obtain ⟨L, h₀, hL, hx⟩ := exists_isEntries_of_notMem x.notMem
    obtain ⟨c, h⟩ := exists_eq_full_or_eq_merged hω h₀
      ((hx.mem_nonDegenerate_iff h₀).1 x.nonDegenerate) hL
    exact ⟨c, h.imp (hx.mk_eq_mk_iff c.isEntries_simplex h₀).2
      (hx.mk_eq_mk_iff c.isEntries_face h₀).2⟩

/-- The rank is a rank function for the pairing. -/
noncomputable def weakRankFunction {hnil : ω ≠ Cycle.nil} (hω : ω.Nontrivial)
    (hrep : ¬ ω.Chain (· ≠ ·)) :
    (pairingCore hnil).WeakRankFunction ℕ where
  rank := rank
  lt {c d} h hdim := by
    obtain ⟨hne, h⟩ := h
    obtain ⟨f, hf, hδ⟩ := N.le_iff_exists_mono.1 h.le
    have key {n : ℕ} (hn : n = d.dim) (z : (wordSSet ω) _⦋n⦌) (hz : IsEntries z c.merged)
        (f : ⦋n⦌ ⟶ ⦋d.dim + 1⦌) (_ : Mono f) (hδ : (wordSSet ω).map f.op d.simplex = z) :
        rank c < rank d := by
      subst hn hδ
      obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
      obtain ⟨L, hface, hL⟩ := d.isEntries_simplex.exists_face i
      obtain rfl := (hz.eq_iff hL c.merged_ne_zero).1 rfl
      refine rank_lt hω hrep hface fun hi ↦ hne (merged_injective ?_)
      exact d.eq_merged_of_face (hi ▸ hface)
    exact key hdim _ c.isEntries_face f hf hδ

end RepetitionCell

/-! ### Contractibility -/

public section

/-- If `ω` has two different letters and a cyclic repetition, then the inclusion of the basepoint
into the underlying simplicial set of `B(ω)` is an anodyne extension. -/
theorem anodyneExtensions_ofSimplex_point_ι (hω : ω.Nontrivial) (hrep : ¬ ω.Chain (· ≠ ·)) :
    anodyneExtensions (Subcomplex.ofSimplex (X := (wordPartCyclic ω).toSimplicial ⋙ forget Pointed)
      ((wordPartCyclic ω).toSimplicial _⦋0⦌).point).ι := by
  have hnil : ω ≠ Cycle.nil := fun h ↦ by simpa [h] using Cycle.length_nontrivial hω
  -- The smaller simplex of a pair is a face of the larger one for a single index.
  have : (RepetitionCell.pairingCore hnil).IsProper :=
    ⟨fun c ↦ (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨c.index, rfl, fun i hi ↦ by
      obtain ⟨L, hface, hL⟩ := c.isEntries_simplex.exists_face i
      obtain rfl := (c.isEntries_face.eq_iff hL c.merged_ne_zero).1 hi.symm
      by_contra hne
      exact (RepetitionCell.rank_lt hω hrep hface fun h ↦ hne (Fin.ext h)).false⟩⟩
  have := (RepetitionCell.weakRankFunction (hnil := hnil) hω hrep).isRegular
  exact (RepetitionCell.pairingCore hnil).pairing.anodyneExtensions

/-- **Contractibility of the word parts with a cyclic repetition.** If `ω` has two different letters
and a cyclic repetition, then the underlying simplicial set of `B(ω)` is weakly contractible. -/
theorem isWeaklyContractible_wordPartCyclic (hω : ω.Nontrivial) (hrep : ¬ ω.Chain (· ≠ ·)) :
    IsWeaklyContractible ((wordPartCyclic ω).toSimplicial ⋙ forget Pointed) := by
  have := (anodyneExtensions_ofSimplex_point_ι hω hrep).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (pointSubcomplex ω).ι).1
    inferInstance

/-- If `ω` has two different letters and a cyclic repetition, then the realization of the underlying
simplicial set of `B(ω)` is contractible. -/
theorem contractibleSpace_toTop_wordPartCyclic (hω : ω.Nontrivial) (hrep : ¬ ω.Chain (· ≠ ·)) :
    ContractibleSpace |(wordPartCyclic ω).toSimplicial ⋙ forget Pointed| :=
  have := isWeaklyContractible_wordPartCyclic hω hrep
  inferInstance

/-- If `ω` has two different letters and a cyclic repetition, then the reduced homology of `B(ω)` is
zero. -/
theorem isZero_reducedHomology_wordPartCyclic_of_not_chain (hω : ω.Nontrivial)
    (hrep : ¬ ω.Chain (· ≠ ·)) (k : Type u) [Ring k] (n : ℕ) :
    Limits.IsZero ((SimplicialObject.reducedHomology k n).obj (wordPartCyclic ω).toSimplicial) :=
  have := isWeaklyContractible_wordPartCyclic hω hrep
  SimplicialObject.isZero_reducedHomology_of_isWeaklyContractible k n _

end

end CoordinateAxesMonoid

end TauCeti
