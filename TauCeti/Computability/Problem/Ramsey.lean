/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Combinatorics.Ramsey.Infinite
import TauCeti.Computability.Hierarchy.Basic

/-!
# Ramsey's theorem and the infinitary pigeonhole principle as problems

This file states Ramsey's theorem `RTⁿ_k`, stable Ramsey's theorem for pairs `SRT²_k`, and the
infinitary pigeonhole principle `IPHP` as instance–solution problems on sets of natural numbers,
proves their totality, establishes that `RT¹_k` and `IPHP` admit computable solutions, and derives
their basic reducibilities and equivalences.

A `k`-coloring of the `n`-element subsets of `ℕ` (identified with strictly increasing lists
`s : List ℕ` satisfying `s.SortedLT` and `s.length = n`) is coded as a set `C : Set ℕ` of pairs
`Nat.pair (Encodable.encode s) c` with `c < k` assigning a unique color to each such tuple
(`IsColoringSet`). A set `H` is homogeneous for `C` (`IsHomogeneousFor`) when `H` is infinite and
all strictly increasing `n`-tuples with entries in `H` receive the same color. A `k`-coloring of
pairs is stable (`IsStableColoringSet`) when for each `x` the color of `[x, y]` eventually
stabilizes as `y → ∞`.

An instance of `Problem.iphp` is the graph `encodeNatPath f` of a function `f : ℕ → ℕ` with finite
range (without fixing a bound as part of the input); its solutions are the singletons `{i}` for
which the fiber `f ⁻¹' {i}` is infinite.

## Main definitions

* `TauCeti.ReverseMathematics.IsColoringSet`: coded `k`-colorings of `[ℕ]ⁿ`.
* `TauCeti.ReverseMathematics.encodeColoring`: canonical encoding of a tuple coloring `List ℕ → ℕ`.
* `TauCeti.ReverseMathematics.IsHomogeneousFor`: infinite homogeneous sets for a coded coloring.
* `TauCeti.ReverseMathematics.IsStableColoringSet`: coded stable `k`-colorings of `[ℕ]²`.
* `TauCeti.ReverseMathematics.Problem.rt`: Ramsey's theorem `RTⁿ_k` as a problem.
* `TauCeti.ReverseMathematics.Problem.srt2`: stable Ramsey's theorem `SRT²_k` as a problem.
* `TauCeti.ReverseMathematics.Problem.iphp`: the infinitary pigeonhole principle as a problem.

## Main results

* `TauCeti.ReverseMathematics.Problem.rt_isTotal`,
  `TauCeti.ReverseMathematics.Problem.srt2_isTotal`,
  `TauCeti.ReverseMathematics.Problem.iphp_isTotal`: all three problems are total.
* `TauCeti.ReverseMathematics.Problem.rt_one_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.iphp_admitsComputableSolutions`: `RT¹_k` and `IPHP` admit
  computable solutions.
* `TauCeti.ReverseMathematics.srt2_strongWeihrauchReducible_rt`: `SRT²_k ≤_sW RT²_k`.
* `TauCeti.ReverseMathematics.rt_one_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.iphp_computableEquivalent_id`: `RT¹_k ≡_c Id` and `IPHP ≡_c Id` for
  `k ≥ 1`.
* `TauCeti.ReverseMathematics.rt_one_computableReducible`,
  `TauCeti.ReverseMathematics.rt_one_computableEquivalent_iphp`: `RT¹_k ≤_c RT¹_j` for `j ≥ 1`,
  and `RT¹_k ≡_c IPHP` for `k ≥ 1`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 3.2, 4.2, 8.1 and 8.4.
* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Section III.7.
* F. P. Ramsey, *On a problem of formal logic*, Proceedings of the London Mathematical Society
  (2) 30 (1930), 264–286.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.SecondOrderArithmetic TauCeti.ArithmeticalHierarchy
open scoped TauCeti.ReverseMathematics

/-! ### Coded colorings and homogeneous sets -/

/-- `C : Set ℕ` canonically codes a `k`-coloring of `[ℕ]ⁿ` via pairs
`Nat.pair (Encodable.encode s) c` where `s` is a strictly increasing list of length `n` and
`c < k`. -/
def IsColoringSet (n k : ℕ) (C : Set ℕ) : Prop :=
  1 ≤ n ∧
    (∀ s : List ℕ, s.SortedLT → s.length = n →
      ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
    ∀ x ∈ C, ∃ s : List ℕ, ∃ c : ℕ,
      s.SortedLT ∧ s.length = n ∧ c < k ∧ x = Nat.pair (Encodable.encode s) c

/-- Unfolding characterization of `IsColoringSet`. -/
theorem isColoringSet_iff {n k : ℕ} {C : Set ℕ} :
    IsColoringSet n k C ↔
      1 ≤ n ∧
        (∀ s : List ℕ, s.SortedLT → s.length = n →
          ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
        ∀ x ∈ C, ∃ s : List ℕ, ∃ c : ℕ,
          s.SortedLT ∧ s.length = n ∧ c < k ∧ x = Nat.pair (Encodable.encode s) c :=
  Iff.rfl

/-- A coded `n`-tuple coloring has uniformity at least `1`. -/
theorem IsColoringSet.one_le_left {n k : ℕ} {C : Set ℕ} (h : IsColoringSet n k C) : 1 ≤ n :=
  h.1

/-- A coded `k`-coloring uses at least `1` color, since `[0, …, n - 1]` receives a color below
`k`. -/
theorem IsColoringSet.one_le_right {n k : ℕ} {C : Set ℕ} (h : IsColoringSet n k C) : 1 ≤ k := by
  obtain ⟨c, ⟨hc, -⟩, -⟩ := h.2.1 (List.range n) (List.sortedLT_range n) List.length_range
  omega

@[simp]
theorem not_isColoringSet_zero_left {k : ℕ} {C : Set ℕ} : ¬IsColoringSet 0 k C :=
  fun h => by have := h.one_le_left; omega

@[simp]
theorem not_isColoringSet_zero_right {n : ℕ} {C : Set ℕ} : ¬IsColoringSet n 0 C :=
  fun h => by have := h.one_le_right; omega

/-- Every color appearing in a coded `k`-coloring is strictly less than `k`. -/
theorem IsColoringSet.lt_of_pair_mem {n k : ℕ} {C : Set ℕ} (h : IsColoringSet n k C)
    {s : List ℕ} {c : ℕ} (hc : Nat.pair (Encodable.encode s) c ∈ C) : c < k := by
  obtain ⟨s', c', -, -, hc', heq⟩ := h.2.2 _ hc
  obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.1 heq
  exact hc'

/-- A coded `k`-coloring assigns at most one color to each strictly increasing `n`-tuple. -/
theorem IsColoringSet.unique_color {n k : ℕ} {C : Set ℕ} (h : IsColoringSet n k C)
    {s : List ℕ} (hs : s.SortedLT) (hlen : s.length = n) {c₁ c₂ : ℕ}
    (h₁ : Nat.pair (Encodable.encode s) c₁ ∈ C) (h₂ : Nat.pair (Encodable.encode s) c₂ ∈ C) :
    c₁ = c₂ :=
  (h.2.1 s hs hlen).unique ⟨h.lt_of_pair_mem h₁, h₁⟩ ⟨h.lt_of_pair_mem h₂, h₂⟩

/-- The canonical coded coloring associated to a function `f : List ℕ → ℕ` on strictly increasing
lists of length `n`. -/
def encodeColoring (n : ℕ) (f : List ℕ → ℕ) : Set ℕ :=
  {x | ∃ s : List ℕ, s.SortedLT ∧ s.length = n ∧ x = Nat.pair (Encodable.encode s) (f s)}

/-- Membership characterization for `encodeColoring`. -/
theorem mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {x : ℕ} :
    x ∈ encodeColoring n f ↔
      ∃ s : List ℕ, s.SortedLT ∧ s.length = n ∧ x = Nat.pair (Encodable.encode s) (f s) :=
  Iff.rfl

@[simp]
theorem pair_encode_mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {s : List ℕ} {c : ℕ} :
    Nat.pair (Encodable.encode s) c ∈ encodeColoring n f ↔
      s.SortedLT ∧ s.length = n ∧ f s = c := by
  constructor
  · rintro ⟨s', hs', hlen', heq⟩
    obtain ⟨henc, hval⟩ := Nat.pair_eq_pair.1 heq
    obtain rfl := Encodable.encode_injective henc
    exact ⟨hs', hlen', hval.symm⟩
  · rintro ⟨hs, hlen, rfl⟩
    exact ⟨s, hs, hlen, rfl⟩

/-- Encoding a function `f : List ℕ → ℕ` taking values below `k` on strictly increasing `n`-tuples
yields a valid coded `k`-coloring when `1 ≤ n`. -/
theorem isColoringSet_encodeColoring {n k : ℕ} {f : List ℕ → ℕ} (hn : 1 ≤ n)
    (hf : ∀ s : List ℕ, s.SortedLT → s.length = n → f s < k) :
    IsColoringSet n k (encodeColoring n f) := by
  refine ⟨hn, fun s hs hlen => ⟨f s, ⟨hf s hs hlen, ?_⟩, ?_⟩, fun x hx => ?_⟩
  · exact pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, rfl⟩
  · rintro c ⟨-, hc⟩
    exact (pair_encode_mem_encodeColoring_iff.1 hc).2.2.symm
  · obtain ⟨s, hs, hlen, rfl⟩ := hx
    exact ⟨s, f s, hs, hlen, hf s hs hlen, rfl⟩

/-- A constant coded coloring of singletons is computable. -/
theorem computablePred_mem_encodeColoring_one_const (c : ℕ) :
    ComputablePred (· ∈ encodeColoring 1 fun _ => c) := by
  have heq (x : ℕ) : x ∈ encodeColoring 1 (fun _ => c) ↔
      x.unpair.2 = c ∧ (Encodable.decode₂ (List ℕ) x.unpair.1).map List.length = some 1 := by
    constructor
    · rintro ⟨s, -, hlen, rfl⟩
      simp [hlen]
    · rintro ⟨h2, hdec⟩
      obtain ⟨s, hs, hlen⟩ := Option.map_eq_some_iff.1 hdec
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      refine ⟨[a], by simp [List.sortedLT_iff_pairwise], rfl, ?_⟩
      rw [Encodable.decode₂_eq_some.1 hs, ← h2]
      exact (Nat.pair_unpair x).symm
  have h1 : PrimrecPred fun x : ℕ => x.unpair.2 = c :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const c)
  have h2 : PrimrecPred fun x : ℕ =>
      (Encodable.decode₂ (List ℕ) x.unpair.1).map List.length = some 1 :=
    Primrec.eq.comp
      ((Primrec.decode₂.comp (Primrec.fst.comp Primrec.unpair)).option_map
        (Primrec.list_length.comp Primrec.snd))
      (Primrec.const (some 1))
  exact (h1.and h2).computablePred.of_eq fun x => (heq x).symm

/-- `H : Set ℕ` is an infinite homogeneous set for the coded `n`-tuple coloring `C`. -/
def IsHomogeneousFor (n : ℕ) (H C : Set ℕ) : Prop :=
  H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
    s.SortedLT → s.length = n → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C

/-- Unfolding characterization of `IsHomogeneousFor`. -/
theorem isHomogeneousFor_iff {n : ℕ} {H C : Set ℕ} :
    IsHomogeneousFor n H C ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
        s.SortedLT → s.length = n → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C :=
  Iff.rfl

/-- A homogeneous set is infinite. -/
theorem IsHomogeneousFor.infinite {n : ℕ} {H C : Set ℕ} (h : IsHomogeneousFor n H C) :
    H.Infinite :=
  h.1

/-- An infinite subset of a homogeneous set is homogeneous. -/
theorem IsHomogeneousFor.mono {n : ℕ} {H H' C : Set ℕ} (h : IsHomogeneousFor n H C)
    (hsub : H' ⊆ H) (hinf : H'.Infinite) : IsHomogeneousFor n H' C :=
  let ⟨_, c, hc⟩ := h
  ⟨hinf, c, fun s hs hlen hsH' => hc s hs hlen fun x hx => hsub (hsH' x hx)⟩

/-- Homogeneity for a coded coloring of singletons. -/
theorem isHomogeneousFor_one_iff {H C : Set ℕ} :
    IsHomogeneousFor 1 H C ↔ H.Infinite ∧ ∃ c : ℕ, ∀ x ∈ H, Nat.pair (Encodable.encode [x]) c ∈ C :=
  ⟨fun ⟨hinf, c, hc⟩ =>
      ⟨hinf, c, fun x hx => hc [x] (by simp [List.sortedLT_iff_pairwise]) rfl (by simpa using hx)⟩,
    fun ⟨hinf, c, hc⟩ => ⟨hinf, c, fun s _ hlen hsH => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
      exact hc x (hsH x (by simp))⟩⟩

/-- `C : Set ℕ` canonically codes a stable `k`-coloring of `[ℕ]²`: for every `x`, the color of
`[x, y]` is eventually constant for all sufficiently large `y > x`. -/
def IsStableColoringSet (k : ℕ) (C : Set ℕ) : Prop :=
  IsColoringSet 2 k C ∧
    ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C

/-- Unfolding characterization of `IsStableColoringSet`. -/
theorem isStableColoringSet_iff {k : ℕ} {C : Set ℕ} :
    IsStableColoringSet k C ↔
      IsColoringSet 2 k C ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C :=
  Iff.rfl

/-- Every stable coded `k`-coloring is a coded `k`-coloring of pairs. -/
theorem IsStableColoringSet.isColoringSet {k : ℕ} {C : Set ℕ} (h : IsStableColoringSet k C) :
    IsColoringSet 2 k C :=
  h.1

@[simp]
theorem not_isStableColoringSet_zero {C : Set ℕ} : ¬IsStableColoringSet 0 C :=
  fun h => not_isColoringSet_zero_right h.isColoringSet

/-- A constant coded `k`-coloring of pairs is stable for any color `c < k`. -/
theorem isStableColoringSet_encodeColoring_const {k c : ℕ} (hc : c < k) :
    IsStableColoringSet k (encodeColoring 2 fun _ => c) := by
  refine ⟨isColoringSet_encodeColoring (by omega) fun _ _ _ => hc, fun x => ⟨0, c, fun y _ hxy =>
    pair_encode_mem_encodeColoring_iff.2 ⟨?_, rfl, rfl⟩⟩⟩
  rw [List.sortedLT_iff_pairwise]
  simp [hxy]

/-! ### Ramsey's theorem and infinitary pigeonhole as problems -/

namespace Problem

/-- **Ramsey's theorem** `RTⁿ_k` as a problem: instances are coded `k`-colorings of `[ℕ]ⁿ`, and
solutions are infinite homogeneous sets. When `n = 0` or `k = 0`, the instance set is empty. -/
def rt (n k : ℕ) : Problem :=
  of {C | IsColoringSet n k C} fun C => {H | IsHomogeneousFor n H C}

@[simp]
theorem mem_instances_rt {n k : ℕ} {C : Set ℕ} :
    C ∈ (rt n k).instances ↔ IsColoringSet n k C := by
  simp [rt]

@[simp]
theorem mem_solutions_rt {n k : ℕ} {C H : Set ℕ} :
    H ∈ (rt n k).solutions C ↔ IsColoringSet n k C ∧ IsHomogeneousFor n H C := by
  simp [rt]

@[simp]
theorem instances_rt_zero_left (k : ℕ) : (rt 0 k).instances = ∅ := by
  ext C; simp

@[simp]
theorem instances_rt_zero_right (n : ℕ) : (rt n 0).instances = ∅ := by
  ext C; simp

/-- Ramsey's theorem `RTⁿ_k` is total for all `n, k : ℕ`. -/
theorem rt_isTotal (n k : ℕ) : (rt n k).IsTotal := by
  classical
  refine isTotal_iff.2 fun C hC => ?_
  rw [mem_instances_rt] at hC
  let χ : List ℕ → Fin k := fun s =>
    if h : s.SortedLT ∧ s.length = n then
      ⟨(hC.2.1 s h.1 h.2).exists.choose, (hC.2.1 s h.1 h.2).exists.choose_spec.1⟩
    else ⟨0, hC.one_le_right⟩
  obtain ⟨c, H, -, hH, hχ⟩ := Set.infinite_univ.exists_infinite_monochromatic_subset_list n χ
  refine ⟨H, mem_solutions_rt.2 ⟨hC, hH, c.val, fun s hs hlen hsH => ?_⟩⟩
  have hval : χ s = c := hχ s hs hlen hsH
  have hmem : Nat.pair (Encodable.encode s) (hC.2.1 s hs hlen).exists.choose ∈ C :=
    (hC.2.1 s hs hlen).exists.choose_spec.2
  have heq : (hC.2.1 s hs hlen).exists.choose = c.val := by
    have := congr_arg Fin.val hval
    simpa [χ, hs, hlen] using this
  rwa [← heq]

/-- **Stable Ramsey's theorem for pairs** `SRT²_k` as a problem: instances are stable coded
`k`-colorings of `[ℕ]²`, and solutions are infinite homogeneous sets. When `k = 0`, the instance
set is empty. -/
def srt2 (k : ℕ) : Problem :=
  of {C | IsStableColoringSet k C} fun C => {H | IsHomogeneousFor 2 H C}

@[simp]
theorem mem_instances_srt2 {k : ℕ} {C : Set ℕ} :
    C ∈ (srt2 k).instances ↔ IsStableColoringSet k C := by
  simp [srt2]

@[simp]
theorem mem_solutions_srt2 {k : ℕ} {C H : Set ℕ} :
    H ∈ (srt2 k).solutions C ↔ IsStableColoringSet k C ∧ IsHomogeneousFor 2 H C := by
  simp [srt2]

@[simp]
theorem instances_srt2_zero : (srt2 0).instances = ∅ := by
  ext C; simp

/-- Stable Ramsey's theorem `SRT²_k` is total for all `k : ℕ`. -/
theorem srt2_isTotal (k : ℕ) : (srt2 k).IsTotal := by
  refine isTotal_iff.2 fun C hC => ?_
  rw [mem_instances_srt2] at hC
  obtain ⟨H, hH⟩ := isTotal_iff.1 (rt_isTotal 2 k) C (mem_instances_rt.2 hC.isColoringSet)
  exact ⟨H, mem_solutions_srt2.2 ⟨hC, (mem_solutions_rt.1 hH).2⟩⟩

/-- The **infinitary pigeonhole principle** `IPHP` as a problem: instances are graphs
`encodeNatPath f` of functions `f : ℕ → ℕ` with finite range (without fixing a bound as part of
the input), and solutions are singletons `{i}` whose fiber `f ⁻¹' {i}` is infinite. -/
def iphp : Problem :=
  of {X | ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X}
    fun X => {Y | ∃ f : ℕ → ℕ, encodeNatPath f = X ∧ ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ Y = {i}}

/-- Unfolding characterization of the instances of `Problem.iphp`. -/
theorem mem_instances_iphp {X : Set ℕ} :
    X ∈ iphp.instances ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X := by
  simp [iphp]

/-- Unfolding characterization of the solutions of `Problem.iphp`. -/
theorem mem_solutions_iphp {X Y : Set ℕ} :
    Y ∈ iphp.solutions X ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X ∧
      ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ Y = {i} := by
  simp only [iphp, mem_solutions_of, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, g, hgf, hi⟩
    obtain rfl := encodeNatPath_injective hgf
    exact ⟨g, hf, rfl, hi⟩
  · rintro ⟨f, hf, rfl, hi⟩
    exact ⟨⟨f, hf, rfl⟩, f, rfl, hi⟩

@[simp]
theorem encodeNatPath_mem_instances_iphp {f : ℕ → ℕ} :
    encodeNatPath f ∈ iphp.instances ↔ (Set.range f).Finite := by
  simp [mem_instances_iphp]

@[simp]
theorem singleton_mem_solutions_iphp {f : ℕ → ℕ} {i : ℕ} :
    {i} ∈ iphp.solutions (encodeNatPath f) ↔ (Set.range f).Finite ∧ (f ⁻¹' {i}).Infinite := by
  simp [mem_solutions_iphp]

/-- The infinitary pigeonhole principle `IPHP` is total. -/
theorem iphp_isTotal : iphp.IsTotal := by
  refine isTotal_iff.2 fun X hX => ?_
  obtain ⟨f, hf, rfl⟩ := mem_instances_iphp.1 hX
  have : Finite (Set.range f) := hf.to_subtype
  rcases Finite.exists_infinite_fiber
      (fun x : ℕ => (⟨f x, Set.mem_range_self x⟩ : Set.range f)) with ⟨⟨i, _⟩, hi⟩
  have hfib : (f ⁻¹' {i}).Infinite := by
    refine Set.infinite_coe_iff.1 ?_
    have heq : ((fun x : ℕ => (⟨f x, Set.mem_range_self x⟩ : Set.range f)) ⁻¹' {⟨i, ‹_›⟩}) =
        f ⁻¹' {i} := by
      ext x
      simp [Subtype.ext_iff]
    exact heq ▸ hi
  exact ⟨{i}, singleton_mem_solutions_iphp.2 ⟨hf, hfib⟩⟩

/-! ### Computable solutions -/

/-- `RT¹_k` admits computable solutions: the color class of any infinite homogeneous set is
computable from the coloring. -/
theorem rt_one_admitsComputableSolutions (k : ℕ) : (rt 1 k).AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun C hC => ?_
  obtain ⟨H, hH⟩ := isTotal_iff.1 (rt_isTotal 1 k) C hC
  obtain ⟨hinf, c, hc⟩ := isHomogeneousFor_one_iff.1 (mem_solutions_rt.1 hH).2
  let H₀ : Set ℕ := {x | Nat.pair (Encodable.encode [x]) c ∈ C}
  have hsub : H ⊆ H₀ := fun x hx => hc x hx
  have hcomp : TuringReducible H₀.oracle C.oracle :=
    isSigma_zero_mem_iff_turingReducible.1
      ((isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl C.oracle)).preimage
        (Primrec₂.natPair.comp
          (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
          (Primrec.const c)).computableIn)
  exact ⟨H₀, mem_solutions_rt.2 ⟨mem_instances_rt.1 hC,
    isHomogeneousFor_one_iff.2 ⟨hinf.mono hsub, c, fun _ hx => hx⟩⟩, hcomp⟩

/-- `IPHP` admits computable solutions: every singleton `{i}` is computable. -/
theorem iphp_admitsComputableSolutions : iphp.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨Y, hY⟩ := isTotal_iff.1 iphp_isTotal X hX
  obtain ⟨-, -, -, i, -, rfl⟩ := mem_solutions_iphp.1 hY
  have hcomp : ComputablePred (· ∈ ({i} : Set ℕ)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const i)).computablePred.of_eq fun _ =>
      Set.mem_singleton_iff.symm
  exact ⟨{i}, hY, ((Set.turingReducible_empty_iff {i}).2 hcomp).trans
    (Set.empty_turingReducible X.oracle)⟩

end Problem

/-! ### Reductions and equivalences -/

/-- Stable Ramsey's theorem `SRT²_k` strongly Weihrauch-reduces to `RT²_k`. -/
theorem srt2_strongWeihrauchReducible_rt (k : ℕ) : Problem.srt2 k ≤_sW Problem.rt 2 k :=
  strongWeihrauchReducible_iff.2 ⟨.oracle, .oracle, fun C hC =>
    ⟨C, Problem.mem_instances_rt.2 (Problem.mem_instances_srt2.1 hC).isColoringSet,
      Oracle.Single.computesCharFun_oracle C, fun H hH =>
        ⟨H, Problem.mem_solutions_srt2.2
          ⟨Problem.mem_instances_srt2.1 hC, (Problem.mem_solutions_rt.1 hH).2⟩,
          Oracle.Single.computesCharFun_oracle H⟩⟩⟩

/-- For every `k ≥ 1`, `RT¹_k` is computably equivalent to `Problem.id`. -/
theorem rt_one_computableEquivalent_id {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1
      (Problem.rt_one_admitsComputableSolutions k),
    id_computableReducible_iff.2
      ⟨encodeColoring 1 fun _ => 0,
        Problem.mem_instances_rt.2 (isColoringSet_encodeColoring le_rfl fun _ _ _ => hk),
        computablePred_mem_encodeColoring_one_const 0⟩⟩

/-- `IPHP` is computably equivalent to `Problem.id`. -/
theorem iphp_computableEquivalent_id : Problem.iphp ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1 Problem.iphp_admitsComputableSolutions,
    id_computableReducible_iff.2
      ⟨encodeNatPath fun _ => 0,
        Problem.encodeNatPath_mem_instances_iphp.2 (by simp),
        (Set.turingReducible_empty_iff _).1
          ((turingReducible_encodeNatPath_iff_computableIn (fun _ => 0) ∅).2
            (ComputableIn.const 0))⟩⟩

/-- `RT¹_k` is computably reducible to `RT¹_j` for all `k : ℕ` and `j ≥ 1`. -/
theorem rt_one_computableReducible {j k : ℕ} (hj : 1 ≤ j) : Problem.rt 1 k ≤_c Problem.rt 1 j :=
  (admitsComputableSolutions_iff_computableReducible_id.1
    (Problem.rt_one_admitsComputableSolutions k)).trans (rt_one_computableEquivalent_id hj).2

/-- For every `k ≥ 1`, `RT¹_k` is computably equivalent to `IPHP`. -/
theorem rt_one_computableEquivalent_iphp {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.iphp :=
  ⟨(rt_one_computableEquivalent_id hk).1.trans iphp_computableEquivalent_id.2,
    iphp_computableEquivalent_id.1.trans (rt_one_computableEquivalent_id hk).2⟩

end TauCeti.ReverseMathematics
