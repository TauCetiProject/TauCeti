/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Finset.Defs
import TauCeti.Combinatorics.Ramsey.Infinite
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Data.Set.Infinite

/-!
# Ramsey's theorem and the infinitary pigeonhole principle as problems

This file states Ramsey's theorem `RTⁿ_k`, stable Ramsey's theorem for pairs `SRT²_k`, and the
infinitary pigeonhole principle `IPHP` as instance–solution problems on sets of natural numbers,
together with the unbounded-color singleton Ramsey theorem `RT¹`. It proves their totality,
establishes that `RT¹_k`, `RT¹`, and `IPHP` admit computable solutions, and derives their basic
reducibilities and equivalences.

A `k`-coloring of the `n`-element subsets of `ℕ` (identified with strictly increasing lists
`s : List ℕ` satisfying `s.SortedLT` and `s.length = n`) is coded as a set `C : Set ℕ` of pairs
`Nat.pair (Encodable.encode s) c` with `c < k` assigning a unique color to each such tuple
(`IsColoringSet`). A set `H` is homogeneous for `C` (`IsHomogeneousFor`) when `H` is infinite and
all strictly increasing `n`-tuples with entries in `H` receive the same color. A `k`-coloring of
pairs is stable (`IsStableColoringSet`) when for each `x` the color of `[x, y]` eventually
stabilizes as `y → ∞`.

An instance of `Problem.iphp` is the graph `encodeNatPath f` of a function `f : ℕ → ℕ` with finite
range (without fixing a bound as part of the input); its solutions are the singletons `{i}` for
which the fiber `f ⁻¹' {i}` is infinite. The problem `Problem.rt1` has the same instances as
`Problem.iphp`, and its solutions are the infinite sets on which `f` is constant.

## Main definitions

* `TauCeti.ReverseMathematics.IsColoringSet`: coded `k`-colorings of `[ℕ]ⁿ`.
* `TauCeti.ReverseMathematics.encodeColoring`: canonical encoding of a tuple coloring `List ℕ → ℕ`.
* `TauCeti.ReverseMathematics.IsHomogeneousFor`: infinite homogeneous sets for a coded coloring.
* `TauCeti.ReverseMathematics.IsStableColoringSet`: coded stable `k`-colorings of `[ℕ]²`.
* `TauCeti.ReverseMathematics.Problem.rt`: Ramsey's theorem `RTⁿ_k` as a problem.
* `TauCeti.ReverseMathematics.Problem.srt2`: stable Ramsey's theorem `SRT²_k` as a problem.
* `TauCeti.ReverseMathematics.Problem.iphp`: the infinitary pigeonhole principle as a problem.
* `TauCeti.ReverseMathematics.Problem.rt1`: the unbounded-color singleton Ramsey theorem `RT¹` as a
  problem.

## Main results

* `TauCeti.ReverseMathematics.Problem.rt_isTotal`,
  `TauCeti.ReverseMathematics.Problem.srt2_isTotal`,
  `TauCeti.ReverseMathematics.Problem.iphp_isTotal`,
  `TauCeti.ReverseMathematics.Problem.rt1_isTotal`: all four problems are total.
* `TauCeti.ReverseMathematics.Problem.rt_one_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.iphp_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.rt1_unbounded_admitsComputableSolutions`: `RT¹_k`, `IPHP`,
  and `RT¹` admit computable solutions.
* `TauCeti.ReverseMathematics.rt_strongWeihrauchReducible_of_le`: `RTⁿ_j ≤_sW RTⁿ_k` for `j ≤ k`.
* `TauCeti.ReverseMathematics.srt2_strongWeihrauchReducible_of_le`: `SRT²_j ≤_sW SRT²_k` for
  `j ≤ k`.
* `TauCeti.ReverseMathematics.srt2_strongWeihrauchReducible_rt`: `SRT²_k ≤_sW RT²_k`.
* `TauCeti.ReverseMathematics.rt_one_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.iphp_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.rt1_unbounded_computableEquivalent_id`: `RT¹_k ≡_c Id` for `k ≥ 1`,
  `IPHP ≡_c Id`, and `RT¹ ≡_c Id`.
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

open TauCeti.SecondOrderArithmetic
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
    {a c : ℕ} (hc : Nat.pair a c ∈ C) : c < k := by
  obtain ⟨s', c', -, -, hc', heq⟩ := h.2.2 _ hc
  obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.1 heq
  exact hc'

/-- A coded `k`-coloring assigns at most one color to each tuple code. -/
theorem IsColoringSet.unique_color {n k : ℕ} {C : Set ℕ} (h : IsColoringSet n k C)
    {a c₁ c₂ : ℕ} (h₁ : Nat.pair a c₁ ∈ C) (h₂ : Nat.pair a c₂ ∈ C) : c₁ = c₂ := by
  obtain ⟨s, c', hs, hlen, hc', heq⟩ := h.2.2 _ h₁
  obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 heq
  exact (h.2.1 s hs hlen).unique ⟨hc', h₁⟩ ⟨h.lt_of_pair_mem h₂, h₂⟩

/-- Increasing the allowed color bound preserves `IsColoringSet`. -/
theorem IsColoringSet.mono {n j k : ℕ} {C : Set ℕ} (h : IsColoringSet n j C) (hjk : j ≤ k) :
    IsColoringSet n k C := by
  refine ⟨h.1, fun s hs hlen => ?_, fun x hx => ?_⟩
  · obtain ⟨c, ⟨hc, hmem⟩, -⟩ := h.2.1 s hs hlen
    exact ⟨c, ⟨hc.trans_le hjk, hmem⟩, fun c' ⟨_, hmem'⟩ => h.unique_color hmem' hmem⟩
  · obtain ⟨s, c, hs, hlen, hc, heq⟩ := h.2.2 x hx
    exact ⟨s, c, hs, hlen, hc.trans_le hjk, heq⟩

/-- The canonical coded coloring associated to a function `f : List ℕ → ℕ` on strictly increasing
lists of length `n`. -/
def encodeColoring (n : ℕ) (f : List ℕ → ℕ) : Set ℕ :=
  Encodable.encode '' Set.graphOn f {s | s.SortedLT ∧ s.length = n}

/-- Defining equation for `encodeColoring`. -/
theorem encodeColoring_def (n : ℕ) (f : List ℕ → ℕ) :
    encodeColoring n f = Encodable.encode '' Set.graphOn f {s | s.SortedLT ∧ s.length = n} :=
  (rfl)

/-- Membership characterization for `encodeColoring`. -/
theorem mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {x : ℕ} :
    x ∈ encodeColoring n f ↔
      ∃ s : List ℕ, s.SortedLT ∧ s.length = n ∧ x = Nat.pair (Encodable.encode s) (f s) := by
  simp only [encodeColoring, Set.graphOn, Set.image_image, Set.mem_image, Set.mem_ofPred_eq,
    Encodable.encode_prod_val, Encodable.encode_nat, eq_comm, and_assoc]

/-- Membership of a coded tuple–color pair in `encodeColoring n f`. Marked `simp↓` so that it
fires before `Encodable.encode_list_cons` unfolds literal lists. -/
@[simp↓]
theorem pair_encode_mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {s : List ℕ} {c : ℕ} :
    Nat.pair (Encodable.encode s) c ∈ encodeColoring n f ↔
      s.SortedLT ∧ s.length = n ∧ f s = c := by
  rw [← Encodable.encode_nat c, ← Encodable.encode_prod_val, encodeColoring,
    Encodable.encode_injective.mem_set_image, Set.mem_graphOn]
  simp [and_assoc]

/-- Two functions encode the same `n`-tuple coloring iff they agree on all strictly increasing
lists of length `n`. -/
@[simp]
theorem encodeColoring_inj {n : ℕ} {f g : List ℕ → ℕ} :
    encodeColoring n f = encodeColoring n g ↔
      ∀ s : List ℕ, s.SortedLT → s.length = n → f s = g s := by
  simp [encodeColoring, Set.image_eq_image Encodable.encode_injective, Set.EqOn]

/-- Two encoded singleton colorings whose underlying functions agree on all singletons `[n]` with
`n < M` have the same elements below `M`. -/
theorem mem_encodeColoring_one_iff_of_lt {f g : List ℕ → ℕ} {M : ℕ}
    (heq : ∀ n < M, f [n] = g [n]) {p : ℕ} (hp : p < M) :
    p ∈ encodeColoring 1 f ↔ p ∈ encodeColoring 1 g := by
  have key {f g : List ℕ → ℕ} (h : ∀ n < M, f [n] = g [n]) (hf : p ∈ encodeColoring 1 f) :
      p ∈ encodeColoring 1 g := by
    obtain ⟨s, hs, hlen, hps⟩ := mem_encodeColoring_iff.1 hf
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hn : n ≤ p :=
      calc
        n = Encodable.encode n := (Encodable.encode_nat n).symm
        _ ≤ Nat.pair (Encodable.encode n) (Encodable.encode ([] : List ℕ)) := Nat.left_le_pair _ _
        _ ≤ Encodable.encode [n] := by rw [Encodable.encode_list_cons]; exact Nat.le_succ _
        _ ≤ Nat.pair (Encodable.encode [n]) (f [n]) := Nat.left_le_pair _ _
        _ = p := hps.symm
    exact mem_encodeColoring_iff.2 ⟨[n], hs, hlen, by rw [hps, h n (hn.trans_lt hp)]⟩
  exact ⟨key heq, key fun n hn => (heq n hn).symm⟩

/-- A function `f : List ℕ → ℕ` encodes a valid `k`-coloring of `[ℕ]ⁿ` iff `1 ≤ n` and `f` takes
values below `k` on all strictly increasing `n`-tuples. -/
@[simp]
theorem isColoringSet_encodeColoring_iff {n k : ℕ} {f : List ℕ → ℕ} :
    IsColoringSet n k (encodeColoring n f) ↔
      1 ≤ n ∧ ∀ s : List ℕ, s.SortedLT → s.length = n → f s < k := by
  refine ⟨fun h => ⟨h.1, fun s hs hlen =>
      h.lt_of_pair_mem (pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, rfl⟩)⟩,
    fun ⟨hn, hf⟩ => ⟨hn, fun s hs hlen => ⟨f s, ⟨hf s hs hlen,
        pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, rfl⟩⟩,
      fun _ ⟨_, hc⟩ => (pair_encode_mem_encodeColoring_iff.1 hc).2.2.symm⟩,
      fun _ hx => let ⟨s, hs, hlen, heq⟩ := mem_encodeColoring_iff.1 hx
        ⟨s, f s, hs, hlen, hf s hs hlen, heq⟩⟩⟩

/-- A set `C` is a coded `k`-coloring of `[ℕ]ⁿ` if and only if `1 ≤ n` and `C` is the encoded
coloring of a function `f : List ℕ → ℕ` taking values below `k`. -/
theorem isColoringSet_iff_exists_encodeColoring {n k : ℕ} {C : Set ℕ} :
    IsColoringSet n k C ↔
      1 ≤ n ∧ ∃ f : List ℕ → ℕ, (∀ s : List ℕ, f s < k) ∧ encodeColoring n f = C := by
  constructor
  · intro h
    classical
    refine ⟨h.1, fun s => if hs : s.SortedLT ∧ s.length = n then
        (h.2.1 s hs.1 hs.2).exists.choose else 0,
      fun s => by
        by_cases hs : s.SortedLT ∧ s.length = n
        · simpa [hs] using (h.2.1 s hs.1 hs.2).exists.choose_spec.1
        · simpa [hs] using Nat.lt_of_lt_of_le Nat.zero_lt_one h.one_le_right,
      Set.ext fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨s, hs, hlen, rfl⟩ := mem_encodeColoring_iff.1 hx
      simpa [hs, hlen] using (h.2.1 s hs hlen).exists.choose_spec.2
    · intro hx
      obtain ⟨s, c, hs, hlen, -, rfl⟩ := h.2.2 x hx
      refine pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, ?_⟩
      simpa [hs, hlen] using h.unique_color (h.2.1 s hs hlen).exists.choose_spec.2 hx
  · rintro ⟨hn, f, hf, rfl⟩
    exact isColoringSet_encodeColoring_iff.2 ⟨hn, fun s _ _ => hf s⟩

/-- Every coded `k`-coloring of singletons has an infinite color class of some color `c < k`. -/
theorem IsColoringSet.exists_infinite_fiber {k : ℕ} {C : Set ℕ} (h : IsColoringSet 1 k C) :
    ∃ c < k, {x : ℕ | Nat.pair (Encodable.encode [x]) c ∈ C}.Infinite := by
  obtain ⟨-, f, hf, rfl⟩ := isColoringSet_iff_exists_encodeColoring.1 h
  obtain ⟨c, hc, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo
    (f := fun x : ℕ => f [x]) (T := Set.Iio k) (fun x _ => hf [x]) (Set.finite_lt_nat k)
  exact ⟨c, hc, by simpa [List.sortedLT_iff_pairwise] using hinf⟩

/-- An encoded coloring `encodeColoring n f` is Turing reducible to `Z` iff some `Z`-computable
function agrees with `f` on all strictly increasing lists of length `n`. -/
theorem turingReducible_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {Z : Set ℕ} :
    TuringReducible (encodeColoring n f).oracle Z.oracle ↔
      ∃ g : List ℕ → ℕ, ComputableIn {Z.oracle} g ∧
        ∀ s : List ℕ, s.SortedLT → s.length = n → g s = f s := by
  have hdomP : PrimrecPred fun s : List ℕ => s.SortedLT ∧ s.length = n :=
    (List.primrecPred_sortedLT Primrec.nat_lt).and
      (Primrec.eq.comp Primrec.list_length (Primrec.const n))
  constructor
  · intro h
    classical
    let P : List ℕ → ℕ → Prop := fun s c =>
      s.SortedLT ∧ s.length = n → Nat.pair (Encodable.encode s) c ∈ encodeColoring n f
    have hex : ∀ s : List ℕ, ∃ c : ℕ, P s c := fun s =>
      ⟨f s, fun ⟨hs, hlen⟩ => pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, rfl⟩⟩
    have hdom : ComputableIn {Z.oracle}
        (fun p : List ℕ × ℕ => decide (p.1.SortedLT ∧ p.1.length = n)) :=
      (hdomP.comp Primrec.fst).decide.computableIn
    have hmem : ComputableIn {Z.oracle}
        (fun p : List ℕ × ℕ => decide (Nat.pair (Encodable.encode p.1) p.2 ∈ encodeColoring n f)) :=
      ((Set.turingReducible_iff_computableIn_decide_mem (encodeColoring n f) Z.oracle).1 h).comp
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).computableIn
    have hP : ComputableIn₂ {Z.oracle} fun s c => decide (P s c) :=
      ((Primrec.or.comp (Primrec.not.comp Primrec.fst) Primrec.snd).computableIn.comp
        (hdom.pair hmem)).of_eq fun ⟨s, c⟩ => by
        by_cases h1 : s.SortedLT <;> by_cases h2 : s.length = n <;> simp [P, h1, h2]
    refine ⟨fun s => Nat.find (hex s), ComputableIn.find hP hex, fun s hs hlen => ?_⟩
    exact (pair_encode_mem_encodeColoring_iff.1 (Nat.find_spec (hex s) ⟨hs, hlen⟩)).2.2.symm
  · rintro ⟨g, hg, hgf⟩
    rw [← encodeColoring_inj.2 hgf, encodeColoring_def,
      ← ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible_image_encode]
    have hdom : ArithmeticalHierarchy.IsSigma Z 0
        fun p : List ℕ × ℕ => p.1.SortedLT ∧ p.1.length = n :=
      (ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2
        (hdomP.comp Primrec.fst).computablePred).of_empty
    have hval : ArithmeticalHierarchy.IsSigma Z 0 fun p : List ℕ × ℕ => g p.1 = p.2 :=
      ArithmeticalHierarchy.isSigma_zero_iff.2
        ⟨fun p => g p.1 == p.2,
          Primrec.beq.computableIn.comp ((hg.comp ComputableIn.fst).pair ComputableIn.snd),
          fun _ => beq_iff_eq⟩
    exact (hdom.and hval).of_eq fun ⟨s, d⟩ => by rw [Set.mem_graphOn, Set.mem_ofPred_eq]

/-- The canonical encoding of a `Z`-computable coloring function is Turing reducible to `Z`. -/
theorem turingReducible_encodeColoring {n : ℕ} {f : List ℕ → ℕ} {Z : Set ℕ}
    (hf : ComputableIn {Z.oracle} f) : TuringReducible (encodeColoring n f).oracle Z.oracle :=
  turingReducible_encodeColoring_iff.2 ⟨f, hf, fun _ _ _ => rfl⟩

/-- The canonical encoding of a computable coloring function is computable. -/
theorem computablePred_mem_encodeColoring {n : ℕ} {f : List ℕ → ℕ} (hf : Computable f) :
    ComputablePred (· ∈ encodeColoring n f) :=
  (Set.turingReducible_empty_iff _).1 (turingReducible_encodeColoring hf.computableIn)

/-- Every coded `k`-coloring `C` Turing reducible to `Z` is encoded by a `Z`-computable function
taking values strictly below `k`. -/
theorem IsColoringSet.exists_computableIn_encodeColoring {n k : ℕ} {C Z : Set ℕ}
    (h : IsColoringSet n k C) (hCZ : TuringReducible C.oracle Z.oracle) :
    ∃ f : List ℕ → ℕ, ComputableIn {Z.oracle} f ∧ (∀ s : List ℕ, f s < k) ∧
      encodeColoring n f = C := by
  obtain ⟨-, f, hf, rfl⟩ := isColoringSet_iff_exists_encodeColoring.1 h
  obtain ⟨g, hg, hgf⟩ := turingReducible_encodeColoring_iff.1 hCZ
  refine ⟨fun s => min (g s) (k - 1),
    (Primrec.nat_min.comp Primrec.id (Primrec.const (k - 1))).computableIn.comp hg,
    fun s => by dsimp only; have := h.one_le_right; omega,
    encodeColoring_inj.2 fun s hs hlen => ?_⟩
  rw [hgf s hs hlen]
  have := hf s
  omega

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

/-- For a coded `k`-coloring, any homogeneous color is automatically strictly less than `k`. -/
theorem IsColoringSet.isHomogeneousFor_iff {n k : ℕ} {H C : Set ℕ} (h : IsColoringSet n k C) :
    IsHomogeneousFor n H C ↔
      H.Infinite ∧ ∃ c < k, ∀ s : List ℕ,
        s.SortedLT → s.length = n → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C := by
  refine ⟨fun ⟨hinf, c, hc⟩ => ?_, fun ⟨hinf, c, _, hc⟩ => ⟨hinf, c, hc⟩⟩
  refine ⟨hinf, c, h.lt_of_pair_mem (hc ((List.range n).map (Nat.nth (· ∈ H))) ?_ ?_ ?_), hc⟩
  · exact ((Nat.nth_strictMono hinf).sortedLT_listMap).2 (List.sortedLT_range n)
  · simp
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.nth_mem_of_infinite hinf i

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

/-- Homogeneity for a coded coloring of pairs. -/
theorem isHomogeneousFor_two_iff {H C : Set ℕ} :
    IsHomogeneousFor 2 H C ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ x ∈ H, ∀ y ∈ H, x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C :=
  ⟨fun ⟨hinf, c, hc⟩ =>
      ⟨hinf, c, fun x hx y hy hxy =>
        hc [x, y] (by simp [List.sortedLT_iff_pairwise, hxy]) rfl (by simp [hx, hy])⟩,
    fun ⟨hinf, c, hc⟩ => ⟨hinf, c, fun s hs hlen hsH => by
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
      exact hc x (hsH x (by simp)) y (hsH y (by simp))
        (by simpa [List.sortedLT_iff_pairwise] using hs)⟩⟩

/-- Homogeneity of a set `H` for an encoded coloring `encodeColoring n f`. -/
@[simp]
theorem isHomogeneousFor_encodeColoring_iff {n : ℕ} {H : Set ℕ} {f : List ℕ → ℕ} :
    IsHomogeneousFor n H (encodeColoring n f) ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
        s.SortedLT → s.length = n → (∀ x ∈ s, x ∈ H) → f s = c := by
  constructor
  · rintro ⟨hinf, c, hc⟩
    exact ⟨hinf, c, fun s hs hlen hsH =>
      (pair_encode_mem_encodeColoring_iff.1 (hc s hs hlen hsH)).2.2⟩
  · rintro ⟨hinf, c, hc⟩
    exact ⟨hinf, c, fun s hs hlen hsH =>
      pair_encode_mem_encodeColoring_iff.2 ⟨hs, hlen, hc s hs hlen hsH⟩⟩

/-- Homogeneity of a set `H` for an encoded coloring of singletons. -/
theorem isHomogeneousFor_one_encodeColoring_iff {H : Set ℕ} {f : List ℕ → ℕ} :
    IsHomogeneousFor 1 H (encodeColoring 1 f) ↔ H.Infinite ∧ ∃ c : ℕ, ∀ x ∈ H, f [x] = c := by
  rw [isHomogeneousFor_one_iff]
  simp [List.sortedLT_iff_pairwise]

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

/-- Enlarging the color bound preserves `IsStableColoringSet`. -/
theorem IsStableColoringSet.mono {k₁ k₂ : ℕ} {C : Set ℕ} (hC : IsStableColoringSet k₁ C)
    (h : k₁ ≤ k₂) : IsStableColoringSet k₂ C :=
  ⟨hC.1.mono h, hC.2⟩

@[simp]
theorem not_isStableColoringSet_zero {C : Set ℕ} : ¬IsStableColoringSet 0 C :=
  fun h => not_isColoringSet_zero_right h.isColoringSet

/-- A function `f : List ℕ → ℕ` encodes a stable `k`-coloring of `[ℕ]²` iff `f [x, y] < k` for
all `x < y` and for each `x` the value `f [x, y]` is eventually constant for `y > x`. -/
@[simp]
theorem isStableColoringSet_encodeColoring_iff {k : ℕ} {f : List ℕ → ℕ} :
    IsStableColoringSet k (encodeColoring 2 f) ↔
      (∀ x y : ℕ, x < y → f [x, y] < k) ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → f [x, y] = c := by
  rw [IsStableColoringSet, isColoringSet_encodeColoring_iff]
  refine and_congr
    ⟨fun ⟨_, h⟩ x y hxy => h [x, y] (by simp [List.sortedLT_iff_pairwise, hxy]) rfl,
      fun h => ⟨by omega, fun s hs hlen => ?_⟩⟩
    (forall_congr' fun x => exists_congr fun s => exists_congr fun c =>
      forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun hxy => ?_)
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
    exact h x y (by simpa [List.sortedLT_iff_pairwise] using hs)
  · simp [List.sortedLT_iff_pairwise, hxy]

/-- A constant coded `k`-coloring of pairs is stable for any color `c < k`. -/
theorem isStableColoringSet_encodeColoring_const {k c : ℕ} (hc : c < k) :
    IsStableColoringSet k (encodeColoring 2 fun _ => c) :=
  isStableColoringSet_encodeColoring_iff.2 ⟨fun _ _ _ => hc, fun _ => ⟨0, c, fun _ _ _ => rfl⟩⟩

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

/-- `Problem.rt n k` has an instance iff `1 ≤ n` and `1 ≤ k`. -/
@[simp]
theorem instances_rt_nonempty_iff {n k : ℕ} :
    (rt n k).instances.Nonempty ↔ 1 ≤ n ∧ 1 ≤ k :=
  ⟨fun ⟨_, hC⟩ =>
    ⟨(mem_instances_rt.1 hC).one_le_left, (mem_instances_rt.1 hC).one_le_right⟩,
   fun ⟨hn, hk⟩ => ⟨encodeColoring n fun _ => 0,
    mem_instances_rt.2 (isColoringSet_encodeColoring_iff.2 ⟨hn, fun _ _ _ => hk⟩)⟩⟩

/-- Ramsey's theorem `RTⁿ_k` is total for all `n, k : ℕ`. -/
theorem rt_isTotal (n k : ℕ) : (rt n k).IsTotal := by
  refine isTotal_iff.2 fun C hC => ?_
  rw [mem_instances_rt] at hC
  obtain ⟨-, f, hf, rfl⟩ := isColoringSet_iff_exists_encodeColoring.1 hC
  obtain ⟨c, H, -, hH, hχ⟩ :=
    Set.infinite_univ.exists_infinite_monochromatic_subset_list n
      fun s => (⟨f s, hf s⟩ : Fin k)
  exact ⟨H, mem_solutions_rt.2 ⟨hC, isHomogeneousFor_encodeColoring_iff.2
    ⟨hH, c.val, fun s hs hlen hsH => congr_arg Fin.val (hχ s hs hlen hsH)⟩⟩⟩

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

/-- `Problem.srt2 k` has an instance iff `1 ≤ k`. -/
@[simp]
theorem instances_srt2_nonempty_iff {k : ℕ} :
    (srt2 k).instances.Nonempty ↔ 1 ≤ k :=
  ⟨fun ⟨_, hC⟩ => (mem_instances_srt2.1 hC).isColoringSet.one_le_right,
   fun hk => ⟨encodeColoring 2 fun _ => 0,
    mem_instances_srt2.2 (isStableColoringSet_encodeColoring_const hk)⟩⟩

/-- The **infinitary pigeonhole principle** `IPHP` as a problem: instances are graphs
`encodeNatPath f` of functions `f : ℕ → ℕ` with finite range (without fixing a bound as part of
the input), and solutions are singletons `{i}` whose fiber `f ⁻¹' {i}` is infinite. -/
def iphp : Problem :=
  of (encodeNatPath '' {f : ℕ → ℕ | (Set.range f).Finite})
    fun X => {Y | X ∈ encodeNatPath '' {f : ℕ → ℕ | ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ Y = {i}}}

/-- Unfolding characterization of the instances of `Problem.iphp`. -/
theorem mem_instances_iphp {X : Set ℕ} :
    X ∈ iphp.instances ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X := by
  simp [iphp]

/-- Unfolding characterization of the solutions of `Problem.iphp`. -/
theorem mem_solutions_iphp {X Y : Set ℕ} :
    Y ∈ iphp.solutions X ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X ∧
      ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ Y = {i} := by
  simp only [iphp, mem_solutions_of, Set.mem_ofPred_eq, ← Set.mem_inter_iff,
    ← Set.image_inter encodeNatPath_injective]
  simp [and_left_comm, and_comm]

@[simp]
theorem encodeNatPath_mem_instances_iphp {f : ℕ → ℕ} :
    encodeNatPath f ∈ iphp.instances ↔ (Set.range f).Finite := by
  simp [mem_instances_iphp]

/-- A coded function is an instance of `IPHP` iff its values are uniformly bounded. -/
theorem encodeNatPath_mem_instances_iphp_iff_bounded {f : ℕ → ℕ} :
    encodeNatPath f ∈ iphp.instances ↔ ∃ k : ℕ, ∀ n : ℕ, f n < k := by
  rw [encodeNatPath_mem_instances_iphp, Set.finite_iff_bddAbove, bddAbove_def]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b + 1, fun n => Nat.lt_succ_of_le (hb (f n) ⟨n, rfl⟩)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rintro _ ⟨n, rfl⟩; exact (hk n).le⟩

@[simp]
theorem singleton_mem_solutions_iphp {f : ℕ → ℕ} {i : ℕ} :
    {i} ∈ iphp.solutions (encodeNatPath f) ↔ (Set.range f).Finite ∧ (f ⁻¹' {i}).Infinite := by
  simp [mem_solutions_iphp]

/-- `Problem.iphp` has an instance (the constant-`0` function). -/
theorem instances_iphp_nonempty : iphp.instances.Nonempty :=
  ⟨encodeNatPath fun _ => 0, encodeNatPath_mem_instances_iphp.2 (by simp)⟩

/-- The infinitary pigeonhole principle `IPHP` is total. -/
theorem iphp_isTotal : iphp.IsTotal := by
  refine isTotal_iff.2 fun X hX => ?_
  obtain ⟨f, hf, rfl⟩ := mem_instances_iphp.1 hX
  obtain ⟨i, -, hi⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo
    (Set.mapsTo_range f Set.univ) hf
  exact ⟨{i}, singleton_mem_solutions_iphp.2 ⟨hf, hi.mono fun _ hx => And.right hx⟩⟩

/-- **Unbounded-color singleton Ramsey's theorem** `RT¹` as a problem: instances are graphs
`encodeNatPath f` of functions `f : ℕ → ℕ` with finite range (without fixing a bound as part of
the input), and solutions are infinite sets on which `f` is constant. -/
def rt1 : Problem :=
  of (encodeNatPath '' {f : ℕ → ℕ | (Set.range f).Finite})
    fun X => {H | X ∈ encodeNatPath '' {f : ℕ → ℕ | H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c}}

/-- Unfolding characterization of the instances of `Problem.rt1`. -/
theorem mem_instances_rt1 {X : Set ℕ} :
    X ∈ rt1.instances ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X := by
  simp [rt1]

/-- Unfolding characterization of the solutions of `Problem.rt1`. -/
theorem mem_solutions_rt1 {X H : Set ℕ} :
    H ∈ rt1.solutions X ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X ∧
      H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c := by
  simp only [rt1, mem_solutions_of, Set.mem_ofPred_eq, ← Set.mem_inter_iff,
    ← Set.image_inter encodeNatPath_injective]
  simp [and_left_comm, and_comm]

@[simp]
theorem encodeNatPath_mem_instances_rt1 {f : ℕ → ℕ} :
    encodeNatPath f ∈ rt1.instances ↔ (Set.range f).Finite := by
  simp [mem_instances_rt1]

@[simp]
theorem mem_solutions_rt1_encodeNatPath {f : ℕ → ℕ} {H : Set ℕ} :
    H ∈ rt1.solutions (encodeNatPath f) ↔
      (Set.range f).Finite ∧ H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c := by
  simp [mem_solutions_rt1]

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
    C.oracle_preimage_turingReducible
      (Primrec₂.natPair.comp
        (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
        (Primrec.const c)).to_comp
  exact ⟨H₀, mem_solutions_rt.2 ⟨mem_instances_rt.1 hC,
    isHomogeneousFor_one_iff.2 ⟨hinf.mono hsub, c, fun _ hx => hx⟩⟩, hcomp⟩

/-- `IPHP` admits computable solutions: every singleton `{i}` is computable. -/
theorem iphp_admitsComputableSolutions : iphp.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨Y, hY⟩ := isTotal_iff.1 iphp_isTotal X hX
  obtain ⟨-, -, -, i, -, rfl⟩ := mem_solutions_iphp.1 hY
  exact ⟨{i}, hY, (Set.finite_singleton i).computablePred.oracle_turingReducible X.oracle⟩

/-- `RT¹` admits computable solutions: each fiber of a function is computable from its graph. -/
theorem rt1_unbounded_admitsComputableSolutions : rt1.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨f, hf, rfl⟩ := mem_instances_rt1.1 hX
  obtain ⟨c, -, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo
    (Set.mapsTo_range f Set.univ) hf
  have hpre : (fun n : ℕ => Nat.pair n c) ⁻¹' encodeNatPath f = {n ∈ Set.univ | f n = c} :=
    Set.ext fun n => by simp [pair_mem_encodeNatPath_iff]
  exact ⟨{n ∈ Set.univ | f n = c},
    mem_solutions_rt1_encodeNatPath.2 ⟨hf, hinf, c, fun _ h => h.2⟩,
    hpre ▸ (encodeNatPath f).oracle_preimage_turingReducible
      (Primrec₂.natPair.comp Primrec.id (Primrec.const c)).to_comp⟩

/-- Unbounded-color singleton Ramsey's theorem `RT¹` is total. -/
theorem rt1_isTotal : rt1.IsTotal :=
  rt1_unbounded_admitsComputableSolutions.isTotal

end Problem

/-! ### Reductions and equivalences -/

/-- Increasing the number of colors yields a strong Weihrauch reduction `RTⁿ_j ≤_sW RTⁿ_k`. -/
theorem rt_strongWeihrauchReducible_of_le {n j k : ℕ} (hjk : j ≤ k) :
    Problem.rt n j ≤_sW Problem.rt n k :=
  Problem.of_strongWeihrauchReducible_of_subset fun _ hC => hC.mono hjk

/-- Stable Ramsey's theorem `SRT²_k` strongly Weihrauch-reduces to `RT²_k`. -/
theorem srt2_strongWeihrauchReducible_rt (k : ℕ) : Problem.srt2 k ≤_sW Problem.rt 2 k :=
  strongWeihrauchReducible_of_subset
    (fun _ hC => Problem.mem_instances_rt.2 (Problem.mem_instances_srt2.1 hC).isColoringSet)
    fun _ hC _ hH =>
      Problem.mem_solutions_srt2.2
        ⟨Problem.mem_instances_srt2.1 hC, (Problem.mem_solutions_rt.1 hH).2⟩

/-- Increasing the color bound yields a strong Weihrauch reduction
`SRT²_{k₁} ≤_sW SRT²_{k₂}`. -/
theorem srt2_strongWeihrauchReducible_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Problem.srt2 k₁ ≤_sW Problem.srt2 k₂ :=
  strongWeihrauchReducible_of_subset
    (fun _ hC => Problem.mem_instances_srt2.2 ((Problem.mem_instances_srt2.1 hC).mono h))
    fun _ hC _ hH =>
      Problem.mem_solutions_srt2.2
        ⟨Problem.mem_instances_srt2.1 hC, (Problem.mem_solutions_srt2.1 hH).2⟩

/-- Stable Ramsey's theorem `SRT²_k` is total for all `k : ℕ`. -/
theorem Problem.srt2_isTotal (k : ℕ) : (Problem.srt2 k).IsTotal :=
  (srt2_strongWeihrauchReducible_rt k).weihrauchReducible.computableReducible
    |>.omegaModelReducible.isTotal (Problem.rt_isTotal 2 k)

/-- For every `k ≥ 1`, `RT¹_k` is computably equivalent to `Problem.id`. -/
theorem rt_one_computableEquivalent_id {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1
      (Problem.rt_one_admitsComputableSolutions k),
    id_computableReducible_iff.2
      ⟨encodeColoring 1 fun _ => 0,
        Problem.mem_instances_rt.2 (isColoringSet_encodeColoring_iff.2 ⟨le_rfl, fun _ _ _ => hk⟩),
        computablePred_mem_encodeColoring (Computable.const 0)⟩⟩

/-- `IPHP` is computably equivalent to `Problem.id`. -/
theorem iphp_computableEquivalent_id : Problem.iphp ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1 Problem.iphp_admitsComputableSolutions,
    id_computableReducible_iff.2
      ⟨encodeNatPath fun _ => 0,
        Problem.encodeNatPath_mem_instances_iphp.2 (by simp),
        by
          rw [encodeNatPath_def, ← Nat.pairColumn_eq_range_pair]
          exact Nat.computablePred_mem_pairColumn 0⟩⟩

/-- Unbounded-color singleton Ramsey's theorem `RT¹` is computably equivalent to `Problem.id`. -/
theorem rt1_unbounded_computableEquivalent_id : Problem.rt1 ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1
      Problem.rt1_unbounded_admitsComputableSolutions,
    id_computableReducible_iff.2
      ⟨encodeNatPath fun _ => 0,
        Problem.encodeNatPath_mem_instances_rt1.2 (by simp),
        by
          rw [encodeNatPath_def, ← Nat.pairColumn_eq_range_pair]
          exact Nat.computablePred_mem_pairColumn 0⟩⟩

/-- `RT¹_k` is computably reducible to `RT¹_j` for all `k : ℕ` and `j ≥ 1`. -/
theorem rt_one_computableReducible {j k : ℕ} (hj : 1 ≤ j) : Problem.rt 1 k ≤_c Problem.rt 1 j :=
  (admitsComputableSolutions_iff_computableReducible_id.1
    (Problem.rt_one_admitsComputableSolutions k)).trans (rt_one_computableEquivalent_id hj).2

/-- For every `k ≥ 1`, `RT¹_k` is computably equivalent to `IPHP`. -/
theorem rt_one_computableEquivalent_iphp {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.iphp :=
  AntisymmRel.trans (rt_one_computableEquivalent_id hk) iphp_computableEquivalent_id.symm

end TauCeti.ReverseMathematics
