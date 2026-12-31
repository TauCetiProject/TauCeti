/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import TauCeti.Combinatorics.Ramsey.Infinite
import TauCeti.Data.Set.Infinite

/-!
# Ramsey and pigeonhole problems

This file defines the canonical instance–solution problems for Ramsey's theorem and the
infinitary pigeonhole principle on `ℕ`, proves their totality, and establishes their basic
computable and strong Weihrauch reductions.

* `Problem.rt n k` (`RT^n_k`): instances canonically code `k`-colorings of strictly increasing
  `n`-tuples of natural numbers via `Nat.pair (Encodable.encode s) c`, and solutions are infinite
  homogeneous sets (`IsHomogeneousFor n H C`).
* `Problem.srt2 k` (`SRT²_k`): the restriction of `Problem.rt 2 k` to stable colorings, for which
  `lim_{y → ∞} c(x, y)` exists for every `x` (`IsStableColoringSet k C`).
* `Problem.iphp` (`IPHP`): instances are graphs `encodeNatPath f` of bounded-range functions
  `f : ℕ → ℕ` (without fixing the bound as part of the input), and solutions are singletons `{i}`
  with infinite fiber `f⁻¹ {i}`.
* `Problem.rt1` (`RT¹`): the unbounded-color singleton Ramsey problem, sharing instances with
  `Problem.iphp` and returning infinite subsets of a single fiber `{n | f n = c}`.

`Problem.rt n k` has no instances when `n = 0` or `k = 0`, and `Problem.srt2 k` has no instances
when `k = 0`, so both are vacuously total in those degenerate cases. For all `n, k`, totality
follows from the infinite Ramsey theorem (`Set.Infinite.exists_infinite_monochromatic_subset_list`)
and the infinite pigeonhole principle (`Set.Infinite.exists_infinite_fiber_of_mapsTo`). All three
singleton problems (`Problem.rt 1 k`, `Problem.iphp`, `Problem.rt1`) admit computable solutions
and are computably equivalent to `Problem.id` (for `k ≥ 1`).

## Main definitions

* `TauCeti.ReverseMathematics.IsIncreasingTuple`: strictly increasing `n`-tuples represented as
  lists of natural numbers.
* `TauCeti.ReverseMathematics.IsColoringSet`: canonical set encodings of `k`-colorings of
  `[ℕ]^n`.
* `TauCeti.ReverseMathematics.encodeColoring`: the canonical set encoding of a coloring function
  `List ℕ → ℕ` on increasing `n`-tuples.
* `TauCeti.ReverseMathematics.IsHomogeneousFor`: infinite homogeneous sets for a coded `n`-tuple
  coloring.
* `TauCeti.ReverseMathematics.IsStableColoringSet`: stable `k`-colorings of pairs.
* `TauCeti.ReverseMathematics.Problem.rt`, `TauCeti.ReverseMathematics.Problem.srt2`,
  `TauCeti.ReverseMathematics.Problem.iphp`, `TauCeti.ReverseMathematics.Problem.rt1`: the
  Ramsey, stable Ramsey for pairs, infinitary pigeonhole, and unbounded-color singleton Ramsey
  problems.

## Main results

* `TauCeti.ReverseMathematics.turingReducible_encodeColoring_iff`: characterization of relative
  computability of `encodeColoring`.
* `TauCeti.ReverseMathematics.Problem.rt_isTotal`,
  `TauCeti.ReverseMathematics.Problem.srt2_isTotal`,
  `TauCeti.ReverseMathematics.Problem.iphp_isTotal`,
  `TauCeti.ReverseMathematics.Problem.rt1_isTotal`: all four problems are total.
* `TauCeti.ReverseMathematics.Problem.rt1_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.iphp_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.rt1_unbounded_admitsComputableSolutions`: the singleton
  problems admit computable solutions.
* `TauCeti.ReverseMathematics.rt_strongWeihrauchReducible_of_le`,
  `TauCeti.ReverseMathematics.srt2_strongWeihrauchReducible_rt`: monotonicity in the color count
  and inclusion of `SRT²_k` in `RT²_k`.
* `TauCeti.ReverseMathematics.rt1_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.iphp_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.rt1_unbounded_computableEquivalent_id`,
  `TauCeti.ReverseMathematics.rt1_computableReducible`,
  `TauCeti.ReverseMathematics.rt1_computableEquivalent_iphp`: computable equivalences among
  `RT¹_k`, `IPHP`, and `Id`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Sections 3.1, 3.2, 4.2, 8.1, and 8.4.
-/

public section

namespace TauCeti.ReverseMathematics

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

/-! ### Increasing tuples and coded colorings -/

/-- A list `s : List ℕ` is a **strictly increasing `n`-tuple** when it has length `n` and is
strictly increasing. -/
def IsIncreasingTuple (n : ℕ) (s : List ℕ) : Prop :=
  s.length = n ∧ s.Pairwise (· < ·)

/-- Unfolding characterization of `IsIncreasingTuple`. -/
theorem isIncreasingTuple_iff {n : ℕ} {s : List ℕ} :
    IsIncreasingTuple n s ↔ s.length = n ∧ s.Pairwise (· < ·) :=
  Iff.rfl

/-- Characterization of `IsIncreasingTuple` using `List.SortedLT`. -/
theorem isIncreasingTuple_iff_sortedLT {n : ℕ} {s : List ℕ} :
    IsIncreasingTuple n s ↔ s.length = n ∧ s.SortedLT := by
  rw [isIncreasingTuple_iff, List.sortedLT_iff_pairwise]

/-- A list is a strictly increasing `1`-tuple exactly when it is a singleton. -/
@[simp]
theorem isIncreasingTuple_one_iff {s : List ℕ} :
    IsIncreasingTuple 1 s ↔ ∃ a : ℕ, s = [a] := by
  cases s with
  | nil => simp [IsIncreasingTuple]
  | cons a t =>
    cases t with
    | nil => simp [IsIncreasingTuple]
    | cons b u => simp [IsIncreasingTuple]

/-- Every singleton list is a strictly increasing `1`-tuple. -/
theorem isIncreasingTuple_singleton (a : ℕ) : IsIncreasingTuple 1 [a] := by
  simp

/-- A two-element list `[a, b]` is a strictly increasing `2`-tuple iff `a < b`. -/
@[simp]
theorem isIncreasingTuple_pair {a b : ℕ} : IsIncreasingTuple 2 [a, b] ↔ a < b := by
  simp [IsIncreasingTuple]

/-- `C : Set ℕ` canonically codes a **`k`-coloring of `[ℕ]^n`** via pairs
`Nat.pair (Encodable.encode s) c`, with `n ≥ 1`, `k ≥ 1`, each strictly increasing `n`-tuple
assigned a unique color `< k`, and no extraneous elements. -/
def IsColoringSet (n k : ℕ) (C : Set ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧
    (∀ s : List ℕ, IsIncreasingTuple n s →
      ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
    (∀ x ∈ C, ∃ c : ℕ, ∃ l : List ℕ,
      IsIncreasingTuple n l ∧ c < k ∧ x = Nat.pair (Encodable.encode l) c)

/-- Unfolding characterization of `IsColoringSet`. -/
theorem isColoringSet_iff {n k : ℕ} {C : Set ℕ} :
    IsColoringSet n k C ↔
      1 ≤ n ∧ 1 ≤ k ∧
        (∀ s : List ℕ, IsIncreasingTuple n s →
          ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
        (∀ x ∈ C, ∃ c : ℕ, ∃ l : List ℕ,
          IsIncreasingTuple n l ∧ c < k ∧ x = Nat.pair (Encodable.encode l) c) :=
  Iff.rfl

/-- A coded coloring of `[ℕ]^n` has exponent `n ≥ 1`. -/
theorem IsColoringSet.one_le_left {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C) : 1 ≤ n :=
  hC.1

/-- A coded `k`-coloring has `k ≥ 1`. -/
theorem IsColoringSet.one_le_right {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C) : 1 ≤ k :=
  hC.2.1

/-- Every pair encoding a color of an increasing `n`-tuple in a `k`-coloring has color `< k`. -/
theorem IsColoringSet.lt_of_pair_mem {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C)
    {s : List ℕ} {c : ℕ} (hmem : Nat.pair (Encodable.encode s) c ∈ C) : c < k := by
  obtain ⟨c', l, -, hc', heq⟩ := hC.2.2.2 _ hmem
  have : c = c' := by simpa using congrArg (fun p => p.unpair.2) heq
  rwa [this]

/-- Each increasing `n`-tuple receives at most one color in a coded coloring. -/
theorem IsColoringSet.color_eq {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C)
    {s : List ℕ} {c₁ c₂ : ℕ}
    (h₁ : Nat.pair (Encodable.encode s) c₁ ∈ C) (h₂ : Nat.pair (Encodable.encode s) c₂ ∈ C) :
    c₁ = c₂ := by
  obtain ⟨c', l, hl, -, heq⟩ := hC.2.2.2 _ h₁
  have hpair := Nat.pair_eq_pair.1 heq
  obtain rfl := Encodable.encode_injective hpair.1
  obtain ⟨c, -, huniq⟩ := hC.2.2.1 s hl
  exact (huniq c₁ ⟨hC.lt_of_pair_mem h₁, h₁⟩).trans (huniq c₂ ⟨hC.lt_of_pair_mem h₂, h₂⟩).symm

/-- Increasing the allowed color bound preserves `IsColoringSet`. -/
theorem IsColoringSet.mono {n j k : ℕ} {C : Set ℕ} (hC : IsColoringSet n j C) (hjk : j ≤ k) :
    IsColoringSet n k C := by
  refine ⟨hC.1, hC.2.1.trans hjk, fun s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨c, ⟨hc, hmem⟩, -⟩ := hC.2.2.1 s hs
    exact ⟨c, ⟨hc.trans_le hjk, hmem⟩, fun c' ⟨_, hmem'⟩ => hC.color_eq hmem' hmem⟩
  · obtain ⟨c, l, hl, hc, heq⟩ := hC.2.2.2 x hx
    exact ⟨c, l, hl, hc.trans_le hjk, heq⟩

/-- The canonical set encoding of a coloring function `f : List ℕ → ℕ` on strictly increasing
`n`-tuples. -/
def encodeColoring (n : ℕ) (f : List ℕ → ℕ) : Set ℕ :=
  {x | ∃ s : List ℕ, IsIncreasingTuple n s ∧ x = Nat.pair (Encodable.encode s) (f s)}

/-- Defining equality of `encodeColoring`. -/
theorem encodeColoring_def (n : ℕ) (f : List ℕ → ℕ) :
    encodeColoring n f =
      {x | ∃ s : List ℕ, IsIncreasingTuple n s ∧ x = Nat.pair (Encodable.encode s) (f s)} :=
  (rfl)

/-- Membership characterization of `encodeColoring`. -/
theorem mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {x : ℕ} :
    x ∈ encodeColoring n f ↔
      ∃ s : List ℕ, IsIncreasingTuple n s ∧ x = Nat.pair (Encodable.encode s) (f s) :=
  Iff.rfl

/-- The pair `(encode s, c)` belongs to `encodeColoring n f` exactly when `s` is a strictly
increasing `n`-tuple and `c = f s`. -/
@[simp]
theorem pair_encode_mem_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {s : List ℕ} {c : ℕ} :
    Nat.pair (Encodable.encode s) c ∈ encodeColoring n f ↔ IsIncreasingTuple n s ∧ c = f s := by
  constructor
  · rintro ⟨t, ht, heq⟩
    have hpair := Nat.pair_eq_pair.1 heq
    obtain rfl := Encodable.encode_injective hpair.1
    exact ⟨ht, hpair.2⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- Two canonical encodings agree exactly when the underlying coloring functions agree on all
strictly increasing `n`-tuples. -/
theorem encodeColoring_eq_iff {n : ℕ} {f g : List ℕ → ℕ} :
    encodeColoring n f = encodeColoring n g ↔
      ∀ s : List ℕ, IsIncreasingTuple n s → f s = g s := by
  constructor
  · intro h s hs
    have hmem : Nat.pair (Encodable.encode s) (f s) ∈ encodeColoring n g := by
      rw [← h, pair_encode_mem_encodeColoring_iff]; exact ⟨hs, rfl⟩
    exact (pair_encode_mem_encodeColoring_iff.1 hmem).2
  · intro h
    ext x
    simp only [mem_encodeColoring_iff]
    exact exists_congr fun s => and_congr_right fun hs => by rw [h s hs]

/-- The canonical encoding `encodeColoring n f` is Turing reducible to `X` if and only if its
restricted graph `{(s, c) | IsIncreasingTuple n s ∧ c = f s}` is `Σ⁰₀(X)` (decidable relative
to `X`). -/
theorem turingReducible_encodeColoring_iff {n : ℕ} {f : List ℕ → ℕ} {X : Set ℕ} :
    TuringReducible (encodeColoring n f).oracle X.oracle ↔
      ArithmeticalHierarchy.IsSigma X 0 fun p : List ℕ × ℕ =>
        IsIncreasingTuple n p.1 ∧ p.2 = f p.1 := by
  have heq : encodeColoring n f =
      Encodable.encode '' {p : List ℕ × ℕ | IsIncreasingTuple n p.1 ∧ p.2 = f p.1} := by
    ext x
    simp only [mem_encodeColoring_iff, Set.mem_image, Set.mem_ofPred_eq,
      Encodable.encode_prod_val, Encodable.encode_nat, Prod.exists]
    exact ⟨fun ⟨s, hs, hx⟩ => ⟨s, f s, ⟨hs, rfl⟩, hx.symm⟩,
      fun ⟨s, c, ⟨hs, hc⟩, hx⟩ => ⟨s, hs, hx.symm.trans (by rw [hc])⟩⟩
  rw [heq]
  exact ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible_image_encode.symm

/-- Two canonically encoded singleton colorings whose underlying functions agree on all
singletons `[n]` with `n < M` agree on all encoded pairs `< M`. -/
theorem mem_encodeColoring_one_iff_of_lt {f g : List ℕ → ℕ} {M : ℕ}
    (heq : ∀ n < M, f [n] = g [n]) {p : ℕ} (hp : p < M) :
    p ∈ encodeColoring 1 f ↔ p ∈ encodeColoring 1 g := by
  have hbound : ∀ n ≥ M, ∀ col : ℕ, M ≤ Nat.pair (Encodable.encode [n]) col := fun n hn col =>
    calc
      M ≤ n := hn
      _ = Encodable.encode n := (Encodable.encode_nat n).symm
      _ ≤ Nat.pair (Encodable.encode n) (Encodable.encode ([] : List ℕ)) := Nat.left_le_pair _ _
      _ ≤ Encodable.encode [n] := by rw [Encodable.encode_list_cons]; exact Nat.le_succ _
      _ ≤ Nat.pair (Encodable.encode [n]) col := Nat.left_le_pair _ _
  simp only [mem_encodeColoring_iff, isIncreasingTuple_one_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    have hn : n < M := by
      by_contra hge
      exact (hbound n (Nat.le_of_not_lt hge) (f [n])).not_gt hp
    exact ⟨[n], ⟨n, rfl⟩, by rw [heq n hn]⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    have hn : n < M := by
      by_contra hge
      exact (hbound n (Nat.le_of_not_lt hge) (g [n])).not_gt hp
    exact ⟨[n], ⟨n, rfl⟩, by rw [heq n hn]⟩

/-- A canonically encoded coloring `encodeColoring n f` codes a valid `k`-coloring of `[ℕ]^n`
iff `n ≥ 1` and `f` assigns colors `< k` to every strictly increasing `n`-tuple. -/
@[simp]
theorem isColoringSet_encodeColoring_iff {n k : ℕ} {f : List ℕ → ℕ} :
    IsColoringSet n k (encodeColoring n f) ↔
      1 ≤ n ∧ ∀ s : List ℕ, IsIncreasingTuple n s → f s < k := by
  refine ⟨fun hC => ⟨hC.1, fun s hs =>
    hC.lt_of_pair_mem (pair_encode_mem_encodeColoring_iff.2 ⟨hs, rfl⟩)⟩, fun ⟨hn, hf⟩ => ?_⟩
  have hk : 1 ≤ k := by
    have := hf (List.range n) ⟨List.length_range, List.pairwise_lt_range⟩
    omega
  refine ⟨hn, hk, fun s hs =>
    ⟨f s, ⟨hf s hs, by simp [hs]⟩, fun c ⟨_, hc⟩ => by simpa [hs] using hc⟩,
    fun x ⟨s, hs, hx⟩ => ⟨f s, s, hs, hf s hs, hx⟩⟩

/-- Every coded `k`-coloring of `[ℕ]^n` is the canonical encoding of a function taking values `< k`
on increasing `n`-tuples. -/
theorem IsColoringSet.exists_eq_encodeColoring {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C) :
    ∃ f : List ℕ → ℕ, (∀ s : List ℕ, IsIncreasingTuple n s → f s < k) ∧
      C = encodeColoring n f := by
  classical
  have hcol : ∀ s : List ℕ, IsIncreasingTuple n s →
      ∃ c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C :=
    fun s hs => (hC.2.2.1 s hs).exists
  let f : List ℕ → ℕ := fun s => if hs : IsIncreasingTuple n s then (hcol s hs).choose else 0
  refine ⟨f, fun s hs => ?_, Set.ext fun x => ?_⟩
  · simpa [f, hs] using (hcol s hs).choose_spec.1
  · constructor
    · intro hx
      obtain ⟨c, s, hs, -, rfl⟩ := hC.2.2.2 x hx
      refine ⟨s, hs, ?_⟩
      have hspec := (hcol s hs).choose_spec.2
      rw [hC.color_eq hx hspec]
      simp [f, hs]
    · rintro ⟨s, hs, rfl⟩
      simpa [f, hs] using (hcol s hs).choose_spec.2

/-- Every coded singleton `k`-coloring has an infinite monochromatic fiber of some color
`c < k`. -/
theorem IsColoringSet.exists_infinite_fiber {k : ℕ} {C : Set ℕ} (hC : IsColoringSet 1 k C) :
    ∃ c < k, {x : ℕ | Nat.pair (Encodable.encode [x]) c ∈ C}.Infinite := by
  obtain ⟨f, hf, rfl⟩ := hC.exists_eq_encodeColoring
  obtain ⟨c, hc, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo
    (f := fun x : ℕ => f [x]) (T := Set.Iio k)
    (fun x _ => hf [x] (isIncreasingTuple_singleton x)) (Set.finite_lt_nat k)
  refine ⟨c, hc, ?_⟩
  have heq : {x : ℕ | Nat.pair (Encodable.encode [x]) c ∈ encodeColoring 1 f} =
      {x ∈ Set.univ | f [x] = c} :=
    Set.ext fun x => by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and,
        pair_encode_mem_encodeColoring_iff, isIncreasingTuple_singleton, eq_comm]
  exact heq ▸ hinf

/-- `H` is an **infinite homogeneous set** for the coded `n`-tuple coloring `C` when `H` is infinite
and some color `c` is assigned by `C` to every strictly increasing `n`-tuple with entries in `H`. -/
def IsHomogeneousFor (n : ℕ) (H C : Set ℕ) : Prop :=
  H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
    IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C

/-- Unfolding characterization of `IsHomogeneousFor`. -/
theorem isHomogeneousFor_iff {n : ℕ} {H C : Set ℕ} :
    IsHomogeneousFor n H C ↔ H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
      IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C :=
  Iff.rfl

/-- Every homogeneous set is infinite. -/
theorem IsHomogeneousFor.infinite {n : ℕ} {H C : Set ℕ} (h : IsHomogeneousFor n H C) :
    H.Infinite :=
  h.1

/-- Characterization of homogeneity for singleton colorings (`n = 1`). -/
theorem isHomogeneousFor_one_iff {H C : Set ℕ} :
    IsHomogeneousFor 1 H C ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ x ∈ H, Nat.pair (Encodable.encode [x]) c ∈ C := by
  constructor
  · rintro ⟨hinf, c, hc⟩
    exact ⟨hinf, c, fun x hx => hc [x] (isIncreasingTuple_singleton x) (by simpa using hx)⟩
  · rintro ⟨hinf, c, hc⟩
    refine ⟨hinf, c, fun s hs hmem => ?_⟩
    obtain ⟨x, rfl⟩ := isIncreasingTuple_one_iff.1 hs
    exact hc x (hmem x (by simp))

/-- Characterization of homogeneity for a canonically encoded `n`-tuple coloring. -/
@[simp]
theorem isHomogeneousFor_encodeColoring_iff {n : ℕ} {H : Set ℕ} {f : List ℕ → ℕ} :
    IsHomogeneousFor n H (encodeColoring n f) ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
        IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → f s = c := by
  simp only [isHomogeneousFor_iff, pair_encode_mem_encodeColoring_iff]
  exact and_congr_right fun _ => exists_congr fun c =>
    forall_congr' fun s => forall_congr' fun hs => forall_congr' fun _ => by simp [hs, eq_comm]

/-- Characterization of homogeneity for a canonically encoded singleton coloring. -/
theorem isHomogeneousFor_one_encodeColoring_iff {H : Set ℕ} {g : List ℕ → ℕ} :
    IsHomogeneousFor 1 H (encodeColoring 1 g) ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ x ∈ H, g [x] = c := by
  simp

/-- `C : Set ℕ` codes a **stable `k`-coloring of `[ℕ]^2`**: it is a `k`-coloring of pairs and
for every `x` the color `c(x, y)` stabilizes for sufficiently large `y`. -/
def IsStableColoringSet (k : ℕ) (C : Set ℕ) : Prop :=
  IsColoringSet 2 k C ∧
    ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C

/-- Unfolding characterization of `IsStableColoringSet`. -/
theorem isStableColoringSet_iff {k : ℕ} {C : Set ℕ} :
    IsStableColoringSet k C ↔
      IsColoringSet 2 k C ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C :=
  Iff.rfl

/-- Every stable `k`-coloring of pairs is a `k`-coloring of pairs. -/
theorem IsStableColoringSet.isColoringSet {k : ℕ} {C : Set ℕ} (h : IsStableColoringSet k C) :
    IsColoringSet 2 k C :=
  h.1

/-- Characterization of stability for a canonically encoded pair coloring. -/
@[simp]
theorem isStableColoringSet_encodeColoring_iff {k : ℕ} {f : List ℕ → ℕ} :
    IsStableColoringSet k (encodeColoring 2 f) ↔
      (∀ x y : ℕ, x < y → f [x, y] < k) ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → f [x, y] = c := by
  simp only [isStableColoringSet_iff, isColoringSet_encodeColoring_iff, Nat.one_le_ofNat,
    true_and, pair_encode_mem_encodeColoring_iff, isIncreasingTuple_pair]
  refine and_congr ?_ (forall_congr' fun x => exists_congr fun s => exists_congr fun c =>
    forall_congr' fun y => forall_congr' fun _ => forall_congr' fun hxy => by
      simp [hxy, eq_comm])
  constructor
  · intro hf x y hxy
    exact hf [x, y] (isIncreasingTuple_pair.2 hxy)
  · intro hf s hs
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
    · simp [IsIncreasingTuple] at hs
    · simp [IsIncreasingTuple] at hs
    · exact hf x y (isIncreasingTuple_pair.1 hs)
    · simp [IsIncreasingTuple] at hs

/-! ### Benchmark problems -/

namespace Problem

/-- **Ramsey's theorem** `RT^n_k` as an instance–solution problem: instances are coded
`k`-colorings of `[ℕ]^n`, and solutions are infinite homogeneous sets. When `n = 0` or `k = 0`,
there are no instances so totality holds vacuously. -/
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

/-- Ramsey's theorem `RT^n_k` is total for all `n, k : ℕ`. -/
theorem rt_isTotal (n k : ℕ) : (rt n k).IsTotal := by
  classical
  refine isTotal_iff.2 fun C hC => ?_
  rw [mem_instances_rt] at hC
  have hk : 0 < k := by have := hC.one_le_right; omega
  obtain ⟨f, hf, rfl⟩ := hC.exists_eq_encodeColoring
  let χ : List ℕ → Fin k := fun s =>
    if hs : IsIncreasingTuple n s then ⟨f s, hf s hs⟩ else ⟨0, hk⟩
  obtain ⟨c, H, -, hH, hmono⟩ :=
    Set.infinite_univ.exists_infinite_monochromatic_subset_list n χ
  refine ⟨H, mem_solutions_rt.2 ⟨hC, hH, c.val, fun s hs hmem => ?_⟩⟩
  rw [pair_encode_mem_encodeColoring_iff]
  have hs' := isIncreasingTuple_iff_sortedLT.1 hs
  have hχ := hmono s hs'.2 hs'.1 (fun x hx => hmem x hx)
  exact ⟨hs, by simpa [χ, hs] using (congrArg Fin.val hχ).symm⟩

/-- **Stable Ramsey's theorem for pairs** `SRT²_k` as an instance–solution problem: instances are
stable coded `k`-colorings of `[ℕ]^2`, and solutions are infinite homogeneous sets. -/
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

/-- Stable Ramsey's theorem `SRT²_k` is total for every `k : ℕ`. -/
theorem srt2_isTotal (k : ℕ) : (srt2 k).IsTotal := by
  refine isTotal_iff.2 fun C hC => ?_
  rw [mem_instances_srt2] at hC
  obtain ⟨H, hH⟩ := isTotal_iff.1 (rt_isTotal 2 k) C (mem_instances_rt.2 hC.isColoringSet)
  exact ⟨H, mem_solutions_srt2.2 ⟨hC, (mem_solutions_rt.1 hH).2⟩⟩

/-- The **infinitary pigeonhole principle** `IPHP` as an instance–solution problem: instances are
graphs `encodeNatPath f` of bounded-range functions `f : ℕ → ℕ` (without fixing the bound as part
of the input), and solutions are singletons `{i}` whose fiber `f⁻¹ {i}` is infinite. -/
def iphp : Problem :=
  of {X | ∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X}
    fun X => {Y | ∃ f : ℕ → ℕ, encodeNatPath f = X ∧ ∃ i : ℕ, {n | f n = i}.Infinite ∧ Y = {i}}

theorem mem_instances_iphp {X : Set ℕ} :
    X ∈ iphp.instances ↔ ∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X := by
  simp [iphp]

theorem mem_solutions_iphp {X Y : Set ℕ} :
    Y ∈ iphp.solutions X ↔
      (∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X) ∧
        ∃ f : ℕ → ℕ, encodeNatPath f = X ∧ ∃ i : ℕ, {n | f n = i}.Infinite ∧ Y = {i} := by
  simp [iphp]

@[simp]
theorem encodeNatPath_mem_instances_iphp {f : ℕ → ℕ} :
    encodeNatPath f ∈ iphp.instances ↔ ∃ k : ℕ, ∀ n, f n < k := by
  simp [mem_instances_iphp, encodeNatPath_injective.eq_iff]

@[simp]
theorem singleton_mem_solutions_iphp {f : ℕ → ℕ} {i : ℕ} :
    ({i} : Set ℕ) ∈ iphp.solutions (encodeNatPath f) ↔
      (∃ k : ℕ, ∀ n, f n < k) ∧ {n | f n = i}.Infinite := by
  simp [mem_solutions_iphp, encodeNatPath_injective.eq_iff]

/-- `RT¹_k` admits computable solutions for every `k : ℕ`. -/
theorem rt1_admitsComputableSolutions (k : ℕ) : (rt 1 k).AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun C hC => ?_
  rw [mem_instances_rt] at hC
  obtain ⟨c, -, hHinf⟩ := hC.exists_infinite_fiber
  let H : Set ℕ := {x | Nat.pair (Encodable.encode [x]) c ∈ C}
  have hhom : IsHomogeneousFor 1 H C := isHomogeneousFor_one_iff.2 ⟨hHinf, c, fun _ hx => hx⟩
  have hmap : Primrec fun x : ℕ => Nat.pair (Encodable.encode [x]) c :=
    Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id
      (Primrec.const []))) (Primrec.const c)
  exact ⟨H, mem_solutions_rt.2 ⟨hC, hhom⟩, C.oracle_preimage_turingReducible hmap.to_comp⟩

/-- `IPHP` admits computable solutions, because every solution is a singleton. -/
theorem iphp_admitsComputableSolutions : iphp.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨f, hf, rfl⟩ := mem_instances_iphp.1 hX
  obtain ⟨c, hinf⟩ := Set.exists_infinite_fiber_of_bdd hf
  have hcomp : ComputablePred (· ∈ ({c} : Set ℕ)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const c)).computablePred
  exact ⟨{c}, singleton_mem_solutions_iphp.2 ⟨hf, hinf⟩, hcomp.oracle_turingReducible _⟩

/-- The infinitary pigeonhole principle `IPHP` is total. -/
theorem iphp_isTotal : iphp.IsTotal :=
  iphp_admitsComputableSolutions.isTotal

/-- **Unbounded-color singleton Ramsey's theorem** `RT¹` as an instance–solution problem: instances
are graphs `encodeNatPath f` of bounded-range functions `f : ℕ → ℕ` (without fixing the bound as
part of the input), and solutions are infinite monochromatic sets. -/
def rt1 : Problem :=
  of {X | ∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X}
    fun X => {H | ∃ f : ℕ → ℕ, encodeNatPath f = X ∧ H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c}

theorem mem_instances_rt1 {X : Set ℕ} :
    X ∈ rt1.instances ↔ ∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X := by
  simp [rt1]

theorem mem_solutions_rt1 {X H : Set ℕ} :
    H ∈ rt1.solutions X ↔
      (∃ f : ℕ → ℕ, (∃ k : ℕ, ∀ n, f n < k) ∧ encodeNatPath f = X) ∧
        ∃ f : ℕ → ℕ, encodeNatPath f = X ∧ H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c := by
  simp [rt1]

@[simp]
theorem encodeNatPath_mem_instances_rt1 {f : ℕ → ℕ} :
    encodeNatPath f ∈ rt1.instances ↔ ∃ k : ℕ, ∀ n, f n < k := by
  simp [mem_instances_rt1, encodeNatPath_injective.eq_iff]

@[simp]
theorem mem_solutions_rt1_encodeNatPath {f : ℕ → ℕ} {H : Set ℕ} :
    H ∈ rt1.solutions (encodeNatPath f) ↔
      (∃ k : ℕ, ∀ n, f n < k) ∧ H.Infinite ∧ ∃ c : ℕ, ∀ n ∈ H, f n = c := by
  simp [mem_solutions_rt1, encodeNatPath_injective.eq_iff]

/-- `RT¹` admits computable solutions. -/
theorem rt1_unbounded_admitsComputableSolutions : rt1.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨f, hf, rfl⟩ := mem_instances_rt1.1 hX
  obtain ⟨c, hinf⟩ := Set.exists_infinite_fiber_of_bdd hf
  let H : Set ℕ := {n | f n = c}
  have hmap : Primrec fun n : ℕ => Nat.pair n c :=
    Primrec₂.natPair.comp Primrec.id (Primrec.const c)
  have hpre : (fun n : ℕ => Nat.pair n c) ⁻¹' encodeNatPath f = H :=
    Set.ext fun n => by simp [H, pair_mem_encodeNatPath_iff]
  exact ⟨H, mem_solutions_rt1_encodeNatPath.2 ⟨hf, hinf, c, fun _ h => h⟩,
    hpre ▸ (encodeNatPath f).oracle_preimage_turingReducible hmap.to_comp⟩

/-- Unbounded-color singleton Ramsey's theorem `RT¹` is total. -/
theorem rt1_isTotal : rt1.IsTotal :=
  rt1_unbounded_admitsComputableSolutions.isTotal

end Problem

/-! ### Basic reductions among Ramsey and pigeonhole problems -/

/-- Increasing the color bound yields a strong Weihrauch reduction `RT^n_j ≤_sW RT^n_k`. -/
theorem rt_strongWeihrauchReducible_of_le {n j k : ℕ} (hjk : j ≤ k) :
    Problem.rt n j ≤_sW Problem.rt n k :=
  Problem.of_strongWeihrauchReducible_of_subset fun _ hC => hC.mono hjk

/-- Stable Ramsey's theorem for pairs strongly Weihrauch-reduces to `RT²_k`. -/
theorem srt2_strongWeihrauchReducible_rt (k : ℕ) : Problem.srt2 k ≤_sW Problem.rt 2 k :=
  Problem.of_strongWeihrauchReducible_of_subset fun _ hC => hC.isColoringSet

/-- For every `k ≥ 1`, `RT¹_k` is computably equivalent to `Problem.id`. -/
theorem rt1_computableEquivalent_id {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.id := by
  refine ⟨admitsComputableSolutions_iff_computableReducible_id.1
    (Problem.rt1_admitsComputableSolutions k),
    id_computableReducible_of_exists_computable
      ⟨encodeColoring 1 (fun _ => 0),
        Problem.mem_instances_rt.2
          (isColoringSet_encodeColoring_iff.2 ⟨le_rfl, fun _ _ => by omega⟩),
        ?_⟩⟩
  have hpred : PrimrecPred fun p : List ℕ × ℕ => p.1.length = 1 ∧ p.2 = 0 :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)).and
      (Primrec.eq.comp Primrec.snd (Primrec.const 0))
  refine (Set.turingReducible_empty_iff _).1 (turingReducible_encodeColoring_iff.2 ?_)
  exact (ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.2 hpred.computablePred).of_eq
    fun p => by simp [isIncreasingTuple_one_iff, List.length_eq_one_iff]

/-- `IPHP` is computably equivalent to `Problem.id`. -/
theorem iphp_computableEquivalent_id : Problem.iphp ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1 Problem.iphp_admitsComputableSolutions,
    id_computableReducible_of_exists_computable
      ⟨encodeNatPath fun _ => 0,
        Problem.encodeNatPath_mem_instances_iphp.2 ⟨1, fun _ => Nat.zero_lt_one⟩,
        (Set.turingReducible_empty_iff _).1
          ((turingReducible_encodeNatPath_iff_computableIn (fun _ => 0) ∅).2
            (ComputableIn.const 0))⟩⟩

/-- Unbounded-color singleton Ramsey's theorem `RT¹` is computably equivalent to `Problem.id`. -/
theorem rt1_unbounded_computableEquivalent_id : Problem.rt1 ≡_c Problem.id :=
  ⟨admitsComputableSolutions_iff_computableReducible_id.1
    Problem.rt1_unbounded_admitsComputableSolutions,
    id_computableReducible_of_exists_computable
      ⟨encodeNatPath fun _ => 0,
        Problem.encodeNatPath_mem_instances_rt1.2 ⟨1, fun _ => Nat.zero_lt_one⟩,
        (Set.turingReducible_empty_iff _).1
          ((turingReducible_encodeNatPath_iff_computableIn (fun _ => 0) ∅).2
            (ComputableIn.const 0))⟩⟩

/-- `RT¹_k` is computably reducible to `RT¹_j` for all `j ≥ 1` and all `k`
(Dzhafarov–Mummert, Proposition 4.2.10). -/
theorem rt1_computableReducible {j k : ℕ} (hj : 1 ≤ j) :
    Problem.rt 1 k ≤_c Problem.rt 1 j :=
  (admitsComputableSolutions_iff_computableReducible_id.1
    (Problem.rt1_admitsComputableSolutions k)).trans (rt1_computableEquivalent_id hj).2

/-- `RT¹_k` is computably equivalent to `IPHP` for every `k ≥ 1`. -/
theorem rt1_computableEquivalent_iphp {k : ℕ} (hk : 1 ≤ k) : Problem.rt 1 k ≡_c Problem.iphp :=
  ⟨(rt1_computableEquivalent_id hk).1.trans iphp_computableEquivalent_id.2,
    iphp_computableEquivalent_id.1.trans (rt1_computableEquivalent_id hk).2⟩

end TauCeti.ReverseMathematics
