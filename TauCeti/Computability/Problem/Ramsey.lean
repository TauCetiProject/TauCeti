/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.Reducibility
public import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Defs
import TauCeti.Combinatorics.Ramsey.Infinite
import TauCeti.Computability.RE
import TauCeti.Data.Set.Infinite

/-!
# Ramsey and infinitary pigeonhole problems

This file formalizes the canonical Ramsey-type and infinitary pigeonhole benchmark problems as
extensional instance–solution problems on `Set ℕ`:

* `Problem.rt n k`: Ramsey's theorem `RT^n_k`. Instances canonically code `k`-colorings of the
  strictly increasing `n`-tuples of natural numbers as sets of pairs `Nat.pair (encode s) c`, and
  solutions are infinite homogeneous sets.
* `Problem.srt2 k`: stable Ramsey's theorem for pairs `SRT²_k`. Instances are coded `k`-colorings
  of `[ℕ]^2` whose colors stabilize as the second coordinate grows, and solutions are infinite
  homogeneous sets.
* `Problem.iphp`: the infinitary pigeonhole principle `IPHP`. Instances are the coded graphs
  `encodeNatPath f` of functions `f : ℕ → ℕ` with finite range (without fixing a bound as part of
  the input), and solutions are singletons `{i}` whose fiber `f ⁻¹' {i}` is infinite.

The module also provides the encoding combinator `encodeColoring`, characteristic API lemmas for
`IsIncreasingTuple`, `IsColoringSet`, `IsHomogeneousFor`, and `IsStableColoringSet`, totality
proofs reusing `Set.Infinite.exists_infinite_monochromatic_subset_list` and
`Set.Infinite.exists_infinite_fiber_of_mapsTo`, monotonicity under strong Weihrauch reducibility,
and computable solutions for `Problem.rt 1 k` and `Problem.iphp`.

## Main definitions

* `TauCeti.ReverseMathematics.IsIncreasingTuple`: strictly increasing `n`-tuples in `List ℕ`.
* `TauCeti.ReverseMathematics.IsColoringSet`: canonical codes of `k`-colorings of `[ℕ]^n`.
* `TauCeti.ReverseMathematics.encodeColoring`: canonical encoding of a tuple coloring as a subset
  of `ℕ`.
* `TauCeti.ReverseMathematics.IsHomogeneousFor`: infinite homogeneous sets for coded colorings.
* `TauCeti.ReverseMathematics.IsStableColoringSet`: coded stable `k`-colorings of `[ℕ]^2`.
* `TauCeti.ReverseMathematics.Problem.rt`, `TauCeti.ReverseMathematics.Problem.srt2`,
  `TauCeti.ReverseMathematics.Problem.iphp`: the benchmark instance–solution problems.

## Main results

* `TauCeti.ReverseMathematics.isColoringSet_encodeColoring_iff`,
  `TauCeti.ReverseMathematics.isStableColoringSet_encodeColoring_iff`,
  `TauCeti.ReverseMathematics.IsColoringSet.exists_eq_encodeColoring`: correspondence between
  coded colorings and functions `List ℕ → ℕ`.
* `TauCeti.ReverseMathematics.Problem.rt_isTotal`,
  `TauCeti.ReverseMathematics.Problem.srt2_isTotal`,
  `TauCeti.ReverseMathematics.Problem.iphp_isTotal`: all three problems are total.
* `TauCeti.ReverseMathematics.Problem.rt_strongWeihrauchReducible_of_le`,
  `TauCeti.ReverseMathematics.Problem.srt2_strongWeihrauchReducible_of_le`,
  `TauCeti.ReverseMathematics.Problem.srt2_strongWeihrauchReducible_rt`: basic strong Weihrauch
  reductions.
* `TauCeti.ReverseMathematics.Problem.rt_one_admitsComputableSolutions`,
  `TauCeti.ReverseMathematics.Problem.iphp_admitsComputableSolutions`: `RT¹_k` and `IPHP` admit
  computable solutions.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Definitions 3.2.3 and 3.2.5,
  Sections 8.1 and 8.4.
-/

public section

open TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

/-! ### Increasing tuples and coded colorings -/

/-- A list `s : List ℕ` is a **strictly increasing `n`-tuple** when it has length `n` and is
pairwise strictly increasing. -/
def IsIncreasingTuple (n : ℕ) (s : List ℕ) : Prop :=
  s.length = n ∧ s.Pairwise (· < ·)

theorem isIncreasingTuple_iff {n : ℕ} {s : List ℕ} :
    IsIncreasingTuple n s ↔ s.length = n ∧ s.Pairwise (· < ·) :=
  (Iff.rfl)

@[simp]
theorem isIncreasingTuple_zero_iff {s : List ℕ} : IsIncreasingTuple 0 s ↔ s = [] := by
  simp only [isIncreasingTuple_iff, List.length_eq_zero_iff, and_iff_left_iff_imp]
  rintro rfl
  simp

@[simp]
theorem isIncreasingTuple_one_iff {s : List ℕ} : IsIncreasingTuple 1 s ↔ ∃ x, s = [x] := by
  simp only [isIncreasingTuple_iff, List.length_eq_one_iff, and_iff_left_iff_imp]
  rintro ⟨x, rfl⟩
  simp

theorem isIncreasingTuple_two_iff {s : List ℕ} :
    IsIncreasingTuple 2 s ↔ ∃ x y, x < y ∧ s = [x, y] := by
  rw [isIncreasingTuple_iff, List.length_eq_two]
  constructor
  · rintro ⟨⟨x, y, rfl⟩, hpair⟩
    exact ⟨x, y, by simpa using hpair, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨⟨x, y, rfl⟩, by simp [hxy]⟩

@[simp]
theorem isIncreasingTuple_pair_iff {x y : ℕ} : IsIncreasingTuple 2 [x, y] ↔ x < y := by
  simp [isIncreasingTuple_iff]

/-- A set `C : Set ℕ` canonically codes a **`k`-coloring of `[ℕ]^n`** (for `n, k ≥ 1`) when it
consists precisely of pairs `Nat.pair (Encodable.encode s) c` with `s` a strictly increasing
`n`-tuple and `c < k`, assigning a unique color to each such tuple. -/
def IsColoringSet (n k : ℕ) (C : Set ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧
    (∀ s : List ℕ, IsIncreasingTuple n s →
      ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
    ∀ x ∈ C, ∃ c : ℕ, ∃ l : List ℕ,
      IsIncreasingTuple n l ∧ c < k ∧ x = Nat.pair (Encodable.encode l) c

theorem isColoringSet_iff {n k : ℕ} {C : Set ℕ} :
    IsColoringSet n k C ↔
      1 ≤ n ∧ 1 ≤ k ∧
        (∀ s : List ℕ, IsIncreasingTuple n s →
          ∃! c : ℕ, c < k ∧ Nat.pair (Encodable.encode s) c ∈ C) ∧
        ∀ x ∈ C, ∃ c : ℕ, ∃ l : List ℕ,
          IsIncreasingTuple n l ∧ c < k ∧ x = Nat.pair (Encodable.encode l) c :=
  (Iff.rfl)

/-- Any color paired with an encoded tuple in a coded `k`-coloring is strictly less than `k`. -/
theorem IsColoringSet.lt_of_pair_mem {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C)
    {s : List ℕ} {c : ℕ} (h : Nat.pair (Encodable.encode s) c ∈ C) : c < k := by
  obtain ⟨c', _, _, hc', heq⟩ := hC.2.2.2 _ h
  obtain ⟨-, rfl⟩ := Nat.pair_eq_pair.1 heq
  exact hc'

/-- Any tuple paired with a color in a coded `n`-tuple coloring is a strictly increasing
`n`-tuple. -/
theorem IsColoringSet.isIncreasingTuple_of_pair_mem {n k : ℕ} {C : Set ℕ}
    (hC : IsColoringSet n k C) {s : List ℕ} {c : ℕ}
    (h : Nat.pair (Encodable.encode s) c ∈ C) : IsIncreasingTuple n s := by
  obtain ⟨_, l, hl, _, heq⟩ := hC.2.2.2 _ h
  obtain ⟨henc, -⟩ := Nat.pair_eq_pair.1 heq
  exact Encodable.encode_injective henc ▸ hl

/-- A coded coloring assigns at most one color to each tuple. -/
theorem IsColoringSet.unique_color {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C)
    {s : List ℕ} {c₁ c₂ : ℕ} (h₁ : Nat.pair (Encodable.encode s) c₁ ∈ C)
    (h₂ : Nat.pair (Encodable.encode s) c₂ ∈ C) : c₁ = c₂ :=
  (hC.2.2.1 s (hC.isIncreasingTuple_of_pair_mem h₁)).unique
    ⟨hC.lt_of_pair_mem h₁, h₁⟩ ⟨hC.lt_of_pair_mem h₂, h₂⟩

/-- Enlarging the color bound preserves `IsColoringSet`. -/
theorem IsColoringSet.mono {n k₁ k₂ : ℕ} {C : Set ℕ} (hC : IsColoringSet n k₁ C) (h : k₁ ≤ k₂) :
    IsColoringSet n k₂ C := by
  refine ⟨hC.1, hC.2.1.trans h, fun s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨c, ⟨hc, hmem⟩, -⟩ := hC.2.2.1 s hs
    exact ⟨c, ⟨hc.trans_le h, hmem⟩, fun c' ⟨_, hmem'⟩ => hC.unique_color hmem' hmem⟩
  · obtain ⟨c, l, hl, hc, rfl⟩ := hC.2.2.2 x hx
    exact ⟨c, l, hl, hc.trans_le h, rfl⟩

/-- Canonically encode a coloring `χ : List ℕ → ℕ` of strictly increasing `n`-tuples as a subset
of `ℕ`. -/
def encodeColoring (n : ℕ) (χ : List ℕ → ℕ) : Set ℕ :=
  Encodable.encode '' ({s | IsIncreasingTuple n s}.graphOn χ)

theorem encodeColoring_def (n : ℕ) (χ : List ℕ → ℕ) :
    encodeColoring n χ = Encodable.encode '' ({s | IsIncreasingTuple n s}.graphOn χ) :=
  (rfl)

theorem mem_encodeColoring_iff {n : ℕ} {χ : List ℕ → ℕ} {x : ℕ} :
    x ∈ encodeColoring n χ ↔
      ∃ s : List ℕ, IsIncreasingTuple n s ∧ Nat.pair (Encodable.encode s) (χ s) = x := by
  simp [encodeColoring_def, Set.graphOn, Set.image_image, Encodable.encode_prod_val]

@[simp]
theorem pair_encode_mem_encodeColoring_iff {n : ℕ} {χ : List ℕ → ℕ} {s : List ℕ} {c : ℕ} :
    Nat.pair (Encodable.encode s) c ∈ encodeColoring n χ ↔ IsIncreasingTuple n s ∧ χ s = c := by
  rw [encodeColoring_def, ← Encodable.encode_nat c, ← Encodable.encode_prod_val,
    Encodable.encode_injective.mem_set_image, Set.mem_graphOn]
  rfl

/-- Two colorings have the same code iff they agree on all strictly increasing `n`-tuples. -/
@[simp]
theorem encodeColoring_eq_encodeColoring_iff {n : ℕ} {χ ψ : List ℕ → ℕ} :
    encodeColoring n χ = encodeColoring n ψ ↔
      ∀ s : List ℕ, IsIncreasingTuple n s → χ s = ψ s := by
  rw [encodeColoring_def, encodeColoring_def,
    (Set.image_injective.2 Encodable.encode_injective).eq_iff, Set.graphOn_inj]
  rfl

/-- An encoded coloring `encodeColoring n χ` is a coded `k`-coloring of `[ℕ]^n` iff `n ≥ 1` and
`χ` takes values below `k` on strictly increasing `n`-tuples. -/
@[simp]
theorem isColoringSet_encodeColoring_iff {n k : ℕ} {χ : List ℕ → ℕ} :
    IsColoringSet n k (encodeColoring n χ) ↔
      1 ≤ n ∧ ∀ s : List ℕ, IsIncreasingTuple n s → χ s < k := by
  constructor
  · intro hC
    exact ⟨hC.1, fun s hs =>
      hC.lt_of_pair_mem (pair_encode_mem_encodeColoring_iff.2 ⟨hs, rfl⟩)⟩
  · rintro ⟨hn, hχ⟩
    have hk : 1 ≤ k := by
      have := hχ (List.range n) ⟨List.length_range, (List.sortedLT_range n).pairwise⟩
      omega
    refine ⟨hn, hk, fun s hs => ?_, fun x hx => ?_⟩
    · refine ⟨χ s, ⟨hχ s hs, pair_encode_mem_encodeColoring_iff.2 ⟨hs, rfl⟩⟩, ?_⟩
      rintro c ⟨_, hc⟩
      exact (pair_encode_mem_encodeColoring_iff.1 hc).2.symm
    · obtain ⟨s, hs, rfl⟩ := mem_encodeColoring_iff.1 hx
      exact ⟨χ s, s, hs, hχ s hs, rfl⟩

/-- Every coded `k`-coloring of `[ℕ]^n` is the encoding of a function `χ : List ℕ → ℕ` bounded by
`k` on strictly increasing `n`-tuples. -/
theorem IsColoringSet.exists_eq_encodeColoring {n k : ℕ} {C : Set ℕ} (hC : IsColoringSet n k C) :
    ∃ χ : List ℕ → ℕ, (∀ s, IsIncreasingTuple n s → χ s < k) ∧ C = encodeColoring n χ := by
  classical
  let χ : List ℕ → ℕ := fun s =>
    if h : IsIncreasingTuple n s then (hC.2.2.1 s h).choose else 0
  have hχ_spec (s : List ℕ) (hs : IsIncreasingTuple n s) :
      χ s < k ∧ Nat.pair (Encodable.encode s) (χ s) ∈ C := by
    simpa [χ, hs] using (hC.2.2.1 s hs).choose_spec.1
  refine ⟨χ, fun s hs => (hχ_spec s hs).1, Set.ext fun x => ?_⟩
  rw [mem_encodeColoring_iff]
  constructor
  · intro hx
    obtain ⟨c, l, hl, -, rfl⟩ := hC.2.2.2 x hx
    exact ⟨l, hl, by rw [hC.unique_color (hχ_spec l hl).2 hx]⟩
  · rintro ⟨s, hs, rfl⟩
    exact (hχ_spec s hs).2

/-- `H` is an **infinite homogeneous set** for the coded `n`-tuple coloring `C` when `H` is
infinite and all strictly increasing `n`-tuples drawn from `H` share a single color in `C`. -/
def IsHomogeneousFor (n : ℕ) (H C : Set ℕ) : Prop :=
  H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
    IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C

theorem isHomogeneousFor_iff {n : ℕ} {H C : Set ℕ} :
    IsHomogeneousFor n H C ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
        IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → Nat.pair (Encodable.encode s) c ∈ C :=
  (Iff.rfl)

/-- Every infinite subset of a homogeneous set is homogeneous. -/
theorem IsHomogeneousFor.mono {n : ℕ} {H H' C : Set ℕ} (hH : IsHomogeneousFor n H C)
    (hsub : H' ⊆ H) (hinf : H'.Infinite) : IsHomogeneousFor n H' C :=
  ⟨hinf, let ⟨c, hc⟩ := hH.2; ⟨c, fun s hs hmem => hc s hs fun x hx => hsub (hmem x hx)⟩⟩

@[simp]
theorem isHomogeneousFor_encodeColoring_iff {n : ℕ} {H : Set ℕ} {χ : List ℕ → ℕ} :
    IsHomogeneousFor n H (encodeColoring n χ) ↔
      H.Infinite ∧ ∃ c : ℕ, ∀ s : List ℕ,
        IsIncreasingTuple n s → (∀ x ∈ s, x ∈ H) → χ s = c := by
  simp only [isHomogeneousFor_iff, pair_encode_mem_encodeColoring_iff]
  exact and_congr_right fun _ => exists_congr fun _ =>
    forall₂_congr fun _ hs => forall_congr' fun _ => and_iff_right hs

/-- A coded `k`-coloring of `[ℕ]^2` is **stable** when, for every `x : ℕ`, the color assigned to
`[x, y]` is eventually constant for sufficiently large `y`. -/
def IsStableColoringSet (k : ℕ) (C : Set ℕ) : Prop :=
  IsColoringSet 2 k C ∧
    ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C

theorem isStableColoringSet_iff {k : ℕ} {C : Set ℕ} :
    IsStableColoringSet k C ↔
      IsColoringSet 2 k C ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → Nat.pair (Encodable.encode [x, y]) c ∈ C :=
  (Iff.rfl)

/-- A stable coded coloring is in particular a coded `2`-tuple coloring. -/
theorem IsStableColoringSet.isColoringSet {k : ℕ} {C : Set ℕ} (hC : IsStableColoringSet k C) :
    IsColoringSet 2 k C :=
  hC.1

/-- Enlarging the color bound preserves `IsStableColoringSet`. -/
theorem IsStableColoringSet.mono {k₁ k₂ : ℕ} {C : Set ℕ} (hC : IsStableColoringSet k₁ C)
    (h : k₁ ≤ k₂) : IsStableColoringSet k₂ C :=
  ⟨hC.1.mono h, hC.2⟩

/-- An encoded pair coloring `encodeColoring 2 χ` is a coded stable `k`-coloring iff `χ` takes
values below `k` on strictly increasing pairs and is eventually constant in its second
coordinate. -/
@[simp]
theorem isStableColoringSet_encodeColoring_iff {k : ℕ} {χ : List ℕ → ℕ} :
    IsStableColoringSet k (encodeColoring 2 χ) ↔
      (∀ s : List ℕ, IsIncreasingTuple 2 s → χ s < k) ∧
        ∀ x : ℕ, ∃ s c : ℕ, ∀ y : ℕ, s < y → x < y → χ [x, y] = c := by
  simp only [isStableColoringSet_iff, isColoringSet_encodeColoring_iff,
    pair_encode_mem_encodeColoring_iff, isIncreasingTuple_pair_iff, Nat.one_le_ofNat, true_and]
  exact and_congr_right fun _ => forall_congr' fun _ => exists_congr fun _ =>
    exists_congr fun _ => forall₂_congr fun _ _ => forall_congr' fun hxy => and_iff_right hxy

/-! ### Benchmark problems `RT^n_k`, `SRT²_k`, and `IPHP` -/

namespace Problem

/-- **Ramsey's theorem** `RT^n_k` as an instance–solution problem: instances canonically code
`k`-colorings of strictly increasing `n`-tuples, and solutions are infinite homogeneous sets.
For `n = 0` or `k = 0`, the problem has no instances and is vacuously total. -/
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

/-- For `n, k ≥ 1`, `Problem.rt n k` has an instance (the constant-`0` coloring). -/
theorem instances_rt_nonempty {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (rt n k).instances.Nonempty :=
  ⟨encodeColoring n fun _ => 0, by simp [hn, show 0 < k from hk]⟩

/-- Ramsey's theorem `RT^n_k` is total for all `n, k : ℕ`. -/
theorem rt_isTotal (n k : ℕ) : (rt n k).IsTotal := by
  classical
  refine isTotal_iff.2 fun C hC => ?_
  have hcol : IsColoringSet n k C := mem_instances_rt.1 hC
  obtain ⟨χ, hχ, rfl⟩ := hcol.exists_eq_encodeColoring
  let f : List ℕ → Fin k := fun s =>
    if h : IsIncreasingTuple n s then ⟨χ s, hχ s h⟩ else ⟨0, hcol.2.1⟩
  obtain ⟨c, H, -, hH, hmono⟩ := Set.infinite_univ.exists_infinite_monochromatic_subset_list n f
  refine ⟨H, mem_solutions_rt.2 ⟨hcol, isHomogeneousFor_encodeColoring_iff.2 ⟨hH, c.val, ?_⟩⟩⟩
  intro s hs hmem
  have hfc := hmono s (List.sortedLT_iff_pairwise.2 hs.2) hs.1 hmem
  simpa [f, hs] using congrArg Fin.val hfc

/-- Increasing the color bound yields a strong Weihrauch reduction `RT^n_{k₁} ≤_sW RT^n_{k₂}`. -/
theorem rt_strongWeihrauchReducible_of_le {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rt n k₁ ≤_sW rt n k₂ :=
  of_strongWeihrauchReducible_of_subset fun _ hC => hC.mono h

/-- Singleton Ramsey's theorem `RT¹_k` admits computable solutions. -/
theorem rt_one_admitsComputableSolutions (k : ℕ) : (rt 1 k).AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun C hC => ?_
  obtain ⟨H, hH⟩ := isTotal_iff.1 (rt_isTotal 1 k) C hC
  obtain ⟨hcol, hinf, c, hc⟩ := mem_solutions_rt.1 hH
  let g : ℕ → ℕ := fun x => Nat.pair (Encodable.encode [x]) c
  have hg : Computable g :=
    (Primrec₂.natPair.comp
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
      (Primrec.const c)).to_comp
  refine ⟨g ⁻¹' C, mem_solutions_rt.2 ⟨hcol, ?_, c, fun s hs hmem => ?_⟩,
    C.oracle_preimage_turingReducible hg⟩
  · exact hinf.mono fun x hx => hc [x] (isIncreasingTuple_one_iff.2 ⟨x, rfl⟩) (by simpa using hx)
  · obtain ⟨x, rfl⟩ := isIncreasingTuple_one_iff.1 hs
    exact hmem x (by simp)

/-- **Stable Ramsey's theorem for pairs** `SRT²_k` as an instance–solution problem: instances are
coded stable `k`-colorings of `[ℕ]^2`, and solutions are infinite homogeneous sets. For `k = 0`,
the problem has no instances and is vacuously total. -/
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

/-- For `k ≥ 1`, `Problem.srt2 k` has an instance (the constant-`0` coloring). -/
theorem instances_srt2_nonempty {k : ℕ} (hk : 1 ≤ k) : (srt2 k).instances.Nonempty :=
  ⟨encodeColoring 2 fun _ => 0, mem_instances_srt2.2
    (isStableColoringSet_encodeColoring_iff.2 ⟨fun _ _ => hk, fun _ => ⟨0, 0, fun _ _ _ => rfl⟩⟩)⟩

/-- Every stable `k`-coloring of pairs is a `k`-coloring of pairs, so `SRT²_k ≤_sW RT²_k`. -/
theorem srt2_strongWeihrauchReducible_rt (k : ℕ) : srt2 k ≤_sW rt 2 k :=
  of_strongWeihrauchReducible_of_subset fun _ hC => hC.isColoringSet

/-- Stable Ramsey's theorem for pairs `SRT²_k` is total for all `k : ℕ`. -/
theorem srt2_isTotal (k : ℕ) : (srt2 k).IsTotal :=
  (srt2_strongWeihrauchReducible_rt k).weihrauchReducible.computableReducible.omegaModelReducible
    |>.isTotal (rt_isTotal 2 k)

/-- Increasing the color bound yields a strong Weihrauch reduction `SRT²_{k₁} ≤_sW SRT²_{k₂}`. -/
theorem srt2_strongWeihrauchReducible_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    srt2 k₁ ≤_sW srt2 k₂ :=
  of_strongWeihrauchReducible_of_subset fun _ hC => hC.mono h

/-- The **infinitary pigeonhole principle** `IPHP` as an instance–solution problem: instances are
the coded graphs `encodeNatPath f` of functions `f : ℕ → ℕ` with finite range (without fixing a
bound as part of the input), and solutions are singletons `{i}` whose fiber `f ⁻¹' {i}` is
infinite. -/
def iphp : Problem :=
  of {X | ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X}
    fun X => {Y | ∃ f : ℕ → ℕ, encodeNatPath f = X ∧
      ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ {i} = Y}

theorem mem_instances_iphp {X : Set ℕ} :
    X ∈ iphp.instances ↔ ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X := by
  simp [iphp]

theorem mem_solutions_iphp {X Y : Set ℕ} :
    Y ∈ iphp.solutions X ↔
      ∃ f : ℕ → ℕ, (Set.range f).Finite ∧ encodeNatPath f = X ∧
        ∃ i : ℕ, (f ⁻¹' {i}).Infinite ∧ {i} = Y := by
  simp only [iphp, mem_solutions_of, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, hfin, rfl⟩, g, hgf, hi⟩
    obtain rfl := encodeNatPath_injective hgf
    exact ⟨g, hfin, rfl, hi⟩
  · rintro ⟨f, hfin, rfl, hi⟩
    exact ⟨⟨f, hfin, rfl⟩, f, rfl, hi⟩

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
  ⟨encodeNatPath fun _ => 0,
    encodeNatPath_mem_instances_iphp_iff_bounded.2 ⟨1, fun _ => Nat.zero_lt_one⟩⟩

/-- The infinitary pigeonhole principle is total: every bounded-range function `f : ℕ → ℕ` has an
infinite fiber. -/
theorem iphp_isTotal : iphp.IsTotal := by
  refine isTotal_iff.2 fun X hX => ?_
  obtain ⟨f, hfin, rfl⟩ := mem_instances_iphp.1 hX
  obtain ⟨i, -, hi⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo (Set.mapsTo_range f _) hfin
  exact ⟨{i}, singleton_mem_solutions_iphp.2 ⟨hfin, hi.mono fun _ hx => by exact hx.2⟩⟩

/-- The infinitary pigeonhole principle admits computable solutions (every singleton `{i}` is
computable). -/
theorem iphp_admitsComputableSolutions : iphp.AdmitsComputableSolutions := by
  refine admitsComputableSolutions_iff.2 fun X hX => ?_
  obtain ⟨Y, hY⟩ := isTotal_iff.1 iphp_isTotal X hX
  obtain ⟨-, -, -, i, -, rfl⟩ := mem_solutions_iphp.1 hY
  exact ⟨{i}, hY, (Set.finite_singleton i).computablePred.oracle_turingReducible X.oracle⟩

end Problem

end TauCeti.ReverseMathematics
