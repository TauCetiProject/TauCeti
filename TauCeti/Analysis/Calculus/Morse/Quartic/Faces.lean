/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory
public import TauCeti.Data.SignType.Basic
public import TauCeti.Data.SignType.Specializes
public import TauCeti.Data.SignType.Sum
import TauCeti.Data.Finset.FilterUpdate

/-!
# The strata of the compactified cells of the Euclidean quartic

The critical points of the Euclidean quartic `∑ i, (yᵢ² - 1)² / 4` on `ι → ℝ` are the points of
`{-1, 0, 1}^ι`, that is, the sign vectors `s : ι → SignType` viewed as real points
`fun i ↦ (s i : ℝ)`; the Morse index of `s` is its number of zero coordinates
(`TauCeti.morseIndex_quarticWellSum_signType`). There is a nonconstant trajectory from `s` to `r`
in the cube `[-1, 1]^ι` exactly when `r ≠ s` is obtained from `s` by replacing some zero
coordinates by `±1` (`TauCeti.quarticDescends_iff`); we write `TauCeti.QuarticDescends s r`. This
is the strict part of the specialization order `TauCeti.SignSpecializes s r`, so the relation is a
strict order (an `IsStrictOrder` instance), and it lowers the index
(`TauCeti.QuarticDescends.card_lt`). The critical points `r` of index one less with
`QuarticDescends s r` are those obtained by replacing a single zero coordinate `i` of `s` by `±1`
(`TauCeti.quarticDescends_update`, `TauCeti.card_filter_update_eq_zero_add_one`,
`TauCeti.exists_eq_update_of_quarticDescends`): in the cube, the centres of the codimension-one
faces of the face of `s`.

The compactified unstable cell of a critical point `p` adds to the open cell the broken
half-trajectories from `p`. Its strata are the products

`𝓜(p, r₁) × 𝓜(r₁, r₂) × ⋯ × 𝓜(rₖ₋₁, rₖ) × Wᵘ(rₖ)`

of spaces of unparametrized trajectories with an unstable cell, one for each chain
`p ≺ r₁ ≺ ⋯ ≺ rₖ` of critical points, and the stratum of `l'` lies in the closure of the stratum of
`l` when `l'` refines `l`. In the cube, the critical points `r ≻ p` are the centres of the proper
faces of the face of `p`, so these chains are the flags of proper faces of a cube. This file
develops the combinatorics of this stratification.

* The chains of length `k` from `p` form the finite set `TauCeti.quarticCellChains p k`
  (`TauCeti.mem_quarticCellChains`). Choosing the first break `r₁` gives the recursion
  `TauCeti.card_quarticCellChains_succ`, and chains are no longer than the index of `p`
  (`TauCeti.quarticCellChains_eq_empty`).
* **Codimension.** The stratum of a chain of length `k` has dimension `ind p - k`
  (`TauCeti.sum_finrank_add_length_add_morseIndex_quarticWellSum`): the space of unparametrized
  trajectories from `rⱼ` to `rⱼ₊₁` has dimension `ind rⱼ - ind rⱼ₊₁ - 1`
  (`TauCeti.finrank_quotient_span_one_add_one_add_morseIndex_quarticWellSum`), and the unstable
  cell of `rₖ` has dimension `ind rₖ`. So `#(quarticCellChains p k)` is the number of
  `(ind p - k)`-dimensional strata.
* **Euler characteristic.** The alternating count of the chains is
  `∑ₖ (-1)ᵏ #(quarticCellChains p k) = (-1) ^ ind p`
  (`TauCeti.sum_neg_one_pow_mul_card_quarticCellChains`), so the alternating count of the strata
  by dimension is `1`, as for a closed ball, and that of the boundary strata is `1 - (-1) ^ ind p`,
  as for a sphere of dimension `ind p - 1`. The proof chooses the first break and uses that the
  sign vectors `r` with `p ≼ r` satisfy `∑ (-1) ^ ind r = 1`
  (`TauCeti.sum_signSpecializes_neg_one_pow_card_filter_eq_zero_eq_one`), a product of one factor
  `-1 + 1 + 1 = 1` for each zero coordinate of `p`.

From the origin of `ℝ²` there are eight chains of length one and eight of length two
(`TauCeti.card_quarticCellChains_fin_two`): as many strata of dimension one and zero as an octagon,
the vertex-truncated square, has edges and vertices. From the origin of `ℝ³` there are `26`, `72`
and `48` chains of lengths one, two and three (`TauCeti.card_quarticCellChains_fin_three`), with
`48 - 72 + 26 = 2`. The chains of length one are the points `r ≻ 0`, labelling the strata
`𝓜(0, r) × Wᵘ(r)`. Through each of the six centres `r` of the faces of the cube, where `𝓜(0, r)`
is a point, pass eight chains of length two, as many as an octagon has edges; through each of the
twelve centres of the edges, four; and through each of the eight vertices, where `Wᵘ(r)` is a
point, six, as many as a hexagon has edges
(`TauCeti.card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_one`,
`TauCeti.card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_two`,
`TauCeti.card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_three`). These counts match
the f-vector and the face shapes of the cube truncated at its vertices and then at its edges.

This file is combinatorial: it labels the strata and counts them, but does not construct the
topology of the compactification, its charts or the face maps between the strata.

## Main definitions

* `TauCeti.QuarticDescends s r`: there is a nonconstant trajectory from `s` to `r` in the cube.
* `TauCeti.quarticCellChains p k`: the chains `p ≺ r₁ ≺ ⋯ ≺ rₖ`, labelling the codimension-`k`
  strata of the compactified unstable cell of `p`.

## Main results

* `TauCeti.quarticDescends_iff`: the relation in terms of connecting trajectories.
* `TauCeti.sum_finrank_add_length_add_morseIndex_quarticWellSum`: the dimension of a stratum.
* `TauCeti.sum_neg_one_pow_mul_card_quarticCellChains`: the Euler characteristic.
* `TauCeti.card_quarticCellChains_fin_two`, `TauCeti.card_quarticCellChains_fin_three`: the chain
  counts from the origin of `ℝ²` and `ℝ³`, matching the face counts of the octagon and of the cube
  truncated at its vertices and edges.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (compactified spaces of broken trajectories) and §3
  (the comparison with cellular homology, which the quartic on the cube models).
-/

public section

open Finset Module

namespace TauCeti

variable {ι : Type*}

/-! ### The descent relation -/

/-- `QuarticDescends s r`: the critical point `r` of the Euclidean quartic is distinct from `s`
and obtained from it by replacing some zero coordinates by `±1`, that is, `s` strictly specializes
`r` (`TauCeti.SignSpecializes`). These are the pairs of critical points joined by a nonconstant
trajectory in the cube (`TauCeti.quarticDescends_iff`). -/
def QuarticDescends (s r : ι → SignType) : Prop :=
  s ≠ r ∧ SignSpecializes s r

/-- The definition of `TauCeti.QuarticDescends`: `s ≠ r` specializes `r`. -/
theorem quarticDescends_iff_ne_and_signSpecializes {s r : ι → SignType} :
    QuarticDescends s r ↔ s ≠ r ∧ SignSpecializes s r :=
  Iff.rfl

instance [Fintype ι] (s r : ι → SignType) : Decidable (QuarticDescends s r) :=
  decidable_of_iff' _ quarticDescends_iff_ne_and_signSpecializes

/-- **Descent as trajectories.** There is a trajectory from `s` to `r` in the cube, and the two
critical points are distinct, exactly when `QuarticDescends s r`. -/
theorem quarticDescends_iff {s r : ι → SignType} :
    QuarticDescends s r ↔ (fun i ↦ (s i : ℝ)) ≠ (fun i ↦ (r i : ℝ)) ∧
      (quarticConnectingSet (fun i ↦ (s i : ℝ)) fun i ↦ (r i : ℝ)).Nonempty := by
  have hcast : ∀ i, (s i : ℝ) = r i ↔ s i = r i := fun i ↦ by
    cases s i <;> cases r i <;> norm_num
  rw [quarticConnectingSet_nonempty_iff, quarticDescends_iff_ne_and_signSpecializes,
    signSpecializes_iff]
  refine and_congr (not_congr ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦
    (hcast i).1 (congrFun h i)⟩) ?_
  simp only [SignType.coe_eq_neg_one_or_eq_zero_or_eq_one, implies_true, true_and]
  refine forall_congr' fun i ↦ ?_
  cases s i <;> cases r i <;> norm_num

theorem QuarticDescends.ne {s r : ι → SignType} (h : QuarticDescends s r) : s ≠ r :=
  h.1

theorem QuarticDescends.signSpecializes {s r : ι → SignType} (h : QuarticDescends s r) :
    SignSpecializes s r :=
  h.2

theorem QuarticDescends.apply_eq {s r : ι → SignType} (h : QuarticDescends s r) {i : ι}
    (hi : s i ≠ 0) : r i = s i :=
  h.2.apply_eq hi

theorem QuarticDescends.irrefl (s : ι → SignType) : ¬QuarticDescends s s :=
  fun h ↦ h.ne rfl

theorem QuarticDescends.trans {s r t : ι → SignType} (hsr : QuarticDescends s r)
    (hrt : QuarticDescends r t) : QuarticDescends s t := by
  refine ⟨fun hst ↦ ?_, hsr.2.trans hrt.2⟩
  subst hst
  exact hsr.ne (hsr.2.antisymm hrt.2)

/-- Descent is a strict order on the critical points. -/
instance : IsStrictOrder (ι → SignType) QuarticDescends where
  irrefl := QuarticDescends.irrefl
  trans _ _ _ := QuarticDescends.trans

/-- **Descent lowers the index**: the zero coordinates of `r` are zero coordinates of `s`, and some
zero coordinate of `s` is not one of `r`. -/
theorem QuarticDescends.card_lt [Fintype ι] {s r : ι → SignType} (h : QuarticDescends s r) :
    #{i | r i = 0} < #{i | s i = 0} := by
  refine card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_contra hs
    exact hs (h.apply_eq hs ▸ hi)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h.ne
    have hs : s i = 0 := by
      by_contra hs
      exact hi (h.apply_eq hs).symm
    have hr : r i = 0 := by simpa using hsub (by simpa using hs)
    exact hi (hs.trans hr.symm)

/-- Replacing a zero coordinate of a critical point `σ` of the Euclidean quartic by `±1` gives a
critical point joined to `σ` by a trajectory. -/
theorem quarticDescends_update [DecidableEq ι] {σ : ι → SignType} {i : ι} (hσ : σ i = 0)
    {a : SignType} (ha : a ≠ 0) : QuarticDescends σ (Function.update σ i a) := by
  refine quarticDescends_iff_ne_and_signSpecializes.2
    ⟨fun h ↦ ha ?_, signSpecializes_iff.2 fun j ↦ ?_⟩
  · simpa [hσ] using (congrFun h i).symm
  · by_cases hj : j = i
    · exact Or.inl (hj ▸ hσ)
    · exact Or.inr (by simp [hj])

/-- Replacing a zero coordinate of a critical point of the Euclidean quartic by `±1` lowers its
Morse index, the number of its zero coordinates, by one. -/
theorem card_filter_update_eq_zero_add_one [Fintype ι] [DecidableEq ι] {σ : ι → SignType}
    {i : ι} (hσ : σ i = 0) {a : SignType} (ha : a ≠ 0) :
    #{j | Function.update σ i a j = 0} + 1 = #{j | σ j = 0} := by
  rw [filter_update_eq_zero _ _ _ ha, card_erase_add_one (by simpa using hσ)]

/-- Conversely, a critical point `ρ` of the Euclidean quartic joined to `σ` by a trajectory, of
Morse index one less, is obtained from `σ` by replacing one zero coordinate by `±1`. -/
theorem exists_eq_update_of_quarticDescends [Fintype ι] [DecidableEq ι] {σ ρ : ι → SignType}
    (h : QuarticDescends σ ρ) (hcard : #{j | ρ j = 0} + 1 = #{j | σ j = 0}) :
    ∃ i, σ i = 0 ∧ ρ i ≠ 0 ∧ ρ = Function.update σ i (ρ i) := by
  have hsub : ({j | ρ j = 0} : Finset ι) ⊆ ({j | σ j = 0} : Finset ι) := fun j hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rcases signSpecializes_iff.1 h.signSpecializes j with h' | h'
    · exact h'
    · exact h'.trans hj
  have hsdiff : #(({j | σ j = 0} : Finset ι) \ ({j | ρ j = 0} : Finset ι)) = 1 := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨i, hi⟩ := card_eq_one.1 hsdiff
  have hmem : ∀ j, j ∈ ({j | σ j = 0} : Finset ι) \ ({j | ρ j = 0} : Finset ι) ↔ j = i := fun j ↦ by
    rw [hi, mem_singleton]
  simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨hσi, hρi⟩ := (hmem i).2 rfl
  refine ⟨i, hσi, hρi, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj]
    by_cases hσj : σ j = 0
    · have : ρ j = 0 := by
        by_contra hρj
        exact hj ((hmem j).1 ⟨hσj, hρj⟩)
      rw [this, hσj]
    · exact h.apply_eq hσj

/-! ### Chains of critical points -/

section Chains

variable [Fintype ι] [DecidableEq ι]

/-- The **strata of the compactified unstable cell** of the critical point `p` of the Euclidean
quartic in codimension `k`: the chains `[r₁, …, rₖ]` of critical points with
`p ≺ r₁ ≺ ⋯ ≺ rₖ` for `TauCeti.QuarticDescends` (`TauCeti.mem_quarticCellChains`). The chain
labels the stratum `𝓜(p, r₁) × ⋯ × 𝓜(rₖ₋₁, rₖ) × Wᵘ(rₖ)` of broken half-trajectories from `p`,
of dimension `ind p - k` (`TauCeti.sum_finrank_add_length_add_morseIndex_quarticWellSum`). -/
def quarticCellChains : (ι → SignType) → ℕ → Finset (List (ι → SignType))
  | _, 0 => {[]}
  | p, k + 1 => ({r | QuarticDescends p r} : Finset _).biUnion fun r ↦
      (quarticCellChains r k).image (r :: ·)

@[simp]
theorem quarticCellChains_zero (p : ι → SignType) : quarticCellChains p 0 = {[]} := by
  rw [quarticCellChains]

theorem quarticCellChains_succ (p : ι → SignType) (k : ℕ) :
    quarticCellChains p (k + 1) = ({r | QuarticDescends p r} : Finset _).biUnion fun r ↦
      (quarticCellChains r k).image (r :: ·) := by
  rw [quarticCellChains]

/-- The chains of length `k` from `p` are the lists `l` of length `k` with `p :: l` a chain for
`TauCeti.QuarticDescends`. -/
@[simp]
theorem mem_quarticCellChains {p : ι → SignType} {k : ℕ} {l : List (ι → SignType)} :
    l ∈ quarticCellChains p k ↔ l.length = k ∧ (p :: l).IsChain QuarticDescends := by
  induction k generalizing p l with
  | zero =>
    simp only [quarticCellChains_zero, mem_singleton, List.length_eq_zero_iff, iff_self_and]
    rintro rfl
    exact List.isChain_singleton p
  | succ k ih =>
    rw [quarticCellChains_succ]
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_image, ih]
    constructor
    · rintro ⟨r, hpr, l, ⟨hl, hrl⟩, rfl⟩
      exact ⟨by simp [hl], List.isChain_cons_cons.2 ⟨hpr, hrl⟩⟩
    · rintro ⟨hl, hpl⟩
      cases l with
      | nil => simp at hl
      | cons r l =>
        obtain ⟨hpr, hrl⟩ := List.isChain_cons_cons.1 hpl
        exact ⟨r, hpr, l, ⟨by simpa using hl, hrl⟩, rfl⟩

/-- **Choosing the first break.** A chain of length `k + 1` from `p` is a critical point `r ≻ p`
followed by a chain of length `k` from `r`. -/
theorem card_quarticCellChains_succ (p : ι → SignType) (k : ℕ) :
    #(quarticCellChains p (k + 1)) =
      ∑ r with QuarticDescends p r, #(quarticCellChains r k) := by
  rw [quarticCellChains_succ, card_biUnion]
  · exact sum_congr rfl fun r _ ↦ card_image_of_injective _ (List.cons_injective)
  · intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [disjoint_left]
    rintro _ h h'
    obtain ⟨l, _, rfl⟩ := mem_image.1 h
    obtain ⟨l', _, hl'⟩ := mem_image.1 h'
    exact hrr' (List.cons_eq_cons.1 hl').1.symm

/-- A chain from `p` is no longer than the index of `p`: there is no stratum of negative
dimension. -/
theorem quarticCellChains_eq_empty {p : ι → SignType} {k : ℕ} (hk : #{i | p i = 0} < k) :
    quarticCellChains p k = ∅ := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [quarticCellChains_succ, eq_empty_iff_forall_notMem]
    intro l hl
    obtain ⟨r, hr, hl⟩ := mem_biUnion.1 hl
    have hpr : QuarticDescends p r := by simpa using hr
    rw [ih (by have := hpr.card_lt; omega), image_empty] at hl
    exact notMem_empty l hl

omit [DecidableEq ι] in
/-- **The dimension of a stratum.** For a chain `p ≺ r₁ ≺ ⋯ ≺ rₖ`, the dimensions of the spaces of
unparametrized trajectories between consecutive critical points (the time shifts modulo constants,
`TauCeti.quarticConnectingOrbitEquiv`), plus `k`, plus the index of `rₖ`, add up to the index of
`p`, its number of zero coordinates (`TauCeti.morseIndex_quarticWellSum_signType`). So the stratum
`𝓜(p, r₁) × ⋯ × 𝓜(rₖ₋₁, rₖ) × Wᵘ(rₖ)` has codimension `k` in the unstable cell of `p`. -/
theorem sum_finrank_add_length_add_morseIndex_quarticWellSum {p : ι → SignType}
    {l : List (ι → SignType)} (hl : (p :: l).IsChain QuarticDescends) :
    ((p :: l).zipWith (fun s r : ι → SignType ↦ finrank ℝ (({i // (s i : ℝ) ≠ r i} → ℝ) ⧸
        ℝ ∙ (1 : {i // (s i : ℝ) ≠ r i} → ℝ))) l).sum + l.length +
      morseIndex quarticWellSum (fun i ↦ ((p :: l).getLast (List.cons_ne_nil p l) i : ℝ)) =
      #{i | p i = 0} := by
  rw [← morseIndex_quarticWellSum_signType]
  induction l generalizing p with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hpr, hrl⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨hne, hconn⟩ := quarticDescends_iff.1 hpr
    obtain ⟨hr, hpr'⟩ := quarticConnectingSet_nonempty_iff.1 hconn
    have hstep := finrank_quotient_span_one_add_one_add_morseIndex_quarticWellSum hr hpr' hne
    have hrest := ih hrl
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      List.getLast_cons (List.cons_ne_nil r l)] at hrest ⊢
    omega

/-- **The Euler characteristic of the compactified cell.** The alternating count of the chains
from `p` is `(-1) ^ ind p`. Equivalently, the alternating count of the strata by dimension is `1`,
as for a closed ball, and that of the boundary strata is `1 - (-1) ^ ind p`, as for a sphere of
dimension `ind p - 1`. -/
theorem sum_neg_one_pow_mul_card_quarticCellChains (p : ι → SignType) :
    ∑ k ∈ range (#{i | p i = 0} + 1), (-1 : ℤ) ^ k * #(quarticCellChains p k) =
      (-1) ^ #{i | p i = 0} := by
  suffices h : ∀ B : ℕ, ∀ p : ι → SignType, #{i | p i = 0} < B →
      ∑ k ∈ range B, (-1 : ℤ) ^ k * #(quarticCellChains p k) = (-1) ^ #{i | p i = 0} from
    h _ p (Nat.lt_succ_self _)
  intro B
  induction B with
  | zero => intro p hp; omega
  | succ B ih =>
    intro p hp
    have hsplit : (univ.filter fun r : ι → SignType ↦ SignSpecializes p r) =
        insert p (univ.filter (QuarticDescends p)) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_insert,
        quarticDescends_iff_ne_and_signSpecializes]
      by_cases hr : r = p
      · simp [hr, SignSpecializes.refl]
      · simp [hr, Ne.symm hr]
    have hsum := sum_signSpecializes_neg_one_pow_card_filter_eq_zero_eq_one p
    rw [hsplit, sum_insert (by simpa using QuarticDescends.irrefl p)] at hsum
    have hdesc : ∑ k ∈ range B, (-1 : ℤ) ^ (k + 1) * #(quarticCellChains p (k + 1)) =
        -∑ r with QuarticDescends p r, (-1 : ℤ) ^ #{i | r i = 0} := by
      simp_rw [card_quarticCellChains_succ, Nat.cast_sum, mul_sum]
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun r hr ↦ ?_
      have hpr : QuarticDescends p r := by simpa using hr
      rw [← ih r (by have := hpr.card_lt; omega), ← sum_neg_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [sum_range_succ', hdesc, pow_zero, one_mul, quarticCellChains_zero, card_singleton,
      Nat.cast_one]
    linarith

end Chains

/-! ### The square and the cube -/

/-- **The octagon count.** From the origin of `ℝ²` there are eight chains of length one and eight of
length two: as many as the edges and the vertices of an octagon, the square truncated at its
vertices, with `8 - 8 = 0`. -/
theorem card_quarticCellChains_fin_two :
    #(quarticCellChains (0 : Fin 2 → SignType) 1) = 8 ∧
      #(quarticCellChains (0 : Fin 2 → SignType) 2) = 8 := by
  decide +kernel

/-- **The truncated cube count.** From the origin of `ℝ³` there are `26` chains of length one, `72`
of length two and `48` of length three: as many as the faces, edges and vertices of the cube
truncated at its vertices and then at its edges, with `48 - 72 + 26 = 2`. -/
theorem card_quarticCellChains_fin_three :
    #(quarticCellChains (0 : Fin 3 → SignType) 1) = 26 ∧
      #(quarticCellChains (0 : Fin 3 → SignType) 2) = 72 ∧
      #(quarticCellChains (0 : Fin 3 → SignType) 3) = 48 := by
  decide +kernel

/-- **Octagon counts.** There are six points `r ≻ 0` of `Fin 3 → SignType` with one nonzero
coordinate, the centres of the faces of the cube, and eight chains of length two from the origin
pass through each of them, as many as an octagon has edges. -/
theorem card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_one :
    #{r : Fin 3 → SignType | QuarticDescends 0 r ∧ #{i | r i ≠ 0} = 1} = 6 ∧
      ∀ r : Fin 3 → SignType, QuarticDescends 0 r → #{i | r i ≠ 0} = 1 →
        #{l ∈ quarticCellChains 0 2 | r ∈ l} = 8 := by
  decide +kernel

/-- **Quadrilateral counts.** There are twelve points `r ≻ 0` of `Fin 3 → SignType` with two nonzero
coordinates, the centres of the edges of the cube, and four chains of length two from the origin
pass through each of them, as many as a quadrilateral has edges. -/
theorem card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_two :
    #{r : Fin 3 → SignType | QuarticDescends 0 r ∧ #{i | r i ≠ 0} = 2} = 12 ∧
      ∀ r : Fin 3 → SignType, QuarticDescends 0 r → #{i | r i ≠ 0} = 2 →
        #{l ∈ quarticCellChains 0 2 | r ∈ l} = 4 := by
  decide +kernel

/-- **Hexagon counts.** There are eight points `r ≻ 0` of `Fin 3 → SignType` with three nonzero
coordinates, the vertices of the cube, and six chains of length two from the origin pass through
each of them, as many as a hexagon has edges. -/
theorem card_quarticCellChains_fin_three_filter_mem_of_card_ne_zero_eq_three :
    #{r : Fin 3 → SignType | QuarticDescends 0 r ∧ #{i | r i ≠ 0} = 3} = 8 ∧
      ∀ r : Fin 3 → SignType, QuarticDescends 0 r → #{i | r i ≠ 0} = 3 →
        #{l ∈ quarticCellChains 0 2 | r ∈ l} = 6 := by
  decide +kernel

end TauCeti
