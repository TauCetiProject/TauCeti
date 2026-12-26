/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.FairDivision.CutSet
import TauCeti.Combinatorics.TopologicalCombinatorics.Sperner
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

/-!
# Envy-free division of the cake

A division of the cake `[0, 1)` among `n + 1` players is a cut-set `x ∈ simplex (Fin (n + 1))`
together with a permutation `π` of `Fin (n + 1)`: player `p` receives the piece `piece x (π p)`.
It is *envy-free* when every player likes its own piece at least as much as every other piece.

The general theorem is stated for preferences, not measures: `pref p x` is the set of pieces that
player `p` prefers at the cut-set `x`, ties being allowed. If the set of cut-sets at which a player
prefers a given piece is closed, and every player prefers, at every cut-set, some piece of positive
length (the players are *hungry*), then at some cut-set the players prefer pairwise different
pieces. For measures that are finite and have no atoms on the cake, taking for `pref p x` the
pieces of greatest value for player `p` gives envy-free division into intervals. Neither
normalisation nor positivity of the measures on intervals is needed.

The proof is Simmons' argument as presented by Su. On the grid `simplexGrid n (N + 1)` of the
staircase subdivision of the simplex, every player labels each grid point `y` by a piece it
prefers at the cut-set `y / (N + 1)` and that has positive length there; this is a Sperner
labelling. Sperner's lemma with owners
(`TauCeti.TopologicalCombinatorics.exists_close_bijective_labels`) gives `n + 1` grid points, one
for each player, within one step of each other in every coordinate, at which the players' labels
are pairwise different. Some permutation of the pieces occurs for infinitely many `N`, and along
those `N` a subsequence of the cut-sets converges by compactness of the simplex; the closedness of
the preferences passes the preferred pieces to the limit.

## Main results

* `TauCeti.FairDivision.exists_envyFree_of_closed_hungry`: closed, hungry preferences admit a
  cut-set at which the players prefer pairwise different pieces.
* `TauCeti.FairDivision.exists_envyFree_intervals`: for `n + 1` measures, each finite and without
  atoms on `[0, 1)`, some division of the cake into intervals is envy-free.

## References

* F. E. Su, *Rental harmony: Sperner's lemma in fair division*, Amer. Math. Monthly 106 (1999),
  930–942, §3 (the theorem and its proof) and §4; in the copy on the author's page at Harvey
  Mudd College, the theorem is on p. 6, its proof on pp. 6–7 and §4 on pp. 7–8.
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017,
  Theorem 11.1.7 and Corollary 11.1.8, pp. 196–198.
-/

public section

open Set Filter Topology MeasureTheory TauCeti.TopologicalCombinatorics
open scoped ENNReal

namespace TauCeti.FairDivision

variable {n : ℕ}

/-- The discrete step: on the grid `simplexGrid n (N + 1)`, hungry players prefer pairwise
different pieces at `n + 1` cut-sets, one for each player, that lie within `1 / (N + 1)` of each
other in every coordinate. -/
private theorem exists_close_forall_mem_pref
    {pref : Fin (n + 1) → (Fin (n + 1) → ℝ) → Set (Fin (n + 1))}
    (hhungry : ∀ p, ∀ x ∈ simplex (Fin (n + 1)), ∃ k ∈ pref p x, 0 < x k) (N : ℕ) :
    ∃ y : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ p, y p ∈ simplex (Fin (n + 1))) ∧
      (∀ p q i, |y p i - y q i| ≤ 1 / ((N : ℝ) + 1)) ∧
      ∃ π : Equiv.Perm (Fin (n + 1)), ∀ p, π p ∈ pref p (y p) := by
  choose! L hLpref hLpos using hhungry
  -- The cut-set of a grid point `z` of `simplexGrid n (N + 1)` is `z / (N + 1)`.
  let c : (Fin (n + 1) → ℤ) → Fin (n + 1) → ℝ := fun z i ↦ (z i : ℝ) / ((N : ℝ) + 1)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := N.cast_add_one_pos
  have hc (z) (hz : z ∈ simplexGrid n (N + 1)) : c z ∈ simplex (Fin (n + 1)) := by
    obtain ⟨h0, hsum⟩ := mem_simplexGrid.1 hz
    refine mem_simplex_iff.2 ⟨fun i ↦ div_nonneg (Int.cast_nonneg (h0 i)) hN.le, ?_⟩
    rw [← Finset.sum_div, ← Int.cast_sum, hsum, div_eq_one_iff_eq hN.ne']
    norm_cast
  have hS (p) : IsSpernerLabelling n (N + 1) fun z ↦ L p (c z) :=
    isSpernerLabelling_iff.2 fun z hz h0 ↦ by
      have h := hLpos p (c z) (hc z hz)
      simp [c, h0] at h
  obtain ⟨z, hz, hclose, hbij⟩ := exists_close_bijective_labels hS
  refine ⟨fun p ↦ c (z p), fun p ↦ hc _ (hz p), fun p q i ↦ ?_, Equiv.ofBijective _ hbij,
    fun p ↦ hLpref p _ (hc _ (hz p))⟩
  rw [← sub_div, abs_div, abs_of_pos hN]
  gcongr
  exact_mod_cast hclose p q i

/-- **Envy-free cut-sets for closed, hungry preferences** (Simmons, Su): let `pref p x` be the set
of pieces that player `p` prefers at the cut-set `x`. Assume that the set of cut-sets at which
player `p` prefers piece `k` is closed, and that at every cut-set every player prefers some piece
of positive length. Then at some cut-set `x` the players prefer pairwise different pieces: there
is a permutation `π` with `π p ∈ pref p x` for every player `p`. -/
theorem exists_envyFree_of_closed_hungry
    {pref : Fin (n + 1) → (Fin (n + 1) → ℝ) → Set (Fin (n + 1))}
    (hclosed : ∀ p k, IsClosed {x ∈ simplex (Fin (n + 1)) | k ∈ pref p x})
    (hhungry : ∀ p, ∀ x ∈ simplex (Fin (n + 1)), ∃ k ∈ pref p x, 0 < x k) :
    ∃ x ∈ simplex (Fin (n + 1)), ∃ π : Equiv.Perm (Fin (n + 1)), ∀ p, π p ∈ pref p x := by
  choose y hy hclose π hπ using exists_close_forall_mem_pref hhungry
  -- Some permutation `σ` occurs at infinitely many grids; `e` enumerates them.
  obtain ⟨σ, hσ⟩ := Finite.exists_infinite_fiber π
  have hinf : (Set.ofPred fun N ↦ π N = σ).Infinite := Set.infinite_coe_iff.1 hσ
  set e := Nat.nth fun N ↦ π N = σ
  have he : StrictMono e := Nat.nth_strictMono hinf
  have heσ (k : ℕ) : π (e k) = σ := Nat.nth_mem_of_infinite hinf k
  -- Along a further subsequence the cut-sets of player `0` converge, by compactness.
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_simplex _).tendsto_subseq fun k ↦ hy (e k) 0
  refine ⟨x, hx, σ, fun p ↦ ?_⟩
  -- The cut-sets of player `p` lie within `1 / (N + 1)` of those of player `0`, so they converge
  -- to the same limit, and the closedness of the preferences passes `σ p` to it.
  have hlimp : Tendsto (fun k ↦ y (e (φ k)) p) atTop (𝓝 x) := by
    refine hlim.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / ((e (φ k) : ℝ) + 1))).2
        fun i ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (he.comp hφ).tendsto_atTop))
    rw [Real.dist_eq]
    exact hclose _ 0 p i
  exact ((hclosed p (σ p)).mem_of_tendsto hlimp
    (Eventually.of_forall fun k ↦ ⟨hy _ p, heσ (φ k) ▸ hπ _ p⟩)).2

/-- **Envy-free division into intervals**: for `n + 1` measures on `ℝ`, each finite on the cake
`[0, 1)` and giving no point of it positive mass, there are a cut-set `x` and a permutation `π`
such that no player values another player's piece above its own. -/
theorem exists_envyFree_intervals {μ : Fin (n + 1) → Measure ℝ}
    (hfin : ∀ p, μ p (Ico 0 1) ≠ ∞) (hatom : ∀ p, ∀ t ∈ Ico (0 : ℝ) 1, μ p {t} = 0) :
    ∃ x ∈ simplex (Fin (n + 1)), ∃ π : Equiv.Perm (Fin (n + 1)),
      ∀ p q, μ p (piece x (π q)) ≤ μ p (piece x (π p)) := by
  have hs : IsClosed (simplex (Fin (n + 1))) := (isCompact_simplex _).isClosed
  -- Every player prefers the pieces it values most; these preferences are closed, since piece
  -- values are continuous on the simplex.
  have hclosed (p k : Fin (n + 1)) :
      IsClosed {x ∈ simplex (Fin (n + 1)) | ∀ j, μ p (piece x j) ≤ μ p (piece x k)} := by
    have h := isClosed_iInter fun j ↦ hs.isClosed_le
      (continuousOn_measure_piece (hfin p) (hatom p) j)
      (continuousOn_measure_piece (hfin p) (hatom p) k)
    convert hs.inter h using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, fun j ↦ ⟨h.1, h.2 j⟩⟩, fun h ↦ ⟨h.1, fun j ↦ (h.2 j).2⟩⟩
  -- They are hungry: a most valuable piece either has positive length, or every piece has value
  -- `0` and a piece of positive length, which exists since the lengths add up to `1`, is most
  -- valuable too.
  have hhungry (p : Fin (n + 1)) (x) (hx : x ∈ simplex (Fin (n + 1))) :
      ∃ k, (∀ j, μ p (piece x j) ≤ μ p (piece x k)) ∧ 0 < x k := by
    obtain ⟨k, -, hk⟩ :=
      Finset.univ.exists_max_image (fun j ↦ μ p (piece x j)) Finset.univ_nonempty
    by_cases hxk : 0 < x k
    · exact ⟨k, fun j ↦ hk j (Finset.mem_univ j), hxk⟩
    obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := 0) (g := x)
      (by simp [(mem_simplex_iff.1 hx).2])
    refine ⟨l, fun j ↦ ?_, hl⟩
    rw [nonpos_iff_eq_zero.1 ((hk j (Finset.mem_univ j)).trans
      (measure_piece_of_nonpos (μ p) (not_lt.1 hxk)).le)]
    exact zero_le
  obtain ⟨x, hx, π, hπ⟩ := exists_envyFree_of_closed_hungry
    (pref := fun p x ↦ {k | ∀ j, μ p (piece x j) ≤ μ p (piece x k)}) hclosed hhungry
  exact ⟨x, hx, π, fun p q ↦ hπ p (π q)⟩

end TauCeti.FairDivision
