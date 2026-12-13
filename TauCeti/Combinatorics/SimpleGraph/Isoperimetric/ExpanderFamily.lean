/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Diameter

/-!
# Expander families

An expander family of degree `k` is a sequence `X m` of connected `k`-regular finite simple
graphs whose orders tend to infinity and whose isoperimetric constants `h(X m)` are bounded below
by one `ε > 0`. These graphs are sparse, since the degree stays fixed while the number of
vertices grows, and yet every set of at most half of the vertices has a proportional number of
edges leaving it.

## Main definitions

* `SimpleGraph.IsExpanderFamily k X`: the family `X` is an expander family of degree `k`.

## Main results

* `SimpleGraph.IsExpanderFamily.pos`: an expander family has positive degree.
* `SimpleGraph.IsExpanderFamily.two_le_card`: every member has at least two vertices.
* `SimpleGraph.IsExpanderFamily.exists_diam_le`: expander families have logarithmic diameter:
  for one `ε > 0`, every member on `n` vertices has diameter at most
  `2 log n / log (1 + ε / k)`.
* `SimpleGraph.not_isExpanderFamily_cycleGraph`: the cycles are not an expander family, since
  `h(Cₙ) = 2/⌊n/2⌋` tends to `0`.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Math. Soc. Student Texts 55, Cambridge University Press (2003),
  Definition 1.2.2.
* M. Krebs and A. Shaheen, *Expander Families and Cayley Graphs: A Beginner's Guide*, Oxford
  University Press (2011), Corollary 4.8, p. 98.
-/

public section

open Filter

namespace SimpleGraph

/-- An expander family of degree `k`: a sequence `X m` of connected `k`-regular finite simple
graphs whose orders tend to infinity and whose isoperimetric constants are bounded below by one
`ε > 0` on the members with at least two vertices (on fewer vertices the isoperimetric constant
is the junk value `0`; by `SimpleGraph.IsExpanderFamily.two_le_card` no member has fewer). -/
structure IsExpanderFamily (k : ℕ) {V : ℕ → Type*} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (X : ∀ m, SimpleGraph (V m)) [∀ m, DecidableRel (X m).Adj] :
    Prop where
  /-- Every member is connected. -/
  connected (m : ℕ) : (X m).Connected
  /-- Every member is `k`-regular. -/
  regular (m : ℕ) : (X m).IsRegularOfDegree k
  /-- The orders of the members tend to infinity. -/
  tendsto_card : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop
  /-- The isoperimetric constants are bounded below by one positive constant. -/
  exists_pos_le : ∃ ε > 0, ∀ m, 2 ≤ Fintype.card (V m) → ε ≤ (X m).isoperimetricConstant

namespace IsExpanderFamily

variable {k : ℕ} {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
  {X : ∀ m, SimpleGraph (V m)} [∀ m, DecidableRel (X m).Adj]

/-- An expander family has positive degree: a member with two vertices has `0 < ε ≤ h ≤ k`. -/
theorem pos (hX : IsExpanderFamily k X) : 0 < k := by
  obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
  obtain ⟨m, hm⟩ := (hX.tendsto_card.eventually_ge_atTop 2).exists
  have : Nonempty (V m) := Fintype.card_pos_iff.1 (by omega)
  have hle := (X m).isoperimetricConstant_le_degree Classical.ofNonempty
  rw [hX.regular m] at hle
  exact_mod_cast hε.trans_le ((h m hm).trans hle)

/-- Every member of an expander family has at least two vertices: it is connected, hence
nonempty, and a vertex has a neighbour since the degree is positive. -/
theorem two_le_card (hX : IsExpanderFamily k X) (m : ℕ) : 2 ≤ Fintype.card (V m) := by
  obtain ⟨v⟩ := (hX.connected m).nonempty
  have hv : 0 < (X m).degree v := hX.regular m v ▸ hX.pos
  obtain ⟨w, hw⟩ := (X m).degree_pos_iff_exists_adj v |>.1 hv
  exact Fintype.one_lt_card_iff.2 ⟨v, w, hw.ne⟩

/-- **Expander families have logarithmic diameter.** For an expander family of degree `k` there
is one `ε > 0` such that every member on `n` vertices has diameter at most
`2 log n / log (1 + ε / k)`. -/
theorem exists_diam_le (hX : IsExpanderFamily k X) :
    ∃ ε > 0, ∀ m, ((X m).diam : ℝ) ≤
      2 * Real.log (Fintype.card (V m)) / Real.log (1 + ε / k) := by
  obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
  refine ⟨ε, hε, fun m ↦ ?_⟩
  have : Nonempty (V m) := (hX.connected m).nonempty
  have hmax := (hX.regular m).maxDegree_eq
  have := (X m).diam_le_of_le_isoperimetricConstant hε (h m (hX.two_le_card m))
  rwa [hmax] at this

end IsExpanderFamily

/-- **The cycles are not an expander family.** The cycles `Cₙ`, `n ≥ 3`, are connected and
`2`-regular with orders tending to infinity, but `h(Cₙ) = 2/⌊n/2⌋` tends to `0`. -/
theorem not_isExpanderFamily_cycleGraph :
    ¬IsExpanderFamily 2 fun m ↦ cycleGraph (m + 3) := by
  rintro ⟨-, -, -, ε, hε, h⟩
  -- Take a cycle `C_{2N+3}` with `N ≥ 2/ε`; then `ε ≤ h(C_{2N+3}) = 2/(N + 1) < ε`.
  set N := ⌈2 / ε⌉₊
  have hN : 2 / ε ≤ N := Nat.le_ceil _
  have hh := h (2 * N) (by simp)
  rw [isoperimetricConstant_cycleGraph (by omega), show (2 * N + 3) / 2 = N + 1 by omega,
    le_div_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ hε] at hN
  push_cast at hh
  linarith

end SimpleGraph
