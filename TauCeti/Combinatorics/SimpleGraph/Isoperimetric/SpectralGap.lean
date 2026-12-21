/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Cheeger
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily

/-!
# The spectral characterization of expander families

The spectral gap of a `k`-regular finite graph is `k - θ₂`, where `θ₂` is its second largest
adjacency eigenvalue (`SimpleGraph.secondAdjEigenvalue`). By the Cheeger inequality
`(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`, a family of `k`-regular graphs on nonempty vertex types
whose orders tend to infinity is an expander family exactly when the spectral gaps of its members
are bounded below by one positive constant. Connectedness of the members need not be assumed: on
at least two vertices a positive spectral gap implies it.

## Main results

* `SimpleGraph.IsExpanderFamily.exists_le_sub_secondAdjEigenvalue`: the spectral gaps of an
  expander family are bounded below by one positive constant.
* `SimpleGraph.isExpanderFamily_iff_spectralGap`: the characterization of expander families by
  their spectral gaps.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Theorem 1.2.3, p. 13, and Corollary 1.2.4, p. 18.
-/

public section

open Filter

namespace SimpleGraph

variable {k : ℕ} {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]

/-- The spectral gaps `k - θ₂` of the members of an expander family of degree `k` are bounded
below by one positive constant. If the isoperimetric constants are at least `ε`, then the
spectral gaps are at least `ε² / (2k)`. -/
theorem IsExpanderFamily.exists_le_sub_secondAdjEigenvalue {X : ∀ m, SimpleGraph (V m)}
    [∀ m, DecidableRel (X m).Adj] (hX : IsExpanderFamily k X) :
    ∃ ε > 0, ∀ m, ε ≤ k - (X m).secondAdjEigenvalue := by
  obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
  have hk : (0 : ℝ) < 2 * k := by exact_mod_cast Nat.mul_pos two_pos hX.pos
  refine ⟨ε ^ 2 / (2 * k), by positivity, fun m ↦ ?_⟩
  have := (hX.connected m).nonempty
  have hle := (h m (hX.two_le_card m)).trans
    (isoperimetricConstant_bounds_of_isRegularOfDegree (hX.regular m)).2
  rw [div_le_iff₀' hk]
  exact (Real.le_sqrt' hε).1 hle

/-- **Expander families are characterized by their spectral gaps** (Davidoff–Sarnak–Valette,
Corollary 1.2.4). A family of `k`-regular graphs on nonempty vertex types, with orders tending to
infinity, is an expander family exactly when the spectral gaps `k - θ₂` of the members with at
least two vertices are bounded below by one positive constant. -/
theorem isExpanderFamily_iff_spectralGap (X : ∀ m, SimpleGraph (V m))
    [∀ m, DecidableRel (X m).Adj] (hne : ∀ m, Nonempty (V m))
    (hr : ∀ m, (X m).IsRegularOfDegree k)
    (hn : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) :
    IsExpanderFamily k X ↔
      ∃ ε > 0, ∀ m, 2 ≤ Fintype.card (V m) → ε ≤ k - (X m).secondAdjEigenvalue := by
  refine ⟨fun hX ↦ ?_, fun ⟨ε, hε, h⟩ ↦ ?_⟩
  · obtain ⟨ε, hε, h⟩ := hX.exists_le_sub_secondAdjEigenvalue
    exact ⟨ε, hε, fun m _ ↦ h m⟩
  have hh (m : ℕ) (hV : 2 ≤ Fintype.card (V m)) : ε / 2 ≤ (X m).isoperimetricConstant :=
    (div_le_div_of_nonneg_right (h m hV) zero_le_two).trans
      (isoperimetricConstant_bounds_of_isRegularOfDegree (hr m)).1
  refine ⟨fun m ↦ ?_, hr, hn, ε / 2, half_pos hε, hh⟩
  rcases lt_or_ge (Fintype.card (V m)) 2 with hV | hV
  · have : Subsingleton (V m) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    exact .of_subsingleton
  · exact ((X m).isoperimetricConstant_pos_iff_connected hV).1 ((half_pos hε).trans_le (hh m hV))

end SimpleGraph
