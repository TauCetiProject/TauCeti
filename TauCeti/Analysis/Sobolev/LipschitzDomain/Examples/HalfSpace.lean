/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Epigraph
public import TauCeti.Analysis.Sobolev.W1p.DisjointBalls
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-!
# The half-space is a Lipschitz domain without Rellich compactness

The half-space `H = {x | a < x₀}` of the Euclidean product `ℝ × E`
(`TauCeti.normalHalfSpace a`) satisfies the Lipschitz-domain predicate at every frontier point,
with the constant graph function `a` and Lipschitz constant zero
(`TauCeti.isLipschitzDomainWith_normalHalfSpace`). But it is unbounded, and the theorems on
bounded Lipschitz domains fail for it. This file shows that Rellich compactness fails: for every
`1 ≤ p ≤ ∞` the value map `W^{1,p}(H) → Lᵖ(H)` is not a compact operator
(`TauCeti.W1p.not_isCompactOperator_value_normalHalfSpace`), and neither is the value map
`W^{1,p}_0(H) → Lᵖ(H)` (`TauCeti.W1p0.not_isCompactOperator_valueL_normalHalfSpace`). So the
boundedness hypothesis of Rellich–Kondrachov on Lipschitz domains,
`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith`, cannot be dropped, nor can the
one of `TauCeti.W1p0.isCompactOperator_valueL`. Since the Lipschitz predicate holds, the failure
also shows that `H` is not bounded (`TauCeti.not_isBounded_normalHalfSpace`).

The half-space contains the pairwise disjoint unit balls centred at the points `(a + 2k + 1, 0)`,
`k ∈ ℕ`, so this is an instance of
`TauCeti.W1p.not_isCompactOperator_value_of_pairwise_disjoint`: one bump translated to these
centres gives a bounded sequence in `W^{1,p}(H)` whose terms are pairwise a fixed distance apart
in `Lᵖ(H)`. The construction translates along the normal direction, so it works in every
dimension, including the half-line `(a, ∞)` when `E` is trivial.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  Chapter 6.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.7, Theorem 1.
-/

public section

noncomputable section

namespace TauCeti

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The centre `(a + 2k + 1, 0)` of the `k`-th unit ball inside the half-space `{a < x₀}`. -/
private def halfSpaceCentre (a : ℝ) (k : ℕ) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (a + 2 * k + 1, 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The unit ball about `(a + 2k + 1, 0)` lies in the half-space `{a < x₀}`. -/
private theorem ball_halfSpaceCentre_subset (a : ℝ) (k : ℕ) :
    ball (halfSpaceCentre (E := E) a k) 1 ⊆ normalHalfSpace (E := E) a := by
  intro z hz
  have h : |z.fst - (a + 2 * k + 1)| < 1 :=
    (WithLp.dist_fst_le z (halfSpaceCentre a k)).trans_lt hz
  rw [abs_lt] at h
  rw [SetLike.mem_coe, mem_normalHalfSpace]
  linarith [h.1, k.cast_nonneg (α := ℝ)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The unit balls about the points `(a + 2k + 1, 0)` are pairwise disjoint. -/
private theorem pairwise_disjoint_ball_halfSpaceCentre (a : ℝ) :
    Pairwise (Disjoint on fun k => ball (halfSpaceCentre (E := E) a k) 1) := by
  intro i j hij
  refine ball_disjoint_ball (le_trans ?_ (WithLp.dist_fst_le _ _))
  change 1 + 1 ≤ |(a + 2 * i + 1) - (a + 2 * j + 1)|
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_sub_comm]
      exact (by linarith : (1 : ℝ) ≤ j - i).trans (le_abs_self _)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact (by linarith : (1 : ℝ) ≤ i - j).trans (le_abs_self _)
  have : a + 2 * i + 1 - (a + 2 * j + 1) = 2 * ((i : ℝ) - j) := by ring
  rw [this, abs_mul, abs_two]
  linarith

/-- **Rellich compactness fails on the half-space.** For every `1 ≤ p ≤ ∞`, the value map
`W^{1,p}(H) → Lᵖ(H)` on the half-space `H = {x | a < x₀}` of `ℝ × E` is not a compact operator,
although `H` is a Lipschitz domain (`TauCeti.isLipschitzDomainWith_normalHalfSpace`). -/
theorem W1p.not_isCompactOperator_value_normalHalfSpace (a : ℝ) :
    ¬ IsCompactOperator
      (W1p.value (mu := volume) (Omega := normalHalfSpace (E := E) a) (p := p)) :=
  W1p.not_isCompactOperator_value_of_pairwise_disjoint one_pos (ball_halfSpaceCentre_subset a)
    (pairwise_disjoint_ball_halfSpaceCentre a)

/-- **Rellich compactness fails for `W^{1,p}_0` on the half-space.** For every `1 ≤ p ≤ ∞`, the
value map `W^{1,p}_0(H) → Lᵖ(H)` on the half-space `H = {x | a < x₀}` of `ℝ × E` is not a compact
operator. -/
theorem W1p0.not_isCompactOperator_valueL_normalHalfSpace (a : ℝ) :
    ¬ IsCompactOperator
      (W1p0.valueL (mu := volume) (Omega := normalHalfSpace (E := E) a) (p := p)) :=
  W1p0.not_isCompactOperator_valueL_of_pairwise_disjoint one_pos (ball_halfSpaceCentre_subset a)
    (pairwise_disjoint_ball_halfSpaceCentre a)

/-- **The half-space is unbounded.** The half-space `{x | a < x₀}` of `ℝ × E` is not a bounded
set. -/
theorem not_isBounded_normalHalfSpace (a : ℝ) :
    ¬ IsBounded (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) := fun hb =>
  -- A bounded half-space would be a bounded Lipschitz domain, on which Rellich compactness holds.
  W1p.not_isCompactOperator_value_normalHalfSpace (p := 1) a
    (W1p.isCompactOperator_value_of_isLipschitzDomainWith
      (isLipschitzDomainWith_normalHalfSpace a) hb)

end TauCeti
