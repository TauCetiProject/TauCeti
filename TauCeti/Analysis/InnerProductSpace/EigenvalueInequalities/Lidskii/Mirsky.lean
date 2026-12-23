/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii.Basic

/-!
# The Lidskii–Mirsky inequalities in unitarily invariant seminorms

For symmetric operators `T` and `S` on an `n`-dimensional inner product space, with eigenvalues
`λ↓(T)` and `λ↓(S)` in decreasing order and `λ↑(S)` in increasing order, and for every unitarily
invariant seminorm `N` with symmetric gauge `g = N.gauge`,
`g(λ↓(T) - λ↓(S)) ≤ N(T - S) ≤ g(λ↓(T) - λ↑(S))`.

Both bounds come from majorization. A symmetric operator `A` is the diagonal sum
`∑ᵢ λᵢ(A) eᵢ ⊗ eᵢ` over an orthonormal eigenbasis, so `N A = g(λ(A))`; and a symmetric gauge,
being convex and invariant under permutations, is bounded on the convex hull of the permutations
of a tuple by its value at the tuple. For the lower bound, Lidskii's theorem places
`λ↓(T) - λ↓(S)` in the convex hull of the permutations of `λ(T - S)`. For the upper bound, Ky Fan's
inequality `∑_{i<k} λᵢ(T + S') ≤ ∑_{i<k} λᵢ(T) + ∑_{i<k} λᵢ(S')` for `S' = -S`, whose decreasing
eigenvalues are `-λ↑(S)`, places `λ(T - S)` in the convex hull of the permutations of
`λ↓(T) - λ↑(S)`.

## Main result

* `LinearMap.IsSymmetric.gauge_eigenvalues_sub_le`: the two-sided Lidskii–Mirsky bound.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem III.4.4
  and Theorem IV.3.4.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59.
-/

public section

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ}

namespace LinearMap.IsSymmetric

variable {T S : E →ₗ[𝕜] E}

/-- **The Lidskii–Mirsky inequalities in unitarily invariant seminorms.** For symmetric `T` and
`S` and every unitarily invariant seminorm `N` with symmetric gauge `g = N.gauge`,
`g(λ↓(T) - λ↓(S)) ≤ N(T - S) ≤ g(λ↓(T) - λ↑(S))`, the gauge being indexed by
`min (dim E) (dim E) = n`. -/
theorem gauge_eigenvalues_sub_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 E E) :
    let e : Fin (min (finrank 𝕜 E) (finrank 𝕜 E)) ≃ Fin n := finCongr (by simp [hn])
    N.gauge (fun i ↦ hT.eigenvalues hn (e i) - hS.eigenvalues hn (e i)) ≤ N (T - S) ∧
      N (T - S) ≤ N.gauge (fun i ↦ hT.eigenvalues hn (e i) - hS.eigenvalues hn (e i).rev) := by
  intro e
  -- The gauge reindexed to `Fin n`.
  have hg := N.isSymmetricGauge_gauge.comp_funLeft e
  have hge (x : Fin n → ℝ) : N.gauge (fun i ↦ x (e i)) =
      (N.gauge.comp (LinearMap.funLeft ℝ ℝ e)) x := rfl
  rw [N.map_eq_gauge_eigenvalues (hT.sub hS) hn e, hge]
  exact ⟨(hge fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i).trans_le
      (hg.apply_le_of_mem_convexHull (hT.eigenvalues_sub_mem_convexHull hS hn)),
    (hg.apply_le_of_mem_convexHull (hT.eigenvalues_sub_mem_convexHull_sub_rev hS hn)).trans_eq
      (hge fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev).symm⟩

end LinearMap.IsSymmetric
