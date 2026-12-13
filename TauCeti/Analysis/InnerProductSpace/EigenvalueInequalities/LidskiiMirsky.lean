/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.Lidskii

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

## Main results

* `TauCeti.UnitarilyInvariantSeminorm.map_eq_gauge_eigenvalues`: `N A = g(λ(A))` for symmetric
  `A`.
* `LinearMap.IsSymmetric.eigenvalues_sub_mem_convexHull_sub_rev`: `λ(T - S)` lies in the convex
  hull of the permutations of `λ↓(T) - λ↑(S)`.
* `LinearMap.IsSymmetric.gauge_eigenvalues_sub_le`: the two-sided Lidskii–Mirsky bound.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Theorem III.4.4
  and Theorem IV.3.4.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59.
-/

public section

open Module Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ}

/-- A symmetric gauge is bounded on the convex hull of the permutations of `y` by its value at
`y`. -/
private theorem Seminorm.IsSymmetricGauge.apply_le_of_mem_convexHull {p : Seminorm ℝ (Fin n → ℝ)}
    (hp : p.IsSymmetricGauge) {x y : Fin n → ℝ}
    (h : x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ y ∘ σ)) : p x ≤ p y :=
  convexHull_min (Set.range_subset_iff.2 fun σ ↦ (hp.map_comp_perm σ y).le)
    (hp.isSymmetricConvex_setOf_le (p y)).convex h

namespace TauCeti.UnitarilyInvariantSeminorm

/-- **Gauge representation by eigenvalues.** A unitarily invariant seminorm `N` takes at a
symmetric operator `A` the value of its symmetric gauge at the decreasing eigenvalues of `A`,
reindexed along `min (dim E) (dim E) = n`. -/
theorem map_eq_gauge_eigenvalues (N : UnitarilyInvariantSeminorm 𝕜 E E) {A : E →ₗ[𝕜] E}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n)
    (e : Fin (min (finrank 𝕜 E) (finrank 𝕜 E)) ≃ Fin n) :
    N A = N.gauge fun i ↦ hA.eigenvalues hn (e i) := by
  have hv : Orthonormal 𝕜 fun i ↦ hA.eigenvectorBasis hn (e i) :=
    (hA.eigenvectorBasis hn).orthonormal.comp _ e.injective
  rw [N.gauge_apply hv hv]
  congr 1
  conv_lhs => rw [← hA.cfc_id, hA.cfc_eq_sum hn]
  exact (e.sum_comp fun j ↦ ((hA.eigenvalues hn j : ℝ) : 𝕜) •
    (InnerProductSpace.rankOne 𝕜 (hA.eigenvectorBasis hn j)
      (hA.eigenvectorBasis hn j) : E →ₗ[𝕜] E)).symm

end TauCeti.UnitarilyInvariantSeminorm

namespace LinearMap.IsSymmetric

variable {T S : E →ₗ[𝕜] E}

/-- The eigenvalues of a sum add up: `∑ᵢ λᵢ(T + S) = ∑ᵢ λᵢ(T) + ∑ᵢ λᵢ(S)`. -/
private theorem sum_eigenvalues_add (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    ∑ i, (hT.add hS).eigenvalues hn i = ∑ i, hT.eigenvalues hn i + ∑ i, hS.eigenvalues hn i := by
  rw [← (hT.add hS).re_trace_eq_sum_eigenvalues hn, ← hT.re_trace_eq_sum_eigenvalues hn,
    ← hS.re_trace_eq_sum_eigenvalues hn, map_add, map_add]

/-- **Ky Fan's majorization in convex-hull form.** The decreasing eigenvalues of `T - S` lie in
the convex hull of the permutations of `λ↓(T) - λ↑(S)`, where `λ↑(S)ᵢ = λ↓(S)_{n-1-i}`. -/
theorem eigenvalues_sub_mem_convexHull_sub_rev (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank 𝕜 E = n) :
    (hT.sub hS).eigenvalues hn ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦
      (fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev) ∘ σ) := by
  -- Write `T - S = T + (-S)`; the decreasing eigenvalues of `-S` are `-λ↑(S)`.
  have hw : (fun i ↦ hT.eigenvalues hn i - hS.eigenvalues hn i.rev) =
      hT.eigenvalues hn + hS.neg.eigenvalues hn := by
    ext i
    rw [Pi.add_apply, hS.eigenvalues_neg hn, sub_eq_add_neg]
  have hx : (hT.sub hS).eigenvalues hn = (hT.add hS.neg).eigenvalues hn :=
    eigenvalues_congr (sub_eq_add_neg T S) _ _ hn
  rw [hw, hx, TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone
    (w := hT.eigenvalues hn + hS.neg.eigenvalues hn)
    ((hT.eigenvalues_antitone hn).add (hS.neg.eigenvalues_antitone hn))
    ((hT.add hS.neg).eigenvalues_antitone hn)]
  refine ⟨fun k ↦ ?_, by rw [sum_eigenvalues_add hT hS.neg hn, ← sum_add_distrib]; rfl⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (_ + _), TauCeti.prefixSum_add,
    TauCeti.prefixSum_eq_sum_castLE (min_le_right k n),
    TauCeti.prefixSum_eq_sum_castLE (min_le_right k n) (hT.eigenvalues hn)]
  exact hT.sum_eigenvalues_add_le hS.neg hn (Fin.strictMono_castLE _)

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
