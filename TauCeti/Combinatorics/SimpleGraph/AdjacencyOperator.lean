/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The adjacency operator of a graph of bounded degree

Let `G` be a graph, possibly infinite, whose degrees are bounded. Its adjacency operator sends a
square-summable function `f` on the vertices to `x ↦ ∑_{y ∼ x} f y`. It is a bounded self-adjoint
operator on `ℓ²(V)`, of norm at most any bound on the degrees. For a finite graph it is the
operator of the adjacency matrix.

For an infinite graph the norm can be smaller than the degree, even when the graph is regular. The
sharper tool is the weighted Schur test: a positive weight `w` on the vertices with
`∑_{y ∼ x} w y ≤ r w x` at every vertex `x` bounds the norm by `r`.

## Main definitions

* `SimpleGraph.adjacencyCLM 𝕜 G hG`: the adjacency operator on `ℓ²(V)`.

## Main results

* `SimpleGraph.adjacencyCLM_apply`, `SimpleGraph.adjacencyCLM_apply_eq_tsum`: its values, as sums
  over the finset and over the set of neighbours.
* `SimpleGraph.norm_adjacencyCLM_le_of_sum_le`: the weighted Schur test.
* `SimpleGraph.norm_adjacencyCLM_le`: the norm is at most any bound on the degrees.
* `SimpleGraph.isSelfAdjoint_adjacencyCLM`: the adjacency operator is self-adjoint.

## References

* B. Mohar and W. Woess, *A survey on spectra of infinite graphs*, Bull. London Math. Soc. 21
  (1989), 209–234.
-/

public section

open Finset
open scoped InnerProductSpace

namespace SimpleGraph

variable {𝕜 V : Type*} [RCLike 𝕜] (G : SimpleGraph V) [G.LocallyFinite]

/-- The weighted Schur test on a finite set of vertices. -/
private theorem sum_norm_sq_sum_neighborFinset_le [DecidableEq V] {w : V → ℝ} {r : ℝ}
    (hw : ∀ x, 0 < w x) (h : ∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ r * w x) (f : V → 𝕜)
    (s : Finset V) :
    ∑ x ∈ s, ‖∑ y ∈ G.neighborFinset x, f y‖ ^ 2 ≤
      r ^ 2 * ∑ y ∈ s.biUnion (G.neighborFinset ·), ‖f y‖ ^ 2 := by
  classical
  have hr (x : V) : 0 ≤ r :=
    nonneg_of_mul_nonneg_left ((sum_nonneg fun y _ ↦ (hw y).le).trans (h x)) (hw x)
  calc ∑ x ∈ s, ‖∑ y ∈ G.neighborFinset x, f y‖ ^ 2
      ≤ ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, r * w x * (‖f y‖ ^ 2 / w y) := by
        refine sum_le_sum fun x _ ↦ ?_
        have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (G.neighborFinset x) (r := fun y ↦ ‖f y‖)
          (f := w) (g := fun y ↦ ‖f y‖ ^ 2 / w y) (fun y _ ↦ (hw y).le)
          (fun y _ ↦ div_nonneg (sq_nonneg _) (hw y).le)
          (fun y _ ↦ by rw [mul_div_cancel₀ _ (hw y).ne'])
        rw [← mul_sum]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hCS.trans ?_)
        exact mul_le_mul_of_nonneg_right (h x)
          (sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hw y).le)
    _ = ∑ y ∈ s.biUnion (G.neighborFinset ·), ∑ x ∈ s with G.Adj y x,
          r * w x * (‖f y‖ ^ 2 / w y) := by
        refine sum_comm' fun x y ↦ ?_
        simp only [mem_neighborFinset, mem_filter, mem_biUnion, G.adj_comm y x]
        exact ⟨fun hx ↦ ⟨hx, x, hx⟩, And.left⟩
    _ ≤ ∑ y ∈ s.biUnion (G.neighborFinset ·), r ^ 2 * ‖f y‖ ^ 2 := by
        refine sum_le_sum fun y _ ↦ ?_
        have hsub : ∑ x ∈ s with G.Adj y x, w x ≤ r * w y :=
          (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by simpa using (mem_filter.1 hx).2)
            fun x _ _ ↦ (hw x).le).trans (h y)
        rw [← sum_mul, ← mul_sum]
        calc r * (∑ x ∈ s with G.Adj y x, w x) * (‖f y‖ ^ 2 / w y)
            ≤ r * (r * w y) * (‖f y‖ ^ 2 / w y) := by
              have := hr y
              have := hw y
              gcongr
          _ = r ^ 2 * ‖f y‖ ^ 2 := by
              have := (hw y).ne'
              field_simp
    _ = r ^ 2 * ∑ y ∈ s.biUnion (G.neighborFinset ·), ‖f y‖ ^ 2 := (mul_sum ..).symm

private theorem sum_norm_sq_sum_neighborFinset_le_norm {w : V → ℝ} {r : ℝ} (hw : ∀ x, 0 < w x)
    (h : ∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ r * w x) (f : lp (fun _ : V ↦ 𝕜) 2)
    (s : Finset V) :
    ∑ x ∈ s, ‖∑ y ∈ G.neighborFinset x, f y‖ ^ 2 ≤ (r * ‖f‖) ^ 2 := by
  classical
  refine (G.sum_norm_sq_sum_neighborFinset_le hw h f s).trans ?_
  rw [mul_pow]
  gcongr
  exact sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) (lp.hasSum_norm_sq f)

variable {G} in
private theorem sum_one_le (hG : BddAbove (Set.range (G.degree ·))) (x : V) :
    ∑ _y ∈ G.neighborFinset x, (1 : ℝ) ≤ (sSup (Set.range (G.degree ·)) : ℕ) * 1 := by
  simpa using le_csSup hG (Set.mem_range_self x)

variable (𝕜) in
/-- The adjacency operator of a graph of bounded degree on square-summable functions on the
vertices, `(A f) x = ∑_{y ∼ x} f y`. -/
noncomputable def adjacencyCLM (hG : BddAbove (Set.range (G.degree ·))) :
    lp (fun _ : V ↦ 𝕜) 2 →L[𝕜] lp (fun _ : V ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun x ↦ ∑ y ∈ G.neighborFinset x, f y,
        memℓp_gen' (C := ((sSup (Set.range (G.degree ·)) : ℕ) * ‖f‖) ^ 2) fun s ↦ by
          simpa using G.sum_norm_sq_sum_neighborFinset_le_norm (w := 1) (fun _ ↦ one_pos)
            (sum_one_le hG) f s⟩
      map_add' f g := by ext x; simp [sum_add_distrib]
      map_smul' c f := by ext x; simp [mul_sum] }
    (sSup (Set.range (G.degree ·)) : ℕ) fun f ↦
      lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s ↦ by
        simpa using G.sum_norm_sq_sum_neighborFinset_le_norm (w := 1) (fun _ ↦ one_pos)
          (sum_one_le hG) f s

variable {G} (hG : BddAbove (Set.range (G.degree ·)))

/-- The adjacency operator sums a function over the neighbours of a vertex. -/
@[simp]
theorem adjacencyCLM_apply (f : lp (fun _ : V ↦ 𝕜) 2) (x : V) :
    G.adjacencyCLM 𝕜 hG f x = ∑ y ∈ G.neighborFinset x, f y :=
  (rfl)

/-- The adjacency operator as a sum over the neighbour set, which does not mention the finiteness
of the neighbourhoods. -/
theorem adjacencyCLM_apply_eq_tsum (f : lp (fun _ : V ↦ 𝕜) 2) (x : V) :
    G.adjacencyCLM 𝕜 hG f x = ∑' y : G.neighborSet x, f y := by
  rw [adjacencyCLM_apply, ← Finset.tsum_subtype', coe_neighborFinset]

/-- **The weighted Schur test.** If a positive weight `w` satisfies `∑_{y ∼ x} w y ≤ r w x` at
every vertex `x`, then the adjacency operator has norm at most `r`. -/
theorem norm_adjacencyCLM_le_of_sum_le {w : V → ℝ} {r : ℝ} (hr : 0 ≤ r) (hw : ∀ x, 0 < w x)
    (h : ∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ r * w x) : ‖G.adjacencyCLM 𝕜 hG‖ ≤ r :=
  ContinuousLinearMap.opNorm_le_bound _ hr fun f ↦
    lp.norm_le_of_forall_sum_le (by simp) (by positivity) fun s ↦ by
      simpa using G.sum_norm_sq_sum_neighborFinset_le_norm hw h f s

/-- The norm of the adjacency operator is at most any bound on the degrees. -/
theorem norm_adjacencyCLM_le {d : ℕ} (hd : ∀ x, G.degree x ≤ d) : ‖G.adjacencyCLM 𝕜 hG‖ ≤ d :=
  norm_adjacencyCLM_le_of_sum_le hG d.cast_nonneg (w := 1) (fun _ ↦ one_pos) fun x ↦ by
    simpa using hd x

/-- The adjacency operator sends the unit mass at a vertex to the sum of the unit masses at its
neighbours. -/
theorem adjacencyCLM_single [DecidableEq V] (x : V) (a : 𝕜) :
    G.adjacencyCLM 𝕜 hG (lp.single 2 x a) = ∑ y ∈ G.neighborFinset x, lp.single 2 y a := by
  ext z
  have h : x ∈ G.neighborFinset z ↔ z ∈ G.neighborFinset x := by
    rw [mem_neighborFinset, mem_neighborFinset, G.adj_comm]
  simp only [adjacencyCLM_apply, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single,
    Pi.single_apply, sum_ite_eq, sum_ite_eq']
  exact if_congr h rfl rfl

/-- The adjacency operator is self-adjoint. -/
theorem isSelfAdjoint_adjacencyCLM : IsSelfAdjoint (G.adjacencyCLM 𝕜 hG) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext f x
  have h (g : lp (fun _ : V ↦ 𝕜) 2) (y : V) : g y = ⟪lp.single 2 y (1 : 𝕜), g⟫_𝕜 := by
    simp [lp.inner_single_left]
  rw [h, ContinuousLinearMap.adjoint_inner_right, adjacencyCLM_single, sum_inner,
    adjacencyCLM_apply]
  exact sum_congr rfl fun y _ ↦ (h f y).symm

end SimpleGraph
