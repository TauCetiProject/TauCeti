/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Whitney approximation with control of the graph

Let `f : M → N` be a continuous map from a compact manifold to a manifold without boundary points,
and let `W` be an open neighbourhood of its graph in `M × N`. This file shows that `f` is homotopic
to a smooth map through maps with graph in `W`. Since such sets of maps form a basis of
neighbourhoods of `f` in the compact-open topology, this is the density of the smooth maps in
`C(M, N)`, in the form used for charts of spaces of maps, which are defined on the maps with graph
in an open subset of `M × N`.

## Main results

* `ContinuousMap.setOf_forall_prodMk_mem_mem_nhdsSet_diagonal`: a neighbourhood of the graph of a
  continuous map gives a neighbourhood of the diagonal of the target.
* `ContinuousMap.exists_contMDiff_homotopy_forall_prodMk_mem`: Whitney approximation with graph in a
  prescribed neighbourhood of the graph of `f`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Theorem 6.26.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ContinuousMap

/-- Let `W` be an open neighbourhood of the graph of a continuous map `f` from a compact space to a
Hausdorff space. The pairs `(z, y)` such that `(x, z) ∈ W` for all `x` with `f x = y` form a
neighbourhood of the diagonal. -/
theorem setOf_forall_prodMk_mem_mem_nhdsSet_diagonal {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) {W : Set (X × Y)}
    (hW : IsOpen W) (hf : ∀ x, (x, f x) ∈ W) :
    {q : Y × Y | ∀ x, f x = q.2 → (x, q.1) ∈ W} ∈ 𝓝ˢ (diagonal Y) := by
  -- The complement is the projection of a closed subset of `X × (Y × Y)`.
  have hC : IsClosed {p : X × (Y × Y) | f p.1 = p.2.2 ∧ (p.1, p.2.1) ∈ Wᶜ} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (hW.isClosed_compl.preimage (f := fun p : X × (Y × Y) ↦ (p.1, p.2.1)) (by fun_prop))
  refine mem_nhdsSet_iff_exists.2 ⟨_, (isClosedMap_snd_of_compactSpace _ hC).isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, z⟩ (hyz : y = z) ⟨⟨x, _⟩, ⟨hx, hxW⟩, rfl⟩
    exact hxW ((hx.trans hyz.symm : f x = y) ▸ hf x)
  · intro q hq x hx
    by_contra hxW
    exact hq ⟨(x, q), ⟨hx, hxW⟩, rfl⟩

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]

variable (I J) in
/-- **Whitney approximation with control of the graph.** Let `f` be a continuous map from a compact
Hausdorff manifold, possibly with corners, into a Hausdorff manifold without boundary points, and
let `W` be an open neighbourhood of its graph. Then `f` is homotopic to a `C^n` map through maps
with graph in `W`. -/
theorem exists_contMDiff_homotopy_forall_prodMk_mem (n : ℕ∞) (f : C(M, N)) {W : Set (M × N)}
    (hW : IsOpen W) (hf : ∀ x, (x, f x) ∈ W) :
    ∃ g : C(M, N), ContMDiff I J n g ∧ ∃ F : f.Homotopy g, ∀ t x, (x, F (t, x)) ∈ W := by
  obtain ⟨g, hg, F, hF⟩ := f.exists_contMDiff_homotopyRel_of_isCompact_closure_range (I := I)
    (J := J) n (isCompact_range f.continuous).closure isClosed_empty (U := ∅) (by simp)
    contMDiffOn_empty (f.setOf_forall_prodMk_mem_mem_nhdsSet_diagonal hW hf)
  exact ⟨g, hg, F.toHomotopy, fun t x ↦ hF t x x rfl⟩

end ContinuousMap
