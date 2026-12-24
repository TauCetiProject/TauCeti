/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Constancy
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace

/-!
# Checks for the constancy theorem

* *Top dimension.* For `k = dim E` a stationary `k`-varifold on a connected open set `W` has weight
  a constant multiple of Lebesgue measure on `W` (`exists_weight_eq_smul_volume`).
* *Affine planes.* A stationary `k`-varifold on `E` whose weight is supported in a `k`-dimensional
  affine plane `Q` is `v(Q, c)` for a constant `c ∈ [0, ∞)`
  (`exists_eq_rectifiableVarifold_affineSubspace`).
-/

open MeasureTheory Measure Set TopologicalSpace Euclidean TauCeti
open scoped Manifold NNReal Topology

public section

namespace TauCeti.Examples.VarifoldConstancy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- A stationary varifold of top dimension on a connected open set has constant density. -/
theorem exists_weight_eq_smul_volume {W : Opens E} (hW : IsPreconnected (W : Set E))
    {V : Measure (W × grassmannian ℝ E (Module.finrank ℝ E))} [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) : ∃ c : ℝ≥0, weight V = c • volume.restrict W := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  refine hV.exists_weight_eq_smul hW (fun x hx ↦ ?_) Subset.rfl
    (measure_eq_zero_iff_ae_notMem.1 weight_compl_opens |>.mono fun x ↦ not_not.1)
  refine ((⊤ : AffineSubspace ℝ E).isEmbeddedSubmanifoldAt ?_ 2
    (AffineSubspace.mem_top ℝ E x)).congr ?_
  · rw [AffineSubspace.direction_top, rank_top, Module.finrank_eq_rank]
  · filter_upwards [W.isOpen.mem_nhds hx] with y hy
    exact ⟨fun _ ↦ hy, fun _ ↦ AffineSubspace.mem_top ℝ E y⟩

/-- A stationary `k`-varifold supported in an affine `k`-plane is a constant multiple of the
varifold of the plane. -/
theorem exists_eq_rectifiableVarifold_affineSubspace (Q : AffineSubspace ℝ E)
    (hQ : Module.finrank ℝ Q.direction = k)
    {V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hVQ : (weight V).support ⊆ Q) :
    ∃ c : ℝ≥0, V = rectifiableVarifold k ⊤ Q fun _ ↦ c :=
  hV.exists_eq_rectifiableVarifold Q.convex.isPreconnected
    (fun _ hx ↦ Q.isEmbeddedSubmanifoldAt (by rw [← hQ, Module.finrank_eq_rank]) 2 hx)
    (subset_univ _) (Filter.mem_of_superset Measure.support_mem_ae hVQ)

end TauCeti.Examples.VarifoldConstancy
