/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Chart.Basic
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Compactly supported vector fields spanning along a compact set

On a finite-dimensional Hausdorff boundaryless smooth manifold, for a compact set `K` inside an
open set `U`, there are finitely many smooth vector fields vanishing outside one compact subset of
`U` whose values at each point of `K` span its tangent space. Near a point `x`, the coordinate
frame of the chart at `x` cut off by a bump function (`TauCeti.bumpChartField`) spans, and finitely
many such charts cover `K`.

## Main results

* `TauCeti.exists_span_range_eq_top_of_isCompact`: compactly supported smooth vector fields
  spanning the tangent spaces along a compact set.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 8 (vector fields, coordinate frames and bump functions).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]

/-- Near a point `x` of a neighbourhood `U`, the coordinate frame of the chart at `x`, cut off by
a bump function, consists of smooth vector fields vanishing outside a compact subset of `U` whose
values span the tangent space at every point near `x`. -/
private theorem exists_span_range_eq_top_of_mem_nhds {U : Set M} {x : M} (hU : U ∈ 𝓝 x) :
    ∃ (V : Fin (Module.finrank ℝ E) → (p : M) → TangentSpace I p) (C : Set M),
      IsCompact C ∧ C ⊆ U ∧
      (∀ i, ContMDiff I I.tangent ∞ fun p ↦ (⟨p, V i p⟩ : TangentBundle I M)) ∧
      (∀ i, ∀ p ∉ C, V i p = 0) ∧
      ∀ᶠ y in 𝓝 x, Submodule.span ℝ (range fun i ↦ V i y) = ⊤ := by
  let e := extChartAt I x
  obtain ⟨ρ, hρ, hCU⟩ :=
    exists_contDiffBump_extChartAt_subset (I := I) BoundarylessManifold.isInteriorPoint hU
  let b := Module.finBasis ℝ E
  refine ⟨fun i ↦ bumpChartField x ρ (b i), e.symm '' Metric.closedBall (e x) ρ.rOut,
    isCompact_extChartAt_symm_image_closedBall hρ, hCU,
    fun i ↦ contMDiff_bumpChartField (b i) (n := ∞) (by simp) hρ,
    fun i _ hp ↦ bumpChartField_eq_zero (b i) hp, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds (e x) ρ.rIn_pos)]
    with y hys hyr
  -- Write `y` as the image of its chart coordinate `p`, where the fields are the chart frame.
  obtain ⟨p, hp, hpt, rfl⟩ : ∃ p ∈ Metric.ball (e x) ρ.rIn, p ∈ e.target ∧ y = e.symm p :=
    ⟨e y, hyr, e.map_source hys, (e.left_inv hys).symm⟩
  -- The derivative of the inverse chart is invertible and carries the basis `b` to the fields.
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) hpt
  refine Eq.trans ?_ (b.map (L.toLinearEquiv : E ≃ₗ[ℝ] TangentSpace I (e.symm p))).span_eq
  congr 2
  funext i
  rw [bumpChartField_extChartAt_symm_of_mem_closedBall (b i) hpt
    (Metric.ball_subset_closedBall hp), ← hL]
  -- `Module.Basis.map_apply` does not rewrite here: the basis lives in `E`, the equivalence
  -- starts from the tangent space `TangentSpace 𝓘(ℝ, E) p`, which is `E` only by definition.
  exact (Module.Basis.map_apply b _ i).symm

/-- **Spanning vector fields along a compact set.** On a finite-dimensional Hausdorff boundaryless
smooth manifold, for a compact set `K` inside an open set `U`, there are finitely many smooth vector
fields, all vanishing outside one compact subset of `U`, whose values span the tangent space at
every point of `K`. -/
theorem exists_span_range_eq_top_of_isCompact {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (k : ℕ) (V : Fin k → (p : M) → TangentSpace I p) (C : Set M),
      IsCompact C ∧ C ⊆ U ∧
      (∀ i, ContMDiff I I.tangent ∞ fun p ↦ (⟨p, V i p⟩ : TangentBundle I M)) ∧
      (∀ i, ∀ p ∉ C, V i p = 0) ∧
      ∀ x ∈ K, Submodule.span ℝ (range fun i ↦ V i x) = ⊤ := by
  choose V C hC hCU hV hVC hspan using fun x (hx : x ∈ K) ↦
    exists_span_range_eq_top_of_mem_nhds (I := I) (hU.mem_nhds (hKU hx))
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' _ hspan
  -- Collect the chart frames of the finitely many points of `t`, indexed by `Fin k`.
  let σ := (Fintype.equivFin (t × Fin (Module.finrank ℝ E))).symm
  refine ⟨_, fun i ↦ V _ (σ i).1.val.property (σ i).2, ⋃ j ∈ t, C _ j.property,
    t.isCompact_biUnion fun j _ ↦ hC _ j.property, iUnion₂_subset fun j _ ↦ hCU _ j.property,
    fun i ↦ hV _ _ _, fun i p hp ↦ hVC _ _ _ p fun h ↦
      hp (mem_iUnion₂.2 ⟨(σ i).1.val, (σ i).1.property, h⟩), fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
  refine eq_top_mono (Submodule.span_mono ?_) hxj
  rintro _ ⟨m, rfl⟩
  exact ⟨σ.symm ⟨⟨j, hj⟩, m⟩, by simp only [Equiv.apply_symm_apply]⟩

end TauCeti
