/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.VectorField.Chart.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Spanning vector fields and their submersive flow families

To move a map `f : N → M` in every direction of `M` at once near a compact set `K ⊆ M`, take
finitely many compactly supported vector fields `V 0, …, V (k - 1)` whose values span the tangent
space at every point of `K`, and flow along all of them: the family of maps
`(t, y) ↦ orderedFlowOf V t (f y)`, `t ∈ ℝᵏ`, where
`TauCeti.orderedFlowOf V t = φ^(V 0)_(t 0) ∘ ⋯ ∘ φ^(V (k-1))_(t (k-1))` composes their flows. This
file constructs such fields and shows that the family is a submersion near the times zero.

* **Spanning fields.** On a finite-dimensional Hausdorff boundaryless smooth manifold, for a
  compact set `K` inside an open set `U`, there are finitely many smooth vector fields vanishing
  outside one compact subset of `U` whose values at each point of `K` span its tangent space
  (`TauCeti.exists_span_range_eq_top_of_isCompact`). Near a point `x`, the coordinate frame of the
  chart at `x` cut off by a bump function (`TauCeti.bumpChartField`) spans, and finitely many such
  charts cover `K`. The fields are complete
  (`TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`), and their ordered flows are the
  identity outside the compact set (`TauCeti.orderedFlowOf_eq_self_of_forall_eq_zero`).
* **The family of a map.** At `(0, z)` the derivative of the family in the times is
  `τ ↦ ∑ i, τ i • V i (f z)` (`TauCeti.mfderiv_orderedFlowOf_zero_apply`). So for complete `C¹`
  fields whose values at `f z` span, the derivative of the family at `(0, z)` is onto, whatever
  the derivative of `f` (`TauCeti.surjective_mfderiv_orderedFlowOf_comp`). For smooth `f` with a
  boundaryless source, the family is therefore a submersion at every point of a neighbourhood of
  `(0, z)` (`TauCeti.eventually_isSubmersionAt_orderedFlowOf_comp`). Together with the spanning
  fields this gives, for every smooth `f`, compactly supported fields whose flow family is a
  submersion near the times zero over all of `f⁻¹(K)`
  (`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`).

For a disc `σ`, the family of discs `orderedFlowOf V t ∘ σ`, `t` near `0`, is a submersive family:
averaging the pairings of a closed two-form with these discs against a density in `t` gives, by
fibre integration, the pairing of the form with one fixed test form. This is how the integer
charges of discs stabilize along weakly converging sequences of curvature forms in Taubes's
reconstruction of pseudoholomorphic curves from Seiberg–Witten solutions.

## Main results

* `TauCeti.exists_span_range_eq_top_of_isCompact`: compactly supported smooth vector fields
  spanning the tangent spaces along a compact set.
* `TauCeti.surjective_mfderiv_orderedFlowOf_comp`: the flow family of a map has an onto derivative
  at the times zero over the points where the fields span.
* `TauCeti.eventually_isSubmersionAt_orderedFlowOf_comp`: the flow family of a smooth map is a
  submersion near the times zero over those points.
* `TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`: compactly supported
  fields whose flow family of a smooth map is a submersion near the times zero over a compact set.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (flows of compactly supported vector fields).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 5.6 and Lemma 6.2 (stabilization of the disc
  charges).
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Spanning vector fields -/

section Spanning

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]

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
  rw [bumpChartField_extChartAt_symm_of_mem_ball (b i) hρ hp, ← hL]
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

end Spanning

/-! ### Flow families of maps -/

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {k : ℕ}
  {V : Fin k → (x : M) → TangentSpace I x}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The flow family of a map has an onto derivative at time zero.** For complete `C¹` fields
whose values at `f z` span its tangent space, the derivative of the family
`(t, y) ↦ orderedFlowOf V t (f y)` at `(0, z)` is onto, for every map `f` differentiable at `z`. -/
theorem surjective_mfderiv_orderedFlowOf_comp [CompleteSpace E]
    (hV : ∀ i, ContMDiff I I.tangent 1 fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {f : N → M} {z : N}
    (hf : MDifferentiableAt J I f z) (hspan : Submodule.span ℝ (range fun i ↦ V i (f z)) = ⊤) :
    Surjective (mfderiv (𝓘(ℝ, Fin k → ℝ).prod J) I
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z)) := by
  have hΦ : MDifferentiableAt (𝓘(ℝ, Fin k → ℝ).prod I) I
      (fun p : (Fin k → ℝ) × M ↦ orderedFlowOf V p.1 p.2) (0, f z) :=
    (contMDiff_orderedFlowOf_uncurry le_rfl hV hc).mdifferentiableAt one_ne_zero
  have hF : MDifferentiableAt (𝓘(ℝ, Fin k → ℝ).prod J) I
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z) :=
    hΦ.comp (g := fun p : (Fin k → ℝ) × M ↦ orderedFlowOf V p.1 p.2)
      (f := fun p : (Fin k → ℝ) × N ↦ (p.1, f p.2)) (0, z)
      (mdifferentiableAt_fst.prodMk (hf.comp (f := Prod.snd) (0, z) mdifferentiableAt_snd))
  -- Restricted to the slice `t ↦ (t, z)`, the family is `t ↦ orderedFlowOf V t (f z)`.
  have hslice : mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf V t (f z)) 0 =
      (mfderiv (𝓘(ℝ, Fin k → ℝ).prod J) I
        (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z)).comp
        (mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, Fin k → ℝ).prod J) (fun t ↦ (t, z)) 0) :=
    mfderiv_comp (0 : Fin k → ℝ) hF (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hs := surjective_mfderiv_orderedFlowOf_zero hV hc hspan
  rw [hslice, ContinuousLinearMap.coe_comp] at hs
  exact hs.of_comp

/-- **The flow family of a smooth map is a submersion near time zero.** Let `N` have a
boundaryless model and `f : N → M` be `C^n`, `1 ≤ n`. For complete `C^n` fields whose values at
`f z` span its tangent space, the family `(t, y) ↦ orderedFlowOf V t (f y)` is a `C^n` submersion
at every point of a neighbourhood of `(0, z)`. -/
theorem eventually_isSubmersionAt_orderedFlowOf_comp [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [J.Boundaryless] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    [IsManifold J n N]
    (hV : ∀ i, ContMDiff I I.tangent n fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {f : N → M} (hf : ContMDiff J I n f) {z : N}
    (hspan : Submodule.span ℝ (range fun i ↦ V i (f z)) = ⊤) :
    ∀ᶠ p in 𝓝 ((0 : Fin k → ℝ), z), IsSubmersionAt (𝓘(ℝ, Fin k → ℝ).prod J) I n
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) p := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hF : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) I n
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) :=
    (contMDiff_orderedFlowOf_uncurry hn hV hc).comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd))
  have hs := surjective_mfderiv_orderedFlowOf_comp (fun i ↦ (hV i).of_le hn1) hc
    (hf.mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn1))) hspan
  exact Eventually.mono (isOpen_isSubmersionAtOfComplement.mem_nhds
    (hF.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ _)
      hn1 hs)) fun _ hp ↦ hp.isSubmersionAt

/-- **A submersive flow family along a compact set.** Let `M` be a finite-dimensional Hausdorff
boundaryless smooth manifold, `K ⊆ U ⊆ M` with `K` compact and `U` open, and `f : N → M` a smooth
map from a manifold with a finite-dimensional boundaryless model. There are finitely many smooth
vector fields `V`, all vanishing outside one compact subset of `U`, whose flow family
`(t, y) ↦ orderedFlowOf V t (f y)` is a smooth submersion near `(0, z)` for every `z` with
`f z ∈ K`. -/
theorem exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : N → M} (hf : ContMDiff J I ∞ f) :
    ∃ (k : ℕ) (V : Fin k → (p : M) → TangentSpace I p) (C : Set M),
      IsCompact C ∧ C ⊆ U ∧
      (∀ i, ContMDiff I I.tangent ∞ fun p ↦ (⟨p, V i p⟩ : TangentBundle I M)) ∧
      (∀ i, ∀ p ∉ C, V i p = 0) ∧
      ∀ z, f z ∈ K → ∀ᶠ p in 𝓝 ((0 : Fin k → ℝ), z), IsSubmersionAt (𝓘(ℝ, Fin k → ℝ).prod J) I ∞
        (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) p := by
  obtain ⟨k, V, C, hC, hCU, hV, hVC, hspan⟩ :=
    exists_span_range_eq_top_of_isCompact (I := I) hK hU hKU
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨k, V, C, hC, hCU, hV, hVC, fun z hz ↦ ?_⟩
  exact eventually_isSubmersionAt_orderedFlowOf_comp le_top hV
    (fun i ↦ isCompleteVectorField_of_isCompact_of_eq_zero_off ((hV i).of_le (by simp)) hC (hVC i))
    hf (hspan _ hz)

end TauCeti
