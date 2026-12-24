/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Euclidean graphs as minimal immersions

Let `Ω` be an open set of a finite-dimensional Euclidean space `E` and let `u : E → ℝ` be
`C^(n+1)` on `Ω`. The graph of `u` over `Ω` is the image of `x ↦ (x, u x)` in the orthogonal
product `E × ℝ`. We equip `Ω` with the pullback of the Euclidean metric along this map,
`g(v, w) = ⟪v, w⟫ + Du(v) Du(w)`, which is `C^n`, and call the resulting Riemannian manifold
`TauCeti.MinimalGraph.GraphHypersurface`; its inclusion into the product is an isometric
immersion. Graphs of functions on all of `E` are the case `Ω = ⊤`.

For `u ∈ C²(Ω)`, the graph is minimal exactly when the height function `u` is harmonic for the
induced metric (`TauCeti.MinimalGraph.isMinimalImmersion_inclusion_iff`). Harmonicity of all
coordinate functions characterizes minimality of any isometric immersion into Euclidean space; for
a graph the height alone suffices, because a normal vector of a graph with zero vertical component
is zero.

A tangent vector `v` of `Ω` at `x` is read in `E` through the differential of the inclusion
`Ω → E`, that is as `mvfderiv 𝓘(ℝ, E) (Subtype.val : Ω → E) x v`; on the graph hypersurface, the
differential of the horizontal coordinate `y ↦ y.ofWithMetric` plays the same role.

## Main definitions

* `TauCeti.MinimalGraph.graphMetric`: the metric on `Ω` induced by the graph of `u`.
* `TauCeti.MinimalGraph.GraphHypersurface`: `Ω` with the metric induced by the graph.
* `TauCeti.MinimalGraph.inclusion`: the inclusion of the graph hypersurface into `E × ℝ`.

## Main results

* `TauCeti.MinimalGraph.graphMetric_inner`: the induced metric is `⟪v, w⟫ + Du(v) Du(w)`.
* `TauCeti.MinimalGraph.inner_mfderiv_inclusion`: the inclusion is isometric.
* `TauCeti.MinimalGraph.isMinimalImmersion_inclusion_iff`: the graph of a `C²` function over an
  open set is minimal iff its height function is harmonic for the induced metric.

## References

* T. H. Colding and W. P. Minicozzi II, *A course in minimal surfaces*, Section 1.1.
-/

public noncomputable section

open Bundle CovariantDerivative Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace

namespace TauCeti.MinimalGraph

open TauCeti.Manifold

variable {E : Type*} {n : ℕ∞ω} {u : E → ℝ} {x : E}

local notation "P" => WithLp 2 (E × ℝ)
local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

/-- The graph of a scalar function in the orthogonal Euclidean product. -/
def graph (u : E → ℝ) (x : E) : P := WithLp.toLp 2 (x, u x)

/-- The horizontal and vertical coordinates of the graph point are `x` and `u x`. -/
@[simp] theorem graph_apply (u : E → ℝ) (x : E) : graph u x = WithLp.toLp 2 (x, u x) := by
  rw [graph]

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph map of a function that is `C^n` on a set is `C^n` on this set. -/
theorem contDiffOn_graph {s : Set E} (hu : ContDiffOn ℝ n u s) : ContDiffOn ℝ n (graph u) s :=
  (contDiffOn_id.prodMk hu).continuousLinearMap_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap

/-- The graph differential keeps the horizontal tangent vector as its first component. -/
theorem fderiv_graph (hu : DifferentiableAt ℝ u x) (v : E) :
    fderiv ℝ (graph u) x v = WithLp.toLp 2 (v, fderiv ℝ u x v) := by
  unfold graph
  rw [hu.fderiv_graph, ContinuousLinearMap.graphL_apply]

/-- A Euclidean graph is a regular immersion at every point where its function is
differentiable. -/
theorem injective_fderiv_graph (hu : DifferentiableAt ℝ u x) :
    Function.Injective (fderiv ℝ (graph u) x) := by
  unfold graph
  rw [hu.fderiv_graph]
  exact ContinuousLinearMap.injective_graphL _

private theorem differentiableAt_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {f : E → F} (hf : ContDiffOn ℝ (n + 1) f Ω) (x : Ω) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds x.property)

end NormedSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A normal vector to a graph is determined by its vertical component. -/
theorem eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero
    (hu : DifferentiableAt ℝ u x) (a : P)
    (ha : ∀ v : E, ⟪fderiv ℝ (graph u) x v, a⟫_ℝ = 0)
    (hz : a.snd = 0) : a = 0 := by
  have h := ha a.fst
  rw [fderiv_graph hu, WithLp.prod_inner_apply, Real.inner_apply, WithLp.ofLp_snd a, hz,
    mul_zero, add_zero] at h
  have hf : a.fst = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  apply WithLp.ofLp_injective 2
  exact Prod.ext hf hz

variable [FiniteDimensional ℝ E] {Ω : Opens E}

/-- The pullback of the Euclidean product metric along the graph over `Ω` of a function that is
`C^(n+1)` on `Ω`. It is a `C^n` metric on `Ω`. -/
def graphMetric (hu : ContDiffOn ℝ (n + 1) u Ω) :
    ContMDiffRiemannianMetric I n E (fun x : Ω ↦ TangentSpace I x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := n) (F := P) (V := fun q : P ↦ TangentSpace J q)).pullback
    (graph u ∘ Subtype.val) (contDiffOn_graph hu).contMDiff_comp_subtypeVal fun x ↦ by
      rw [injective_mfderiv_comp_subtype_val_iff, mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (graph u x)).symm.injective.comp
        ((injective_fderiv_graph (differentiableAt_coe hu x)).comp
          (NormedSpace.fromTangentSpace (x : E)).injective)

/-- The graph metric is exactly the ambient inner product of the graph differentials. -/
theorem graphMetric_inner_eq_inner_mfderiv (hu : ContDiffOn ℝ (n + 1) u Ω) (x : Ω)
    (v w : TangentSpace I x) :
    (graphMetric hu).inner x v w =
      inner ℝ (mfderiv I J (graph u ∘ Subtype.val) x v)
        (mfderiv I J (graph u ∘ Subtype.val) x w) := by
  unfold graphMetric
  exact ContMDiffRiemannianMetric.pullback_ofIsContMDiffRiemannianBundle_inner _ _ _ x v w

/-- In Euclidean coordinates the graph metric is the flat metric plus the square of the
height differential. -/
theorem graphMetric_inner (hu : ContDiffOn ℝ (n + 1) u Ω) (x : Ω) (v w : TangentSpace I x) :
    (graphMetric hu).inner x v w =
      ⟪mvfderiv I (Subtype.val : Ω → E) x v, mvfderiv I (Subtype.val : Ω → E) x w⟫_ℝ +
        fderiv ℝ u x (mvfderiv I (Subtype.val : Ω → E) x v) *
          fderiv ℝ u x (mvfderiv I (Subtype.val : Ω → E) x w) := by
  have hd := differentiableAt_coe hu x
  have hval : MDiffAt (Subtype.val : Ω → E) x := contMDiff_subtypeVal.mdifferentiableAt one_ne_zero
  rw [graphMetric_inner_eq_inner_mfderiv, inner_mfderiv_eq_inner_mvfderiv,
    mvfderiv_comp_apply_of_differentiableAt (differentiableAt_coe (contDiffOn_graph hu) _) hval,
    mvfderiv_comp_apply_of_differentiableAt (differentiableAt_coe (contDiffOn_graph hu) _) hval,
    fderiv_graph hd, fderiv_graph hd, WithLp.prod_inner_apply, Real.inner_apply]

/-- The graph hypersurface over `Ω` equipped with its induced Riemannian metric. -/
abbrev GraphHypersurface (hu : ContDiffOn ℝ (n + 1) u Ω) := WithMetric (graphMetric hu)

/-- The inclusion of the graph hypersurface into the Euclidean product. -/
def inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) : GraphHypersurface hu → P :=
  (graph u ∘ Subtype.val) ∘ WithMetric.ofWithMetric

/-- The graph hypersurface sits in the Euclidean product as the graph of `u`. -/
theorem inclusion_apply (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu) :
    inclusion hu x = WithLp.toLp 2 ((x.ofWithMetric : E), u x.ofWithMetric) :=
  (rfl)

/-- The derivative of graph inclusion is the graph derivative composed with the derivative
of the underlying-coordinate map. -/
theorem mfderiv_inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu) :
    mfderiv I J (inclusion hu) x =
      (mfderiv I J (graph u ∘ Subtype.val) x.ofWithMetric).comp
        (mfderiv I I WithMetric.ofWithMetric x) :=
  WithMetric.mfderiv_comp_ofWithMetric (graph u ∘ Subtype.val) x

/-- In Cartesian coordinates the graph inclusion differential has as horizontal component the
differential `dx(v)` of the horizontal coordinate, and as vertical component `D u(dx(v))`. -/
theorem mvfderiv_inclusion_apply (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu)
    (v : TangentSpace I x) :
    mvfderiv I (inclusion hu) x v =
      WithLp.toLp 2 (mvfderiv I (fun y : GraphHypersurface hu ↦ (y.ofWithMetric : E)) x v,
        fderiv ℝ u x.ofWithMetric
          (mvfderiv I (fun y : GraphHypersurface hu ↦ (y.ofWithMetric : E)) x v)) := by
  have hd := differentiableAt_coe hu x.ofWithMetric
  have hval : MDifferentiableAt I I (fun y : GraphHypersurface hu ↦ (y.ofWithMetric : E)) x :=
    (contMDiff_subtypeVal.comp WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero
  rw [← fderiv_graph hd]
  -- `inclusion hu` is by definition `graph u` applied to the horizontal coordinate.
  exact mvfderiv_comp_apply_of_differentiableAt (φ := graph u)
    (g := fun y : GraphHypersurface hu ↦ (y.ofWithMetric : E))
    (differentiableAt_coe (contDiffOn_graph hu) _) hval v

/-- The inclusion of the graph of a `C^(n+1)` function is `C^(n+1)`. -/
theorem contMDiff_inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) :
    ContMDiff I J (n + 1) (inclusion hu) :=
  (contDiffOn_graph hu).contMDiff_comp_subtypeVal.comp WithMetric.contMDiff_ofWithMetric

/-- The differential of the inclusion of a graph preserves inner products: the graph
hypersurface carries the metric induced by its inclusion. -/
theorem inner_mfderiv_inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu)
    (v w : TangentSpace I x) :
    ⟪mfderiv I J (inclusion hu) x v, mfderiv I J (inclusion hu) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  unfold inclusion
  rw [WithMetric.inner_def x v w, graphMetric_inner_eq_inner_mfderiv,
    inner_mfderiv_eq_inner_mvfderiv, inner_mfderiv_eq_inner_mvfderiv,
    WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mvfderiv_comp_ofWithMetric_apply]

/-- The first coordinate of the graph inclusion is the parameter. -/
@[simp] theorem fst_inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu) :
    (inclusion hu x).fst = x.ofWithMetric := by
  rw [inclusion_apply, WithLp.toLp_fst]

/-- The second coordinate of the graph inclusion is the defining function. -/
@[simp] theorem snd_inclusion (hu : ContDiffOn ℝ (n + 1) u Ω) (x : GraphHypersurface hu) :
    (inclusion hu x).snd = u x.ofWithMetric := by
  rw [inclusion_apply, WithLp.toLp_snd]

/-- Every vector of `E` is the horizontal component of a tangent vector of the graph
hypersurface. -/
private theorem surjective_mvfderiv_coe_ofWithMetric (hu : ContDiffOn ℝ (n + 1) u Ω)
    (x : GraphHypersurface hu) :
    Function.Surjective
      (mvfderiv I (fun y : GraphHypersurface hu ↦ (y.ofWithMetric : E)) x) := by
  intro e
  refine ⟨mfderiv I I (WithMetric.toWithMetric (graphMetric hu)) x.ofWithMetric
    ((tangentSpaceOpenEquiv x.ofWithMetric).symm
      ((NormedSpace.fromTangentSpace (x.ofWithMetric : E)).symm e)), ?_⟩
  refine (WithMetric.mvfderiv_comp_ofWithMetric_apply (Subtype.val : Ω → E) x _).trans ?_
  rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Minimal graphs.** Let `u` be `C^(n+1)` on an open set `Ω`, with `1 ≤ n`. The graph of `u`
over `Ω` is a minimal immersion exactly when `u` is harmonic for the metric induced by the graph.
The case of `u ∈ C²(Ω)` is `n = 1`, where a hypothesis `ContDiffOn ℝ 2 u Ω` can be given as `hu`.
The bound `1 ≤ n` provides the `C¹` metric that the Laplacian is defined for. -/
theorem isMinimalImmersion_inclusion_iff (hn : 1 ≤ n) (hu : ContDiffOn ℝ (n + 1) u Ω) :
    letI : IsContMDiffRiemannianBundle I 1 E (fun x : GraphHypersurface hu ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    IsMinimalImmersion I (leviCivitaConnection J P) (inclusion hu) ↔
      ∀ x : GraphHypersurface hu,
        laplaceBeltrami I (fun y : GraphHypersurface hu ↦ u y.ofWithMetric) x = 0 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : GraphHypersurface hu ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hC2 : ContMDiff I J 2 (inclusion hu) :=
    (contMDiff_inclusion hu).of_le (one_add_one_eq_two.symm.trans_le (by gcongr))
  have hg (x : GraphHypersurface hu) (v w : TangentSpace I x) :
      ⟪v, w⟫_ℝ = ⟪mvfderiv I (inclusion hu) x v, mvfderiv I (inclusion hu) x w⟫_ℝ := by
    rw [← inner_mfderiv_eq_inner_mvfderiv]
    exact (inner_mfderiv_inclusion hu x v w).symm
  have hheight : (fun y : GraphHypersurface hu ↦ u y.ofWithMetric) =
      fun y ↦ ⟪inclusion hu y, WithLp.toLp 2 (0, 1)⟫_ℝ := by
    ext y
    rw [WithLp.inner_toLp_zero_one_right, snd_inclusion]
  rw [hheight]
  constructor
  · intro h x
    exact congrFun
      ((isMinimalImmersion_iff_forall_laplaceBeltrami_inner_eq_zero hC2 hg).mp h _) x
  · intro h
    refine ⟨isLeviCivitaConnection_leviCivitaConnection J, hC2,
      inner_mfderiv_inclusion hu, fun x ↦ ?_⟩
    set T := immersionMeanCurvatureVector («I» := 𝓘(ℝ, E)) (leviCivitaConnection J P)
      (inclusion hu) x
    rcases eq_or_ne (Module.finrank ℝ E) 0 with h0 | h0
    · exact immersionMeanCurvatureVector_eq_zero_of_finrank_eq_zero h0
    have hd := differentiableAt_coe hu x.ofWithMetric
    have horth (e : E) : ⟪fderiv ℝ (graph u) x.ofWithMetric e,
        NormedSpace.fromTangentSpace (inclusion hu x) T⟫_ℝ = 0 := by
      obtain ⟨v, rfl⟩ := surjective_mvfderiv_coe_ofWithMetric hu x e
      have hw := mem_orthogonalNormalSpace_iff.mp
        (immersionMeanCurvatureVector_mem : T ∈ orthogonalNormalSpace I J (inclusion hu) x) v
      rwa [inner_tangentSpace_vectorSpace, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        mvfderiv_inclusion_apply, ← fderiv_graph hd] at hw
    have hv : (NormedSpace.fromTangentSpace (inclusion hu x) T).snd = 0 := by
      have hΔ := laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector
        hC2.contMDiffAt (Filter.Eventually.of_forall (hg ·)) (WithLp.toLp 2 (0, 1)) (x := x)
      rw [h x, eq_comm, mul_eq_zero] at hΔ
      have hT : ⟪NormedSpace.fromTangentSpace (inclusion hu x) T, WithLp.toLp 2 (0, 1)⟫_ℝ = 0 :=
        hΔ.resolve_left (by exact_mod_cast h0)
      rwa [WithLp.inner_toLp_zero_one_right] at hT
    exact (NormedSpace.fromTangentSpace (inclusion hu x)).map_eq_zero_iff.mp
      (eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero hd _ horth hv)

end TauCeti.MinimalGraph
