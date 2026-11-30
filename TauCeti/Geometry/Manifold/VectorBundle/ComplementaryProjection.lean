/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuity of complementary tangent subspaces

In tangent bundle coordinates the projection onto a closed tangent family along a closed
complement is a continuous family.
The graph is closed by closedness of the two tangent carriers and uniqueness of the splitting.
Local norm bounds put the graph in a compact operator ball.
-/

public section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti.TangentSubspace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {Λ : Set M} (V W : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
  (hcompl : ∀ x, IsCompl (V x) (W x))

/-- The projection onto a tangent subspace along its complement. -/
noncomputable def projection (x : Λ) : TangentSpace I (x : M) →L[ℝ] TangentSpace I (x : M) :=
  LinearMap.toContinuousLinearMap ((V x).projection (W x) (hcompl x))

omit [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- This projection agrees with the algebraic projection onto the first summand. -/
theorem projection_apply (x : Λ) (v : TangentSpace I (x : M)) :
    projection V W hcompl x v = (V x).projection (W x) (hcompl x) v := by
  unfold projection
  rw [LinearMap.coe_toContinuousLinearMap']

/-- The projection written in a linear trivialization of the tangent bundle. -/
noncomputable def projectionIn
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    (x : Λ) : E →L[ℝ] E :=
  (e.continuousLinearMapAt ℝ x).comp ((projection V W hcompl x).comp (e.symmL ℝ x))

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- A coordinate projection evaluates by changing to the fibre, projecting, and changing back. -/
theorem projectionIn_apply
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    (x : Λ) (v : E) :
    projectionIn V W hcompl e x v = e.continuousLinearMapAt ℝ x
      ((V x).projection (W x) (hcompl x) (e.symmL ℝ x v)) := by
  unfold projectionIn
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projection_apply V W hcompl]

omit [FiniteDimensional ℝ E] [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem continuous_lift_symmL
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    {X : Type*} [TopologicalSpace X] {b : X → M} {v : X → E}
    (hb : Continuous b) (hv : Continuous v) (he : ∀ x, b x ∈ e.baseSet) :
    Continuous (fun x ↦ (⟨b x, e.symmL ℝ (b x) (v x)⟩ : TangentBundle I M)) := by
  refine (e.continuousOn_symm.comp_continuous (hb.prodMk hv) fun x ↦ ?_).congr ?_
  · exact ⟨he x, mem_univ _⟩
  · intro x
    simp only [Function.comp_apply, e.symmL_apply (he x)]

omit [IsManifold I 1 M] [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem projection_eq_of_mem (x : Λ) {v s : TangentSpace I (x : M)}
    (hs : s ∈ V x) (hu : v - s ∈ W x) : projection V W hcompl x v = s := by
  rw [projection_apply V W hcompl]
  calc
    _ = (V x).projection (W x) (hcompl x) ((v - s) + s) := by
      rw [sub_add_cancel]
    _ = s := by
      rw [map_add, Submodule.projection_apply_of_mem_right _ hu,
        Submodule.projection_apply_of_mem_left _ hs, zero_add]

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem projectionIn_graph_iff
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : M) ∈ e.baseSet) (A : E →L[ℝ] E) :
    projectionIn V W hcompl e x = A ↔ ∀ v : E,
      e.symmL ℝ x (A v) ∈ V x ∧
      e.symmL ℝ x (v - A v) ∈ W x := by
  have hcoords (v : E) :
      e.symmL ℝ x (projectionIn V W hcompl e x v) =
        projection V W hcompl x (e.symmL ℝ x v) := by
    unfold projectionIn
    exact e.symmL_continuousLinearMapAt hx _
  constructor
  · rintro rfl v
    rw [map_sub, hcoords]
    rw [projection_apply V W hcompl]
    exact ⟨Submodule.projection_apply_mem _ _, Submodule.sub_projection_mem _ _⟩
  · intro h
    ext v
    obtain ⟨hs, hu⟩ := h v
    rw [map_sub] at hu
    have heq := projection_eq_of_mem V W hcompl x hs hu
    have hv := (hcoords v).trans heq
    have h := congrArg (e.continuousLinearMapAt ℝ x) hv
    simpa only [e.continuousLinearMapAt_symmL hx] using h

omit [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem continuousOn_projectionIn_of_bound
    (hV : IsClosed {v : TangentBundle I M | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
    (hW : IsClosed {v : TangentBundle I M | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    (U : Set Λ) (hU : ∀ x ∈ U, (x : M) ∈ e.baseSet)
    (R : ℝ) (hR : ∀ x ∈ U, ‖projectionIn V W hcompl e x‖ ≤ R) :
    ContinuousOn (projectionIn V W hcompl e) U := by
  let K : Set (E →L[ℝ] E) := Metric.closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P : U → K := fun x ↦ ⟨projectionIn V W hcompl e x,
    by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hR x x.property⟩
  have hp : IsClosed P.graph := by
    let b : U × K → M := fun z ↦ z.1
    have hb : Continuous b := continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    let L (v : E) (z : U × K) : TangentBundle I M :=
      ⟨b z, e.symmL ℝ (b z) (z.2.val v)⟩
    let N (v : E) (z : U × K) : TangentBundle I M :=
      ⟨b z, e.symmL ℝ (b z) (v - z.2.val v)⟩
    have hL (v : E) : Continuous (L v) :=
      continuous_lift_symmL e hb ((continuous_subtypeVal.comp continuous_snd).clm_apply
        continuous_const) (fun z ↦ hU z.1 z.1.property)
    have hN (v : E) : Continuous (N v) :=
      continuous_lift_symmL e hb (continuous_const.sub
        ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_const))
        (fun z ↦ hU z.1 z.1.property)
    have heq : P.graph = ⋂ v : E,
        ((L v) ⁻¹' {w : TangentBundle I M | ∃ h : w.proj ∈ Λ,
          w.snd ∈ V ⟨w.proj, h⟩}) ∩
        ((N v) ⁻¹' {w : TangentBundle I M | ∃ h : w.proj ∈ Λ,
          w.snd ∈ W ⟨w.proj, h⟩}) := by
      ext ⟨x, A⟩
      simp only [Function.graph, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
      change (P x = A) ↔ ∀ v : E,
        (∃ h : (b (x, A)) ∈ Λ, (L v (x, A)).snd ∈ V ⟨b (x, A), h⟩) ∧
        (∃ h : (b (x, A)) ∈ Λ, (N v (x, A)).snd ∈ W ⟨b (x, A), h⟩)
      rw [Subtype.ext_iff]
      simp only [P, L, N, b]
      exact (projectionIn_graph_iff V W hcompl e (hU x x.property) A).trans
        ⟨fun h v ↦ ⟨⟨x.val.property, (h v).1⟩, ⟨x.val.property, (h v).2⟩⟩,
          fun h v ↦ ⟨(h v).1.choose_spec, (h v).2.choose_spec⟩⟩
    rw [heq]
    exact isClosed_iInter fun v ↦ (hV.preimage (hL v)).inter
      (hW.preimage (hN v))
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtypeVal.comp (continuous_of_isClosed_graph hp))

variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  (hV : IsClosed {v : TangentBundle I M | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
  (hW : IsClosed {v : TangentBundle I M | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
  {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ x, ‖projection V W hcompl x‖ ≤ K)

include hV hW hK hbound in
/-- At a base point, the native tangent trivialization gives a continuous first projection
relative to the base set. -/
theorem continuousAt_projectionIn (x₀ : Λ) :
    ContinuousAt (projectionIn V W hcompl (trivializationAt E (TangentSpace I) (x₀ : M))) x₀ := by
  let e := trivializationAt E (TangentSpace I) (x₀ : M)
  obtain ⟨C, hC, hCe⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) (x₀ : M)
  obtain ⟨D, -, hDe⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I) (x₀ : M)
  let U : Set Λ := {x | (x : M) ∈ e.baseSet ∧
    ‖e.continuousLinearMapAt ℝ x‖ < C ∧ ‖e.symmL ℝ x‖ < D}
  have hnhds : U ∈ 𝓝 x₀ := by
    have hbase : ∀ᶠ x in 𝓝 (x₀ : M), x ∈ e.baseSet := e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) (x₀ : M))
    exact continuous_subtypeVal.continuousAt.tendsto.eventually
      (hbase.and (hCe.and hDe))
  refine (continuousOn_projectionIn_of_bound V W hcompl hV hW e U (fun _ hx ↦ hx.1)
    (C * (K * D)) ?_ x₀ (mem_of_mem_nhds hnhds)).continuousAt hnhds
  intro x hx
  unfold projectionIn
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
    (mul_le_mul hx.2.1.le (mul_le_mul (hbound x) hx.2.2.le (norm_nonneg _) hK)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC.le)

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem projectionIn_change
    (e d : Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ] [d.IsLinear ℝ] {x : Λ}
    (hx : (x : M) ∈ e.baseSet ∩ d.baseSet) :
    projectionIn V W hcompl e x =
      (d.coordChangeL ℝ e x : E →L[ℝ] E).comp
        ((projectionIn V W hcompl d x).comp (e.coordChangeL ℝ d x : E →L[ℝ] E)) := by
  have hcoord (a b : Trivialization E (π E (TangentSpace I : M → Type _)))
      [a.IsLinear ℝ] [b.IsLinear ℝ] (hab : (x : M) ∈ a.baseSet ∩ b.baseSet) (w : E) :
      a.coordChangeL ℝ b x w = b.continuousLinearMapAt ℝ x (a.symmL ℝ x w) := by
    rw [a.coordChangeL_apply b hab,
      Trivialization.continuousLinearMapAt_apply_of_mem b (R := ℝ) hab.2, a.symmL_apply hab.1]
  ext v
  simp only [projectionIn, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hcoord d e ⟨hx.2, hx.1⟩, hcoord e d hx,
    d.symmL_continuousLinearMapAt hx.2]

include hV hW hK hbound in
/-- In any linear tangent trivialization, the first projections are continuous over the part of
the base set covered by the trivialization. -/
theorem continuousOn_projectionIn
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ] :
    ContinuousOn (projectionIn V W hcompl e) {x : Λ | (x : M) ∈ e.baseSet} := by
  intro x hx
  let d := trivializationAt E (TangentSpace I) (x : M)
  have hxd : (x : M) ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt' x.val
  have hab : (x : M) ∈ e.baseSet ∩ d.baseSet := ⟨hx, hxd⟩
  have hn : {y : Λ | (y : M) ∈ e.baseSet ∩ d.baseSet} ∈ 𝓝 x :=
    ((e.open_baseSet.inter d.open_baseSet).preimage continuous_subtypeVal).mem_nhds hab
  have hc (a b : Trivialization E (π E (TangentSpace I : M → Type _)))
      [a.IsLinear ℝ] [b.IsLinear ℝ] (hm : (x : M) ∈ a.baseSet ∩ b.baseSet) :
      ContinuousAt (fun y : Λ ↦ (a.coordChangeL ℝ b y : E →L[ℝ] E)) x :=
    ((Trivialization.continuousOn_coordChangeL ℝ a b).continuousAt
      ((a.open_baseSet.inter b.open_baseSet).mem_nhds hm)).comp continuous_subtypeVal.continuousAt
  have h := (hc d e ⟨hxd, hx⟩).clm_comp
    ((continuousAt_projectionIn V W hcompl hV hW hK hbound x).clm_comp (hc e d hab))
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [hn] with y hy
  exact (projectionIn_change V W hcompl e d hy).symm

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
private theorem projectionIn_idempotent
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : M) ∈ e.baseSet) : IsIdempotentElem (projectionIn V W hcompl e x) := by
  rw [isIdempotentElem_iff]
  ext v
  change projectionIn V W hcompl e x (projectionIn V W hcompl e x v) = projectionIn V W hcompl e x v
  simp only [projectionIn, ContinuousLinearMap.comp_apply,
    e.symmL_continuousLinearMapAt hx, projection_apply V W hcompl]
  rw [Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)]

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
/-- The range of the coordinate projection is the first subspace expressed in the
trivialization. -/
theorem range_projectionIn
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : M) ∈ e.baseSet) :
    (projectionIn V W hcompl e x).range =
      (V x).map (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv.toLinearMap := by
  let A := e.continuousLinearEquivAt ℝ x hx
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Submodule.mem_map.mpr ⟨projection V W hcompl x (e.symmL ℝ x w), ?_, ?_⟩
    · exact projection_apply V W hcompl x _ ▸ Submodule.projection_apply_mem _ _
    · change A _ = projectionIn V W hcompl e x w
      unfold projectionIn
      exact congrFun (e.coe_continuousLinearEquivAt_eq hx) _
  · rintro ⟨w, hw, rfl⟩
    refine ⟨A w, ?_⟩
    change projectionIn V W hcompl e x (A w) = A w
    have hA (y : TangentSpace I (x : M)) :
        A y = e.continuousLinearMapAt ℝ x y :=
      congrFun (e.coe_continuousLinearEquivAt_eq hx) y
    unfold projectionIn
    simp only [ContinuousLinearMap.comp_apply, hA, e.symmL_continuousLinearMapAt hx,
      projection_apply V W hcompl, Submodule.projection_apply_of_mem_left _ hw]

omit [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)] in
omit [RiemannianBundle (TangentSpace I : M → Type _)] in
private theorem finrank_range_projectionIn
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : M) ∈ e.baseSet) :
    Module.finrank ℝ (projectionIn V W hcompl e x).range = Module.finrank ℝ (V x) := by
  rw [range_projectionIn V W hcompl e hx]
  exact LinearEquiv.finrank_map_eq (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv (V x)

include hV hW hK hbound in
/-- The rank of the first subspace is locally constant on the base set. -/
theorem isLocallyConstant_finrank :
    IsLocallyConstant fun x : Λ ↦ Module.finrank ℝ (V x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := trivializationAt E (TangentSpace I) (x : M)
  let U : Set Λ := {y | (y : M) ∈ e.baseSet}
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x.val
  have hproj := TauCeti.isLocallyConstant_finrank_range
    (continuousOn_projectionIn V W hcompl hV hW hK hbound e).domRestrict
    (fun y : U ↦ projectionIn_idempotent V W hcompl e y.property)
  have hlocal : ∀ᶠ y : U in 𝓝 (⟨x, hx⟩ : U),
      Module.finrank ℝ (V y.val) = Module.finrank ℝ (V x) := by
    filter_upwards [hproj.eventually_eq ⟨x, hx⟩] with y hy
    exact (finrank_range_projectionIn V W hcompl e y.property).symm.trans
      (hy.trans (finrank_range_projectionIn V W hcompl e hx))
  have hU : IsOpen U := e.open_baseSet.preimage continuous_subtypeVal
  rw [← hU.nhdsWithin_eq hx]
  exact (eventually_nhds_subtype_iff U ⟨x, hx⟩ _).mp hlocal

end TauCeti.TangentSubspace
