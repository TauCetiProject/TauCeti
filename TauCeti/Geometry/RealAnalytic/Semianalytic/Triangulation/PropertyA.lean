/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAnalytic.Semianalytic.Manifold
public import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic
import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic.Projection
import TauCeti.Geometry.Manifold.ExtChartAt.Comp
import TauCeti.Geometry.Manifold.ExtChartAt.ModelCoordinate
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Łojasiewicz's property (A) for maps to real analytic manifolds

Property (A) asks for a partially semialgebraic graph with the **target** as base.
We pull the graph back by the inverse extended chart in the base variable. This avoids
choosing linear coordinates on the model space. The chart criterion recovers the usual
graph in any analytic chart followed by any continuous linear equivalence.

The pullback theorem transports the graph condition from an ambient triangulation to
an analytically embedded manifold. Projection then shows that the images of semialgebraic
subsets of the domain, in particular open simplices, are semianalytic.

## References

S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore
di Pisa (3) 18 (1964), 449–474, §3, pp. 463–464.

The proofs of `transfer_chart` and `HasManifoldPropertyA.pullback` adapt the chart arguments of
`OpenPartialHomeomorph.semianalyticAt_preimage_extend_symm_iff` and `MSemianalyticAt.preimage`,
respectively, to partially semialgebraic graphs. The source proofs are in
`TauCeti/Geometry/RealAnalytic/Semianalytic/Manifold.lean` at Tau Ceti revision
`97a439ed295d98f5ea38737ce535ea895a6b6d7c`.
-/

public section

open Filter IsManifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

/-- A map on `D` has property (A) if its graph in target charts is partially semialgebraic
over every target point, including those outside the image. Only values on `D` matter. -/
def HasManifoldPropertyA (f : (ι → ℝ) → M) (D : Set (ι → ℝ)) : Prop :=
  ∀ y : M, PartiallySemialgebraicAt
    {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = f p.2} (extChartAt I y y)

variable {I} {f g : (ι → ℝ) → M} {D S : Set (ι → ℝ)}

/-- The preferred-chart test for property (A). -/
theorem hasManifoldPropertyA_iff :
    HasManifoldPropertyA I f D ↔ ∀ y : M, PartiallySemialgebraicAt
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = f p.2}
      (extChartAt I y y) :=
  Iff.rfl

/-- On a vector space property (A) is partial semialgebraicity of the reversed graph. -/
@[simp]
theorem hasManifoldPropertyA_model_iff {f : (ι → ℝ) → E} :
    HasManifoldPropertyA 𝓘(ℝ, E) f D ↔
      IsPartiallySemialgebraic {p : E × (ι → ℝ) | p.2 ∈ D ∧ p.1 = f p.2} := by
  simp only [hasManifoldPropertyA_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, isPartiallySemialgebraic_iff]

/-- Every map has property (A) on the empty domain. -/
@[simp]
theorem hasManifoldPropertyA_empty : HasManifoldPropertyA I f ∅ := by
  simp [hasManifoldPropertyA_iff]

namespace HasManifoldPropertyA

/-- Changing the total extension of a map off its domain preserves property (A). -/
theorem congr (hf : HasManifoldPropertyA I f D) (hfg : EqOn f g D) :
    HasManifoldPropertyA I g D := by
  refine hasManifoldPropertyA_iff.2 fun y ↦ ?_
  have heq : {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = f p.2} =
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = g p.2} := by
    ext p
    exact and_congr_right fun hp ↦ by rw [hfg hp]
  exact heq ▸ hf y

/-- Property (A) is stable under restriction by a semialgebraic condition on the source. -/
theorem inter (hf : HasManifoldPropertyA I f D) (hS : IsSemialgebraic S) :
    HasManifoldPropertyA I f (D ∩ S) := by
  intro y
  have h := (hf y).inter (hS.partiallySemialgebraicAt_preimage_snd _)
  refine (congrArg (fun s ↦ PartiallySemialgebraicAt s (extChartAt I y y)) ?_).mp h
  ext p
  exact and_right_comm

/-- The image of the whole domain is semianalytic when there are finitely many
source coordinates. -/
theorem isMSemianalytic_image [Finite ι] (hf : HasManifoldPropertyA I f D) :
    IsMSemianalytic I (f '' D) := by
  refine isMSemianalytic_iff.2 fun y ↦ (mSemianalyticAt_def I).2 ?_
  have heq : Prod.fst '' {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = f p.2} =
      (extChartAt I y).symm ⁻¹' (f '' D) := by
    ext u
    exact ⟨fun ⟨p, ⟨hp, he⟩, hpu⟩ ↦ ⟨p.2, hp, hpu ▸ he.symm⟩,
      fun ⟨x, hx, he⟩ ↦ ⟨(u, x), ⟨hx, he.symm⟩, rfl⟩⟩
  rw [← heq]
  exact (hf y).semianalyticAt_image_fst

/-- Semialgebraic pieces of the source of a map with property (A) have semianalytic images. -/
theorem isMSemianalytic_image_of_subset [Finite ι] (hf : HasManifoldPropertyA I f D)
    (hS : IsSemialgebraic S) (hSD : S ⊆ D) : IsMSemianalytic I (f '' S) := by
  simpa only [inter_eq_right.mpr hSD] using (hf.inter hS).isMSemianalytic_image

end HasManifoldPropertyA

variable [I.Boundaryless]

private theorem transfer_chart {a b : OpenPartialHomeomorph M H} {y : M}
    (ha : a ∈ maximalAtlas I ω M) (hb : b ∈ maximalAtlas I ω M)
    (hya : y ∈ a.source) (hyb : y ∈ b.source)
    (hf : PartiallySemialgebraicAt
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (b.extend I).symm p.1 = f p.2} (b.extend I y)) :
    PartiallySemialgebraicAt
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (a.extend I).symm p.1 = f p.2} (a.extend I y) := by
  have hc : I.extendCoordChange a b (a.extend I y) = b.extend I y :=
    I.extendCoordChange_apply hya
  have hU := I.extendCoordChange_source_mem_nhds hya hyb
  have heq : ∀ᶠ u in 𝓝 (a.extend I y),
      (b.extend I).symm (I.extendCoordChange a b u) = (a.extend I).symm u :=
    I.extend_symm_comp_extendCoordChange_eventuallyEq hya hyb
  refine ((hc.symm ▸ hf).preimage_prodMap hU
    (I.analyticOnNhd_extendCoordChange ha hb)).congr heq ?_
  ext p
  apply and_congr_left
  intro hp
  have he : (b.extend I).symm (I.extendCoordChange a b p.1) = (a.extend I).symm p.1 := hp
  simp only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq, he]

omit [ChartedSpace H M] in
private theorem chart_graph_iff {a : OpenPartialHomeomorph M H} {y : M}
    (hy : y ∈ a.source) (e : E ≃L[ℝ] F) :
    PartiallySemialgebraicAt
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (a.extend I).symm p.1 = f p.2} (a.extend I y) ↔
    PartiallySemialgebraicAt
      {p : F × (ι → ℝ) | p.2 ∈ D ∧ f p.2 ∈ a.source ∧ p.1 = e (a.extend I (f p.2))}
      (e (a.extend I y)) := by
  have hU : (a.extend I).target ∈ 𝓝 (a.extend I y) := a.extend_target_mem_nhds hy
  have hmem (u : E) (hu : u ∈ (a.extend I).target) (x : M) :
      (a.extend I).symm u = x ↔ x ∈ a.source ∧ e u = e (a.extend I x) := by
    rw [← a.extend_source (I := I), e.injective.eq_iff]
    constructor
    · rintro rfl
      exact ⟨(a.extend I).map_target hu, ((a.extend I).right_inv hu).symm⟩
    · exact fun ⟨hx, he⟩ ↦ ((a.extend I).symm_apply_eq hx hu).2 he
  constructor
  · intro h
    have h' := (e.symm_apply_apply (a.extend I y)).symm ▸ h
    refine (h'.preimage_prodMap univ_mem (e.symm.toContinuousLinearMap.analyticOnNhd _)).congr
      (e.symm.continuous.continuousAt.preimage_mem_nhds
        (by rwa [e.symm_apply_apply])) ?_
    ext p
    apply and_congr_left
    intro hp
    simpa only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq,
      e.apply_symm_apply] using
      and_congr_right (a := p.2 ∈ D) (fun _ ↦ hmem (e.symm p.1) hp (f p.2))
  · intro h
    refine (h.preimage_prodMap univ_mem (e.toContinuousLinearMap.analyticOnNhd _)).congr hU ?_
    ext p
    exact and_congr_left fun hp ↦ and_congr_right fun _ ↦ (hmem p.1 hp (f p.2)).symm

section Atlas

variable [IsManifold I ω M]

/-- At a given target point the preferred inverse-chart test is equivalent to partial
semialgebraicity of the graph in any maximal-atlas chart, in arbitrary linear coordinates. -/
theorem partiallySemialgebraicAt_graph_iff_of_mem_maximalAtlas
    {a : OpenPartialHomeomorph M H} {y : M}
    (ha : a ∈ maximalAtlas I ω M) (hy : y ∈ a.source) (e : E ≃L[ℝ] F) :
    PartiallySemialgebraicAt
      {p : E × (ι → ℝ) | p.2 ∈ D ∧ (extChartAt I y).symm p.1 = f p.2}
      (extChartAt I y y) ↔
    PartiallySemialgebraicAt
      {p : F × (ι → ℝ) | p.2 ∈ D ∧ f p.2 ∈ a.source ∧ p.1 = e (a.extend I (f p.2))}
      (e (a.extend I y)) := by
  refine Iff.trans ?_ (chart_graph_iff hy e)
  exact ⟨transfer_chart ha (chart_mem_maximalAtlas y) hy (mem_chart_source H y),
    transfer_chart (chart_mem_maximalAtlas y) ha (mem_chart_source H y) hy⟩

/-- Property (A) can be tested using one maximal-atlas chart at each point and any
continuous linear equivalence on the model space. -/
theorem hasManifoldPropertyA_iff_of_mem_maximalAtlas {a : M → OpenPartialHomeomorph M H}
    (ha : ∀ y, a y ∈ maximalAtlas I ω M) (hy : ∀ y, y ∈ (a y).source) (e : E ≃L[ℝ] F) :
    HasManifoldPropertyA I f D ↔ ∀ y : M, PartiallySemialgebraicAt
      {p : F × (ι → ℝ) | p.2 ∈ D ∧ f p.2 ∈ (a y).source ∧
        p.1 = e ((a y).extend I (f p.2))}
      (e ((a y).extend I y)) :=
  hasManifoldPropertyA_iff.trans <| forall_congr' fun y ↦
    partiallySemialgebraicAt_graph_iff_of_mem_maximalAtlas (ha y) (hy y) e

end Atlas

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {τ : (ι → ℝ) → N} {i : M → N}

/-- Pull property (A) back along an analytic map in the base whenever the pulled-back
graph is the graph of `f` on `D`. The two domains may differ. -/
theorem HasManifoldPropertyA.pullback (hτ : HasManifoldPropertyA J τ S)
    (hi : ContMDiff I J ω i)
    (hgraph : ∀ y x, (x ∈ S ∧ i y = τ x) ↔ (x ∈ D ∧ y = f x)) :
    HasManifoldPropertyA I f D := by
  intro y
  let c := writtenInExtChartAt I J y i
  have hc : ContDiffAt ℝ ω c (extChartAt I y y) := (hi y).contDiffAt_writtenInExtChartAt
  have hcy : c (extChartAt I y y) = extChartAt J (i y) (i y) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source y)
  have hp := (hcy.symm ▸ hτ (i y)).preimage_prodMap
    (hc.eventually (by simp)) (fun _ hz ↦ hz.analyticAt)
  have heq : ∀ᶠ u in 𝓝 (extChartAt I y y),
      (extChartAt J (i y)).symm (c u) = i ((extChartAt I y).symm u) :=
    ((hi y).continuousAt.comp_comp_extChartAt_symm_eventuallyEq (I := I) (I' := J) id).symm
  refine hp.congr heq ?_
  ext p
  apply and_congr_left
  intro h
  have he : (extChartAt J (i y)).symm (c p.1) = i ((extChartAt I y).symm p.1) := h
  simp only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq, he, hgraph]

/-- Restrict an ambient parametrization to the part over the range of an analytic injection
and lift it to the manifold. Neither properness nor an analytic inverse is needed. -/
theorem HasManifoldPropertyA.of_injective (hτ : HasManifoldPropertyA J τ S)
    (hi : ContMDiff I J ω i) (hinj : Function.Injective i)
    (hf : EqOn (i ∘ f) τ (S ∩ τ ⁻¹' range i)) :
    HasManifoldPropertyA I f (S ∩ τ ⁻¹' range i) := by
  apply hτ.pullback hi
  intro y x
  constructor
  · rintro ⟨hx, he⟩
    have hD : x ∈ S ∩ τ ⁻¹' range i := ⟨hx, y, he⟩
    exact ⟨hD, hinj (he.trans (hf hD).symm)⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx.1, hf hx⟩

end TauCeti
