/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Postcomposition with maps smooth on an open set

Let `κ : F → G` be a map between normed spaces which is `C^n` on an open set `W`, but not
necessarily elsewhere. For vector-valued `C^n` maps `u : M → F` the coordinate derivatives of
`κ ∘ u` at the points where `u` takes values in `W` depend continuously on `u` in the weak Whitney
topology: the derivative tests on `κ ∘ u` over a compact coordinate set, together with the
requirement that `u` takes values in `W` there, cut out an open set of maps
(`ContMDiffMap.isOpen_setOf_forall_mem_and_iteratedFDerivWithin_comp_mem`). The proof reads the
derivative of `κ ∘ u` through the Faà di Bruno formula.

Two consequences follow. A continuous family of maps valued in `W` stays continuous after
postcomposition with `κ` (`ContMDiffMap.continuous_of_coe_eq_comp`). And if a `C^n` map
`ι : N → F` turns every preferred chart of `N` into such a partial map, namely `extChartAt J y`
agrees on its source with `κ ∘ ι` for a map `κ` which is `C^n` on an open set `W` with
`ι ⁻¹' W` equal to that source, then the weak Whitney topology on the maps into `N` is the one
induced by postcomposition with `ι` (`ContMDiffMap.isInducing_comp_of_eqOn_comp_extChartAt`),
and postcomposition with `ι` is an embedding when `ι` is injective
(`ContMDiffMap.isEmbedding_comp_of_eqOn_comp_extChartAt`). This applies to the inclusions of the
unit sphere and of the closed unit ball into their ambient spaces, whose charts are restrictions
of stereographic projections and of inversions.

The weak topology convention follows M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1.
-/

public section

open Set Filter Topology Function
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [LocallyCompactSpace E] {κ : F → G} {W : Set F}

/-- Evaluating a vector-valued `C^n` map at the inverse chart image of a chart point is continuous
jointly in the map and the chart point, within the chart target. -/
private theorem tendsto_apply_extChartAt_symm {u₀ : C^n⟮I, M; 𝓘(𝕜, F), F⟯} {x : M} {w₀ : E}
    (hw₀ : w₀ ∈ (extChartAt I x).target) :
    Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦ q.1 ((extChartAt I x).symm q.2))
      (𝓝 u₀ ×ˢ 𝓝[(extChartAt I x).target] w₀) (𝓝 (u₀ ((extChartAt I x).symm w₀))) :=
  (continuous_eval_manifoldWeakWhitney.tendsto (u₀, (extChartAt I x).symm w₀)).comp
    (tendsto_fst.prodMk_nhds ((continuousOn_extChartAt_symm x _ hw₀).tendsto.comp tendsto_snd))

omit [LocallyCompactSpace E] in
/-- A vector-valued `C^n` map read through the inverse of a preferred chart of its source is `C^n`
within the chart target. -/
theorem contDiffWithinAt_comp_extChartAt_symm (u : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {x : M} {w : E}
    (hw : w ∈ (extChartAt I x).target) :
    ContDiffWithinAt 𝕜 n (u ∘ (extChartAt I x).symm) (extChartAt I x).target w := by
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
    u.contDiffWithinAt_extChartAt (y := (0 : F)) hw (by simp)

/-- The coordinate derivatives of a vector-valued `C^n` map, read through the inverse of a preferred
chart of its source, are continuous jointly in the map and the chart point. -/
theorem tendsto_ftaylorSeriesWithin_comp_extChartAt_symm {u₀ : C^n⟮I, M; 𝓘(𝕜, F), F⟯} {x : M}
    {w₀ : E} (hw₀ : w₀ ∈ (extChartAt I x).target) {k : ℕ} (hk : k ≤ n) :
    Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦
        ftaylorSeriesWithin 𝕜 (q.1 ∘ (extChartAt I x).symm) (extChartAt I x).target q.2 k)
      (𝓝 u₀ ×ˢ 𝓝[(extChartAt I x).target] w₀)
      (𝓝 (ftaylorSeriesWithin 𝕜 (u₀ ∘ (extChartAt I x).symm) (extChartAt I x).target w₀ k)) := by
  simpa only [ftaylorSeriesWithin, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] using
    tendsto_iteratedFDerivWithin_extChartAt (f₀ := u₀) (y := (0 : F)) hw₀ (by simp) hk

/-- The coordinate derivatives of `κ ∘ u`, for a map `κ` which is `C^n` on an open set `W`, are
continuous jointly in the vector-valued `C^n` map `u` and the chart point, at every chart point
which `u₀` maps into `W`. -/
theorem tendsto_iteratedFDerivWithin_comp_extChartAt_symm (hW : IsOpen W)
    (hκ : ContDiffOn 𝕜 n κ W) {u₀ : C^n⟮I, M; 𝓘(𝕜, F), F⟯} {x : M} {w₀ : E}
    (hw₀ : w₀ ∈ (extChartAt I x).target) (hu₀ : u₀ ((extChartAt I x).symm w₀) ∈ W) {m : ℕ}
    (hm : m ≤ n) :
    Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦
        iteratedFDerivWithin 𝕜 m (κ ∘ q.1 ∘ (extChartAt I x).symm) (extChartAt I x).target q.2)
      (𝓝 u₀ ×ˢ 𝓝[(extChartAt I x).target] w₀)
      (𝓝 (iteratedFDerivWithin 𝕜 m (κ ∘ u₀ ∘ (extChartAt I x).symm) (extChartAt I x).target
        w₀)) := by
  set φ := extChartAt I x
  set l := 𝓝 u₀ ×ˢ 𝓝[φ.target] w₀
  -- The coordinate derivatives of the inner map, read in the trivial chart of `F`.
  have hju (k : ℕ) (hk : k ≤ m) : Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦
      ftaylorSeriesWithin 𝕜 (q.1 ∘ φ.symm) φ.target q.2 k) l
      (𝓝 (ftaylorSeriesWithin 𝕜 (u₀ ∘ φ.symm) φ.target w₀ k)) :=
    tendsto_ftaylorSeriesWithin_comp_extChartAt_symm hw₀ ((Nat.cast_le.mpr hk).trans hm)
  -- The values of the inner map converge within `W`.
  have hval : Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦ q.1 (φ.symm q.2)) l
      (𝓝 (u₀ (φ.symm w₀))) :=
    tendsto_apply_extChartAt_symm hw₀
  have hW' : ∀ᶠ q in l, q.1 (φ.symm q.2) ∈ W := hval.eventually (hW.mem_nhds hu₀)
  have hvalW : Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦ q.1 (φ.symm q.2)) l
      (𝓝[W] (u₀ (φ.symm w₀))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hval, hW'⟩
  -- The derivatives of the outer map along the moving value.
  have hjκ (k : ℕ) (hk : k ≤ m) : Tendsto (fun q : C^n⟮I, M; 𝓘(𝕜, F), F⟯ × E ↦
      ftaylorSeriesWithin 𝕜 κ W (q.1 (φ.symm q.2)) k) l
      (𝓝 (ftaylorSeriesWithin 𝕜 κ W (u₀ (φ.symm w₀)) k)) :=
    ((hκ.continuousOn_iteratedFDerivWithin ((Nat.cast_le.mpr hk).trans hm) hW.uniqueDiffOn)
      _ hu₀).tendsto.comp hvalW
  -- Near the limit, the derivative of the composite is the Faà di Bruno composition.
  have hfdb (u : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {w : E} (hw : w ∈ φ.target) (huw : u (φ.symm w) ∈ W) :
      iteratedFDerivWithin 𝕜 m (κ ∘ u ∘ φ.symm) φ.target w =
        (ftaylorSeriesWithin 𝕜 κ W (u (φ.symm w))).taylorComp
          (ftaylorSeriesWithin 𝕜 (u ∘ φ.symm) φ.target w) m := by
    exact iteratedFDerivWithin_comp_of_eventually_mem (g := κ) (f := u ∘ φ.symm) (hκ _ huw)
      (u.contDiffWithinAt_comp_extChartAt_symm hw)
      hW.uniqueDiffOn (uniqueDiffOn_extChartAt_target x) hw
      ((map_continuous u).continuousAt.comp_continuousWithinAt
        (continuousOn_extChartAt_symm x w hw) |>.preimage_mem_nhdsWithin (hW.mem_nhds huw)) hm
  have h := (Filter.Tendsto.taylorComp hjκ fun k _ hk ↦ hju k hk).congr' <| by
    filter_upwards [hW', tendsto_snd.eventually self_mem_nhdsWithin] with q hq hq'
    exact (hfdb q.1 hq' hq).symm
  rwa [← hfdb u₀ hw₀ hu₀] at h

/-- **Derivative tests through a partial map are open.** For a map `κ` which is `C^n` on an open
set `W`, the vector-valued `C^n` maps `u` which send the points of a compact coordinate set `K`
into `W`, and for which the `m`-th coordinate derivative of `κ ∘ u` on `K` lies in an open set
`V`, form an open set in the weak Whitney topology. -/
theorem isOpen_setOf_forall_mem_and_iteratedFDerivWithin_comp_mem (hW : IsOpen W)
    (hκ : ContDiffOn 𝕜 n κ W) (x : M) {m : ℕ} (hm : m ≤ n) {K : Set (extChartAt I x).target}
    (hK : IsCompact K) {V : Set (E [×m]→L[𝕜] G)} (hV : IsOpen V) :
    IsOpen {u : C^n⟮I, M; 𝓘(𝕜, F), F⟯ | ∀ z ∈ K, u ((extChartAt I x).symm z) ∈ W ∧
      iteratedFDerivWithin 𝕜 m (κ ∘ u ∘ (extChartAt I x).symm) (extChartAt I x).target z ∈ V} := by
  refine isOpen_iff_mem_nhds.mpr fun u₀ hu₀ ↦ ?_
  -- A compactness argument over `K` reduces the test to a neighbourhood of each of its points.
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  obtain ⟨h₁, h₂⟩ := hu₀ w hw
  have hlim := tendsto_iteratedFDerivWithin_comp_extChartAt_symm hW hκ w.property h₁ hm
  have h := ((tendsto_apply_extChartAt_symm w.property).eventually (hW.mem_nhds h₁)).and
    (hlim.eventually_mem (hV.mem_nhds h₂))
  rw [nhds_prod_eq]
  exact (tendsto_id.prodMap (map_nhds_subtypeVal w).le).eventually h

/-- **Postcomposition with a partial map is continuous.** If `κ` is `C^n` on an open set `W`, a
continuous family `h` of vector-valued `C^n` maps with values in `W` gives a continuous family of
`C^n` maps `κ ∘ h p`. -/
theorem continuous_of_coe_eq_comp (hW : IsOpen W) (hκ : ContDiffOn 𝕜 n κ W) {X : Type*}
    [TopologicalSpace X] {h : X → C^n⟮I, M; 𝓘(𝕜, F), F⟯} (hh : Continuous h)
    (hhW : ∀ p z, h p z ∈ W) {g : X → C^n⟮I, M; 𝓘(𝕜, G), G⟯} (hg : ∀ p, ⇑(g p) = κ ∘ h p) :
    Continuous g := by
  refine continuous_manifoldWeakWhitney_iff.mpr fun x y m hm K hK V hV ↦ ?_
  have hpre : g ⁻¹' chartJetSet x y m K V = h ⁻¹' {u | ∀ z ∈ K,
      u ((extChartAt I x).symm z) ∈ W ∧ iteratedFDerivWithin 𝕜 m
        (κ ∘ u ∘ (extChartAt I x).symm) (extChartAt I x).target z ∈ V} := by
    ext p
    simp only [mem_preimage, mem_chartJetSet, extChartAt_model_space_eq_id,
      PartialEquiv.refl_source, mem_univ, true_and, PartialEquiv.refl_coe, Function.id_comp,
      hg p, mem_ofPred_eq, hhW p _]
    rw [Function.comp_assoc]
  rw [hpre]
  exact (isOpen_setOf_forall_mem_and_iteratedFDerivWithin_comp_mem hW hκ x hm hK hV).preimage hh

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J : ModelWithCorners 𝕜 F' G'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J n N]

/-- **Postcomposition with `ι` induces the weak Whitney topology on maps into `N`** when every
preferred chart of `N` factors through `ι` on its source: for each `y : N` there is a map `κ`,
`C^n` on an open set `W` whose preimage under `ι` is the chart source, with `κ ∘ ι` equal to the
extended chart at `y` on its source. -/
theorem isInducing_comp_of_eqOn_comp_extChartAt (ι : C^n⟮J, N; 𝓘(𝕜, F), F⟯)
    (hι : ∀ y : N, ∃ κ : F → F', ∃ W : Set F, IsOpen W ∧ ContDiffOn 𝕜 n κ W ∧
      ι ⁻¹' W = (extChartAt J y).source ∧ EqOn (κ ∘ ι) (extChartAt J y) (extChartAt J y).source) :
    IsInducing fun f : C^n⟮I, M; J, N⟯ ↦ ι.comp f := by
  have hc := continuous_postcomp_manifoldWeakWhitney (I := I) (M := M) ι
  refine ⟨le_antisymm hc.le_induced ?_⟩
  rw [← continuous_id_iff_le]
  -- Give the source the induced topology; every chart test is then the preimage of an open set.
  let _ : TopologicalSpace C^n⟮I, M; J, N⟯ := .induced (fun f ↦ ι.comp f) inferInstance
  apply continuous_manifoldWeakWhitney_iff.mpr
  intro x y m hm K hK V hV
  obtain ⟨κ, W, hW, hκ, hιW, hκι⟩ := hι y
  refine isOpen_induced_iff.mpr ⟨_,
    isOpen_setOf_forall_mem_and_iteratedFDerivWithin_comp_mem hW hκ x hm hK hV, ?_⟩
  ext f
  simp only [mem_preimage, mem_ofPred_eq, id_eq, mem_chartJetSet, ContMDiffMap.comp_apply]
  refine forall₂_congr fun z _ ↦ ?_
  have hsrc : ι (f ((extChartAt I x).symm z)) ∈ W ↔
      f ((extChartAt I x).symm z) ∈ (extChartAt J y).source := by
    rw [← mem_preimage, hιW]
  rw [hsrc]
  refine and_congr_right fun hz ↦ ?_
  -- Near `z` the chart reading of `f` and the reading of `ι ∘ f` through `κ` agree.
  have heq : κ ∘ (ι.comp f) ∘ (extChartAt I x).symm =ᶠ[𝓝[(extChartAt I x).target] (z : E)]
      extChartAt J y ∘ f ∘ (extChartAt I x).symm :=
    ((map_continuous f).continuousAt.eventually_mem_extChartAt_source z.property hz).mono
      fun v hv ↦ hκι hv
  rw [heq.iteratedFDerivWithin_eq (hκι hz)]

/-- **Postcomposition with an injective `ι` embeds the maps into `N`** when every preferred chart
of `N` factors through `ι` on its source, as in
`ContMDiffMap.isInducing_comp_of_eqOn_comp_extChartAt`. -/
theorem isEmbedding_comp_of_eqOn_comp_extChartAt (ι : C^n⟮J, N; 𝓘(𝕜, F), F⟯)
    (hinj : Injective ι)
    (hι : ∀ y : N, ∃ κ : F → F', ∃ W : Set F, IsOpen W ∧ ContDiffOn 𝕜 n κ W ∧
      ι ⁻¹' W = (extChartAt J y).source ∧ EqOn (κ ∘ ι) (extChartAt J y) (extChartAt J y).source) :
    IsEmbedding fun f : C^n⟮I, M; J, N⟯ ↦ ι.comp f :=
  ⟨isInducing_comp_of_eqOn_comp_extChartAt ι hι, fun f g hfg ↦ ext fun z ↦
    hinj (by simpa only [comp_apply] using congrArg (· z) hfg)⟩

end ContMDiffMap
