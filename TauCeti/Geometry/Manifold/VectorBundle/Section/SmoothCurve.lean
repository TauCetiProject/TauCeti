/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.ContDiff.TimeDerivative
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Smooth curves of sections are jointly smooth families

Fix a covering family of frames of a smooth vector bundle `V → M` over a boundaryless manifold
whose model space is locally compact, and give the smooth sections the `C^∞` topology
`ContMDiffSection.frameTopology` of compact convergence of all frame-coefficient derivatives. A
curve `t ↦ c t` of smooth sections which is differentiable to all orders in this topology, in the
sense that there are curves `c j` with `c 0 = c` whose difference quotients
`(c j u - c j t) / (u - t)` converge to `c (j + 1) t`, is a jointly smooth family: the map
`(t, x) ↦ c t x` from `ℝ × M` to the total space is smooth
(`ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope`).

This is a converse of `ContMDiffSection.continuous_frameTopology_of_contMDiff`, which says that a
jointly smooth family of sections is a continuous curve in the `C^∞` topology. Its use is to
recognize as a jointly smooth family a curve of sections obtained by applying to a smooth family a
continuous linear operator on smooth sections that is not local, such as the primitive selector
`d* ∘ G` of Hodge theory: such an operator preserves the convergence of difference quotients, but
not joint smoothness in any evident way.

The proof reads the frame coefficients in the chart at a point. Continuity of the curves `c j` in
the `C^∞` topology makes every chart derivative of the coefficients jointly continuous in the time
and the chart point, since the chart target is locally compact, and the convergence of the
difference quotients, evaluated by the continuous linear chart-jet maps, makes the time derivative
of each chart derivative of the coefficients of `c j` the corresponding chart derivative of the
coefficients of `c (j + 1)`. These are the hypotheses of the joint smoothness criterion
`TauCeti.contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv`.

## Main results

* `ContMDiffSection.contMDiff_totalSpace_of_tendsto_slope`: a curve of smooth sections that is
  differentiable to all orders in the `C^∞` topology is jointly smooth on `ℝ × M`.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace Function
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The chart derivatives of the frame coefficients of a curve of sections that is differentiable
to all orders in the `C^∞` topology are jointly smooth in the time and the chart point. -/
private theorem contDiffOn_uncurry_frameCoordinates_comp_extChartAt_symm
    {c : ℕ → ℝ → Cₛ^∞⟮I; F, V⟯}
    (hc : letI := frameTopology (I := I) (n := ∞) e U hU
      ∀ j t, Tendsto (slope (c j) t) (𝓝[≠] t) (𝓝 (c (j + 1) t))) (i : ι) (x : U i) :
    ContDiffOn ℝ ∞
      (uncurry fun t ↦ (e i).frameCoordinates (hU i) (c 0 t) ∘ (extChartAt I x).symm)
      (univ ×ˢ (extChartAt I x).target) := by
  let _ := frameTopology (I := I) (n := ∞) e U hU
  have := isTopologicalAddGroup_frameTopology (I := I) (n := ∞) e U hU
  have := continuousSMul_frameTopology (I := I) (n := ∞) e U hU
  have hΩ : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have : LocallyCompactSpace (extChartAt I x).target := hΩ.locallyCompactSpace
  have hm (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let f : ℕ → ℝ → E → F := fun j t ↦ (e i).frameCoordinates (hU i) (c j t) ∘ (extChartAt I x).symm
  -- On the open chart target the derivatives of `f j t` are the chart jets of the coefficients.
  have hjet (j : ℕ) (t : ℝ) (m : ℕ) {z : E} (hz : z ∈ (extChartAt I x).target) :
      iteratedFDeriv ℝ m (f j t) z =
        ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) (c j t)) x m (hm m)
          ⟨z, hz⟩ := by
    rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, iteratedFDerivWithin_of_isOpen m hΩ hz]
  refine TauCeti.contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv (f := f) hΩ isOpen_univ
    (fun j t _ ↦ (((e i).frameCoordinates (hU i) (c j t)).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x)).contDiffOn) (fun j m ↦ ?_) (fun j m t _ z hz ↦ ?_)
  · -- Continuity of the curve makes the chart jets jointly continuous.
    have hg := (continuous_frameTopology_iff e U hU).1
      (continuous_iff_continuousAt.2 fun t ↦ TauCeti.continuousAt_of_tendsto_slope (hc j t))
      i x m (hm m)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have heq : domRestrict (univ ×ˢ (extChartAt I x).target)
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (f j p.1) p.2) = fun w ↦
          ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) (c j w.val.1)) x m
            (hm m) ⟨w.val.2, (mem_prod.1 w.property).2⟩ :=
      funext fun w ↦ hjet j w.val.1 m (mem_prod.1 w.property).2
    rw [heq]
    exact continuous_eval.comp ((hg.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
  · -- The difference quotients, read by a continuous linear chart jet, give the time derivative.
    simp only [hjet _ _ m hz]
    let J := (e i).frameJetAt (hU i) x m (hm m) ⟨z, hz⟩
    have hJ : Tendsto (slope (fun s ↦ J (c j s)) t) (𝓝[≠] t) (𝓝 (J (c (j + 1) t))) := by
      refine (((continuous_frameJetAt e U hU i x m (hm m) ⟨z, hz⟩).tendsto _).comp
        (hc j t)).congr fun s ↦ ?_
      exact (J.slope_comp (c j) t s).symm
    simpa only [J, Trivialization.frameJetAt_apply] using hasDerivAt_iff_tendsto_slope.2 hJ

omit [LocallyCompactSpace E] [IsManifold I ∞ M] in
/-- A family of sections whose frame coefficients, read in the chart at `x₀`, are jointly smooth
on the product of the line with the chart target is jointly smooth at every `(t₀, x₀)`. -/
private theorem contMDiffAt_totalSpace_of_contDiffOn_frameCoordinates {s : ℝ → Cₛ^∞⟮I; F, V⟯}
    {i : ι} {x₀ : M} (hi : x₀ ∈ U i)
    (hs : ContDiffOn ℝ ∞
      (uncurry fun t ↦ (e i).frameCoordinates (hU i) (s t) ∘
        (extChartAt I (⟨x₀, hi⟩ : U i)).symm)
      (univ ×ˢ (extChartAt I (⟨x₀, hi⟩ : U i)).target)) (t₀ : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (s z.1 z.2)) (t₀, x₀) := by
  let x : U i := ⟨x₀, hi⟩
  rw [ContMDiffAt, (e i).contMDiffWithinAt_iff ((e i).mem_source.2 (hU i hi))]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  rw [contMDiffWithinAt_univ]
  -- The chart of the frame domain at `x` computes the ambient chart at `x₀`.
  have hz₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x).target := by
    have h := mem_extChartAt_target (I := I) x
    rw [Opens.extChartAt_apply] at h
    exact h
  have hGm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (uncurry fun t ↦ (e i).frameCoordinates (hU i) (s t) ∘ (extChartAt I x).symm)
      (t₀, extChartAt I x₀ x₀) :=
    contMDiffAt_prod_modelWithCornersSelf_iff.2
      (hs.contDiffAt (((isOpen_univ.prod (isOpen_extChartAt_target x))).mem_nhds
        ⟨mem_univ _, hz₀⟩)).contMDiffAt
  have hΨ := (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞) (p := (t₀, x₀))).prodMk
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := x₀)).comp (t₀, x₀)
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := I) (n := ∞) (p := (t₀, x₀))))
  refine (hGm.comp (t₀, x₀) hΨ).congr_of_eventuallyEq ?_
  -- Near `(t₀, x₀)` the coefficient map is the chart coefficient function after the chart.
  have hnhds : univ ×ˢ ((extChartAt I x₀).source ∩ U i) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_univ.prod ((isOpen_extChartAt_source x₀).inter (U i).isOpen)).mem_nhds
      ⟨mem_univ _, mem_extChartAt_source x₀, hi⟩
  filter_upwards [hnhds] with p hp
  obtain ⟨-, hps, hpU⟩ := hp
  have hmem : extChartAt I x₀ p.2 ∈ (extChartAt I x).target := by
    rw [Opens.extChartAt_target_eq]
    exact ⟨(extChartAt I x₀).map_source hps, by
      simpa only [mem_preimage, x, (extChartAt I x₀).left_inv hps] using hpU⟩
  have hsymm : ((extChartAt I x).symm (extChartAt I x₀ p.2) : M) = p.2 := by
    rw [Opens.coe_extChartAt_symm_apply _ x hmem]
    exact (extChartAt I x₀).left_inv hps
  simp only [comp_apply, uncurry_apply_pair, Trivialization.frameCoordinates_apply]
  exact congrArg (fun y : M ↦ (e i ⟨y, s p.1 y⟩).2) hsymm.symm

/-- **Smooth curves of sections are jointly smooth.** For a covering family of frames of a smooth
vector bundle over a boundaryless manifold with locally compact model space, let `c j` be curves of
smooth sections such that, for the `C^∞` topology of these frames, the difference quotients of
`c j` at every time `t` converge to `c (j + 1) t`. Then `(t, x) ↦ c 0 t x` is smooth from `ℝ × M`
to the total space. -/
theorem contMDiff_totalSpace_of_tendsto_slope (hcover : ∀ x, ∃ i, x ∈ U i)
    {c : ℕ → ℝ → Cₛ^∞⟮I; F, V⟯}
    (hc : letI := frameTopology (I := I) (n := ∞) e U hU
      ∀ j t, Tendsto (slope (c j) t) (𝓝[≠] t) (𝓝 (c (j + 1) t))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun z : ℝ × M ↦ TotalSpace.mk' F z.2 (c 0 z.1 z.2) := by
  rintro ⟨t₀, x₀⟩
  obtain ⟨i, hi⟩ := hcover x₀
  exact contMDiffAt_totalSpace_of_contDiffOn_frameCoordinates e U hU hi
    (contDiffOn_uncurry_frameCoordinates_comp_extChartAt_symm e U hU hc i ⟨x₀, hi⟩) t₀

end ContMDiffSection
