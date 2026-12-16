/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.LinearAlgebra.Dimension.Prod
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Preferred charts of a height band

On the band of the height projection `M × ℝ → ℝ`, the ambient preferred chart and the
preferred band chart differ by an affine isomorphism, even on the two faces. Thus the
smoothness test by ambient inclusion of `TauCeti.contMDiffOn_subtypeVal_comp_scalarRegularBand_iff`
extends to every order and requires no compatibility between different charts of `M`.
-/

public section

open Module Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} (hn : finrank ℝ E = n) {a b : ℝ} (hab : a < b)

/-- In a neighborhood of each point of the height band the extended chart is an affine
change of ambient coordinates. On either face `TauCeti.scalarSubmersionChartAt_extend_snd`
identifies the submersion coordinates with centered ambient coordinates. -/
theorem exists_extChartAt_scalarRegularBand_snd
    (x : (Prod.snd ⁻¹' Icc a b : Set (M × ℝ))) :
    letI := scalarRegularBandChartedSpace (M := M × ℝ) (contMDiff_snd (I := I) (J := 𝓘(ℝ)))
      (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab
    ∃ (L : (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (c : EuclideanSpace ℝ (Fin (n + 1))),
      ∀ᶠ w in 𝓝 x, extChartAt (𝓡∂ (n + 1)) x w =
        L (extChartAt (I.prod 𝓘(ℝ)) x.val w.val - extChartAt (I.prod 𝓘(ℝ)) x.val x.val) + c := by
  have hd := finrank_prod_ring hn
  have hr := isRegularValue_snd (I := I) (J := 𝓘(ℝ)) (M := M) (N := ℝ)
  have hf : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) 1 (Prod.snd : M × ℝ → ℝ) := contMDiff_snd
  let e := scalarRegularBandChartAt hf hd (hr a) (hr b) x
  have hs := e.open_source.mem_nhds (mem_scalarRegularBandChartAt_source hf hd (hr a) (hr b) hab x)
  have ht := continuous_subtypeVal.continuousAt (x := x) |>.preimage_mem_nhds
    ((chartAt (ModelProd H ℝ) x.val).open_source.mem_nhds (mem_chart_source _ _))
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    scalarRegularBandChartedSpace_chartAt, modelWithCornersEuclideanHalfSpace_toFun]
  by_cases hxa : x.val.2 = a
  · refine ⟨scalarRegularBandLowerFaceEquiv hd ((hr a).isRegularPoint hxa), 0, ?_⟩
    filter_upwards [hs, ht] with w hw hw'
    rw [scalarRegularBandChartAt_apply_of_eq_left hf hd (hr a) (hr b) hxa hw,
      scalarSubmersionChartAt_extend_snd (mem_preimage.mp hw'), add_zero]
    rfl
  by_cases hxb : x.val.2 = b
  · refine ⟨scalarRegularSublevelFaceEquiv hd ((hr b).isRegularPoint hxb), 0, ?_⟩
    filter_upwards [hs, ht] with w hw hw'
    rw [scalarRegularBandChartAt_apply_of_eq_right hf hd (hr a) (hr b) hxb hw,
      scalarSubmersionChartAt_extend_snd (mem_preimage.mp hw'), add_zero]
    rfl
  obtain ⟨r, -, -, he⟩ := exists_scalarRegularBandChartAt_of_mem_Ioo hf hd (hr a) (hr b)
    (x := x) ⟨x.property.1.lt_of_ne (Ne.symm hxa), x.property.2.lt_of_ne hxb⟩
  refine ⟨.ofFinrankEq (by rw [hd, finrank_euclideanSpace_fin]),
    EuclideanSpace.single 0 (2 * r), ?_⟩
  filter_upwards [hs] with w hw using (he w hw).2

/-- A map into the regular band of the second projection is smooth exactly when its
ambient map is smooth, even for an arbitrary charted first factor. -/
theorem contMDiff_subtypeVal_comp_scalarRegularBand_snd_iff {E' H' X : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H' X] {k : ℕ∞ω}
    {g : X → (Prod.snd ⁻¹' Icc a b : Set (M × ℝ))} :
    letI := scalarRegularBandChartedSpace (M := M × ℝ) (contMDiff_snd (I := I) (J := 𝓘(ℝ)))
      (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab
    ContMDiff J (I.prod 𝓘(ℝ)) k (Subtype.val ∘ g) ↔ ContMDiff J (𝓡∂ (n + 1)) k g := by
  let := scalarRegularBandChartedSpace (M := M × ℝ) (contMDiff_snd (I := I) (J := 𝓘(ℝ)))
    (finrank_prod_ring hn) (isRegularValue_snd a) (isRegularValue_snd b) hab
  apply forall_congr'
  intro x
  obtain ⟨L, c, he⟩ := exists_extChartAt_scalarRegularBand_snd (I := I) hn hab (g x)
  rw [contMDiffAt_iff_target, contMDiffAt_iff_target (f := g),
    ← Topology.IsInducing.subtypeVal.continuousAt_iff]
  refine and_congr_right fun hc ↦ ?_
  have he' := hc.tendsto.eventually he
  let z := extChartAt (I.prod 𝓘(ℝ)) (g x).val (g x).val
  constructor
  · intro hd
    have hl := L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (hd.sub (contMDiffAt_const (c := z)))
    exact (hl.add (contMDiffAt_const (c := c))).congr_of_eventuallyEq he'
  · intro hd
    have hl := L.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (hd.sub (contMDiffAt_const (c := c)))
    refine (hl.add (contMDiffAt_const (c := z))).congr_of_eventuallyEq ?_
    filter_upwards [he'] with y hy
    simp only [Pi.add_apply, Function.comp_apply, hy, add_sub_cancel_right,
      ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, z, sub_add_cancel]

end TauCeti
