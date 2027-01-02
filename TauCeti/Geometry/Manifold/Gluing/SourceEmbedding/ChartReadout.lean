/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.JetConvergence
public import TauCeti.Topology.MetricSpace.ChartDistance.Transition
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Topology.Compactness.Compact

/-! # First derivative of the actual second-chart readout

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff

namespace TauCeti.SourceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Over a compact subset of the first-coordinate overlap, the representatives agree
eventually with the inverse of the actual second source chart. -/
private theorem eventually_realized_on_compact {Z : Type*} [MetricSpace Z]
    {U V : Opens E} {c₁ : U → Z} {c₂ : V → Z}
    {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)] {e₁ : ∀ n, U → Y n} {e₂ : ∀ n, V → Y n}
    (hc₁ : Continuous c₁) {a : ℝ} (ha : 0 < a)
    (he : ∀ᶠ n in atTop, IsOpenEmbedding (e₂ n) ∧
      ∀ u v, a * dist u v ≤ dist (e₂ n u) (e₂ n v))
    (hconn : ∀ (y : V) r, ∀ᶠ n in atTop, IsPreconnected (Metric.ball (e₂ n y) r))
    (hdist : TendstoLocallyUniformly
      (fun n (p : U × V) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) atTop)
    {C : Set U} (hC : IsCompact C) (hCO : C ⊆ c₁ ⁻¹' range c₂) :
    ∀ᶠ n in atTop, ∀ x ∈ C, e₁ n x ∈ range (e₂ n) := by
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have hnear (x : U) (hx : x ∈ C) : ∃ A ∈ 𝓝 x,
      ∀ᶠ n in atTop, ∀ w ∈ A, e₁ n w ∈ range (e₂ n) := by
    obtain ⟨y, hy⟩ := hCO hx
    obtain ⟨A, hA, K, _, hK⟩ :=
    exists_nhds_eventually_mem_sourceChart_image hy.symm ha
      hc₁ hdist he (hconn y)
    exact ⟨A, hA, hK.mono fun _ hn w hw ↦ image_subset_range _ _ (hn w hw)⟩
  obtain ⟨A, _, hCA, hA⟩ := hC.exists_isOpen_eventually_forall hnear
  exact hA.mono fun _ hn x hx ↦ hn x (hCA hx)

/-- In second-chart coordinates the composed readout tends to the identity locally uniformly
in value and uniformly on compact sets in operator norm. The representative is the actual
inverse source readout on each compact subset of the overlap, eventually. -/
public theorem tendstoLocallyUniformlyOn_transition_comp_symm
    {Z : Type*} [MetricSpace Z]
    {U V : Opens E} [Nonempty V] {c₁ : U → Z} {c₂ : V → Z}
    {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)] {e₁ : ∀ n, U → Y n} {e₂ : ∀ n, V → Y n}
    (hc₁ : Continuous c₁) (hc₂ : IsOpenEmbedding c₂) {a : ℝ} (ha : 0 < a)
    (he : ∀ᶠ n in atTop, IsOpenEmbedding (e₂ n) ∧
      ∀ u v, a * dist u v ≤ dist (e₂ n u) (e₂ n v))
    (hconn : ∀ (y : V) r, ∀ᶠ n in atTop, IsPreconnected (Metric.ball (e₂ n y) r))
    (hdist : TendstoLocallyUniformly
      (fun n (p : U × V) ↦ dist (e₁ n p.1) (e₂ n p.2))
      (fun p ↦ dist (c₁ p.1) (c₂ p.2)) atTop)
    (T : OpenPartialHomeomorph E E) (hT : ContDiffOn ℝ ∞ T T.source)
    (hI : ContDiffOn ℝ ∞ T.symm T.target)
    (hmatch : ∀ x ∈ T.source, ∃ u : U, ∃ v : V,
      (u : E) = x ∧ (v : E) = T x ∧ c₁ u = c₂ v)
    (f : ℕ → E → E)
    (hrep : ∀ᶠ n in atTop, ∀ x : U, ∀ y : V, e₁ n x = e₂ n y → f n x = (y : E))
    (hs : ∀ x ∈ T.source, ∃ A ⊆ T.source, IsOpen A ∧ x ∈ A ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) A)
    (hb : ∀ C, IsCompact C → C ⊆ T.source → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ n in atTop, ∀ x ∈ C, ‖iteratedFDeriv ℝ m (f n) x‖ ≤ B) :
    let r := fun n ↦ f n ∘ T.symm
    (∀ y ∈ T.target, ∃ A, IsOpen A ∧ y ∈ A ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (r n) A) ∧
    TendstoLocallyUniformlyOn r id atTop T.target ∧
    (∀ C, IsCompact C → C ⊆ T.target → TendstoUniformlyOn (fun n ↦ fderiv ℝ (r n))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop C) ∧
    ∀ C, IsCompact C → C ⊆ T.target → ∀ᶠ n in atTop, ∀ y ∈ C,
      ∃ (u : U) (v : V), (u : E) = T.symm y ∧ e₁ n u = e₂ n v ∧ r n y = (v : E) := by
  let S : ℕ → U → V := fun n x ↦ Function.invFun (e₂ n) (e₁ n x)
  have hlim := tendsto_transition_of_chartDistances hc₁ hc₂ (he.mono fun _ ↦ And.left)
    ha hconn (he.mono fun _ ↦ And.right) hdist (fun n (u : U) ↦ f n u) hrep
  have hpoint (x : E) (hx : x ∈ T.source) :
      Tendsto (fun n ↦ f n x) atTop (𝓝 (T x)) := by
    obtain ⟨u, v, rfl, hv, huv⟩ := hmatch x hx
    simpa only [hv] using hlim u v huv
  have hsrc : MapsTo T.symm T.target T.source := fun _ hy ↦ T.map_target hy
  have hval := tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.mp
    (tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto hpoint hs hb 0)
  have hder := TendstoLocallyUniformlyOn.fderiv_of_iteratedFDeriv_one
    (tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto hpoint hs hb 1)
  have hreg (x : E) (hx : x ∈ T.source) : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x,
      DifferentiableAt ℝ (f p.1) p.2 := by
    obtain ⟨A, _, hA, hxA, hsA⟩ := hs x hx
    exact (hsA.mono fun _ hn ↦ hn.differentiableOn (by simp)).eventually_prod_nhds_differentiableAt
      hA x hxA
  obtain ⟨hv, hd⟩ := hval.comp_and_fderiv_comp_of_contDiffOn hder T.open_source T.open_target hsrc
    (hI.of_le (by simp)) (hT.differentiableOn (by simp)) hreg
  have hTI : EqOn (T ∘ T.symm) id T.target := fun _ ↦ T.right_inv
  refine ⟨?_, hv.congr_right hTI, fun C hC hCT ↦ ?_, ?_⟩
  · intro y hy
    obtain ⟨A, _, hA, hyA, heA⟩ := hs (T.symm y) (hsrc hy)
    refine ⟨T.target ∩ T.symm ⁻¹' A, T.isOpen_inter_preimage_symm hA, ⟨hy, hyA⟩,
      heA.mono fun _ hn ↦ hn.comp (hI.mono inter_subset_left) inter_subset_right⟩
  · refine ((hd.mono hCT).tendstoUniformlyOn hC).congr_right fun x hx ↦ ?_
    exact (eventuallyEq_of_mem (T.open_target.mem_nhds (hCT hx)) hTI).fderiv_eq.trans fderiv_id
  · intro C hC hCT
    have hU : T.symm '' C ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, _, hu, _, _⟩ := hmatch (T.symm y) (hsrc (hCT hy))
      exact hu ▸ u.property
    let A : Set U := Subtype.val ⁻¹' (T.symm '' C)
    have hA : IsCompact A := IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (hC.image_of_continuousOn (hI.continuousOn.mono hCT)) (Subtype.range_coe.symm ▸ hU)
    have hAO : A ⊆ c₁ ⁻¹' range c₂ := by
      intro u hu
      obtain ⟨y, hy, heq⟩ := hu
      obtain ⟨w, v, hw, _, hv⟩ := hmatch (T.symm y) (hsrc (hCT hy))
      have hwu : w = u := Subtype.ext (hw.trans heq)
      exact ⟨v, (hwu ▸ hv).symm⟩
    filter_upwards [eventually_realized_on_compact hc₁ ha he hconn hdist hA hAO, hrep]
      with n hn hr y hy
    let u : U := ⟨T.symm y, hU (mem_image_of_mem _ hy)⟩
    have hu := hn u (mem_image_of_mem _ hy)
    exact ⟨u, S n u, rfl, (Function.invFun_eq hu).symm, hr u (S n u) (Function.invFun_eq hu).symm⟩

end TauCeti.SourceEmbedding
