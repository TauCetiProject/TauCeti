/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteRealizedSource
import TauCeti.Topology.Compactness.Compact

/-! # First-order coordinate limits of the finite source comparisons

The inverse source-chart coordinates of the comparison maps converge to the identity
in value and first derivative on the part of each chart covered by the comparison domain.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace TauCeti.SourceEmbedding

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace Z] {U : ι → Opens E} {c : ∀ i, U i → Z}
  {M : ℕ → Type*} [∀ k, MetricSpace (M k)] {e : ∀ k i, U i → M k}

/-- On the part of any realized chart inside the old domain, its actual inverse source
readout converges locally uniformly to the identity in value and derivative. On compact
subsets the source chart eventually contains the comparison maps' images and the readout
is eventually smooth. -/
public theorem HasLocalSourceModels.tendstoLocallyUniformlyOn_inverseChartReadout
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    (he : ∀ i, ∀ᶠ k in atTop, IsOpenEmbedding (e k i)) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (hlower : ∀ i, ∀ᶠ k in atTop, ∀ u v, b i * dist u v ≤ dist (e k i u) (e k i v))
    (hconn : ∀ i (x : U i) r, ∀ᶠ k in atTop, IsPreconnected (Metric.ball (e k i x) r))
    (hpair : ∀ i j, TendstoLocallyUniformly
      (fun k (xy : U i × U j) ↦ dist (e k i xy.1) (e k j xy.2))
      (fun xy ↦ dist (c i xy.1) (c j xy.2)) atTop)
    (f : ι → ι → ℕ → E → E)
    (hrep : ∀ i j, ∀ᶠ k in atTop, ∀ (x : U i) (y : U j),
      e k i x = e k j y → f i j k x = (y : E))
    (hs : ∀ i j (x : U i), c i x ∈ range (c j) → ∃ O : Set E, IsOpen O ∧ (x : E) ∈ O ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (f i j k) O)
    (hbound : ∀ i j (C : Set E), IsCompact C →
      C ⊆ Subtype.val '' (c i ⁻¹' range (c j)) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ C, ‖iteratedFDeriv ℝ m (f i j k) z‖ ≤ B)
    {F : ∀ k, Z → M k} {V : Set Z} (h : HasLocalSourceModels c e F V) (i : ι) :
    let Ω := Subtype.val '' (c i ⁻¹' V)
    let r k := inverseChartReadout (fun y : (univ : Set (U i)) ↦ c i y) (e k i) (F k)
    TendstoLocallyUniformlyOn r id atTop Ω ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (r k))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop Ω ∧
      ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ Ω ∧
        ∀ᶠ k in atTop, (∀ y : U i, (y : E) ∈ O → F k (c i y) ∈ range (e k i)) ∧
          ContDiffOn ℝ ∞ (r k) O := by
  let Ω := Subtype.val '' (c i ⁻¹' V)
  let r k := inverseChartReadout (fun y : (univ : Set (U i)) ↦ c i y) (e k i) (F k)
  have hV := h.isOpen hc
  have hΩ : IsOpen Ω := (U i).isOpen.isOpenMap_subtypeVal _ (hV.preimage (hc i).continuous)
  have hloc (x : E) (hx : x ∈ Ω) : ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ O ⊆ Ω ∧
      (∀ᶠ k in atTop, (∀ y : U i, (y : E) ∈ O → F k (c i y) ∈ range (e k i)) ∧
        ContDiffOn ℝ ∞ (r k) O) ∧ TendstoUniformlyOn r id atTop O ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (r k))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop O := by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨j, B, hB, ⟨u, hu, huy⟩, _, a, ha, hav, had, hF⟩ := h.local_model (c i y) hy
    obtain ⟨O, hO, hyO, hsm, hv, hd⟩ := exists_readout_near_realizedRetainedChart
      hc hdeck (hb i) ((he i).and (hlower i))
      (hconn i) (hpair j i) (f j i)
      (hrep j i) (hs j i) (hbound j i) hB F a ha hav had (eventually_eq_of_model hF) hu huy
    exact ⟨O ∩ Ω, hO.inter hΩ, ⟨hyO, ⟨y, hy, rfl⟩⟩, inter_subset_right,
      hsm.mono fun _ hk ↦ ⟨fun z hz ↦ hk.1 z hz.1, hk.2.mono inter_subset_left⟩,
      hv.mono inter_subset_left, hd.mono inter_subset_left⟩
  -- Name the actual readout and chart domain so both local limits use the same neighborhoods.
  change TendstoLocallyUniformlyOn r id atTop Ω ∧ _
  refine ⟨tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_,
    tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_, ?_⟩
  · intro x hx
    obtain ⟨O, hO, hxO, _, _, hv, _⟩ := hloc x hx
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hv⟩
  · intro x hx
    obtain ⟨O, hO, hxO, _, _, _, hd⟩ := hloc x hx
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hd⟩
  · intro K hK hKΩ
    obtain ⟨O, hO, hKO, hsm⟩ := hK.exists_isOpen_eventually_forall (l := atTop)
      (P := fun k x ↦ (∀ y : U i, (y : E) = x → F k (c i y) ∈ range (e k i)) ∧
        ContDiffAt ℝ ∞ (r k) x) fun x hx ↦ by
          obtain ⟨A, hA, hxA, _, hs, _, _⟩ := hloc x (hKΩ hx)
          exact ⟨A, hA.mem_nhds hxA, hs.mono fun _ hk z hz ↦
            ⟨fun y hy ↦ hk.1 y (hy.symm ▸ hz), hk.2.contDiffAt (hA.mem_nhds hz)⟩⟩
    refine ⟨O ∩ Ω, hO.inter hΩ, subset_inter hKO hKΩ, inter_subset_right, ?_⟩
    exact hsm.mono fun _ hk ↦ ⟨fun y hy ↦ (hk y hy.1).1 y rfl,
      fun x hx ↦ (hk x hx.1).2.contDiffWithinAt⟩

end TauCeti.SourceEmbedding
