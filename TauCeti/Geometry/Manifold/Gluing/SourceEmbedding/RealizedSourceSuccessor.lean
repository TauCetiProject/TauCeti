/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteModelApproximation
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.RealizedRetainedReadout
import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteSourceExtension
import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteSourceSmooth
import TauCeti.Topology.Compactness.ChartCover

/-! # Successor step for the finite realized atlas

A finite compact cover records the part of the old embedding to keep while adding
one new chart. The successor preserves the point and the local source models.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold NNReal

namespace TauCeti.SourceEmbedding

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace Z] {U : ι → Opens E} {c : ∀ i, U i → Z}

variable {M : ℕ → Type*} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
  {e : ∀ k i, U i → M k}

/-- Extend the smooth source comparisons across one actual chart of the realized atlas. The
extended maps retain their corrected-chart models and eventually agree on the old core. -/
public theorem exists_hasLocalSourceModels_union_image (hc : ∀ i, IsOpenEmbedding (c i))
    (hcover : ∀ z, ∃ i x, c i x = z)
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    (he : ∀ i, ∀ᶠ k in atTop, IsOpenEmbedding (e k i)) (L : ι → ℝ≥0)
    (hL : ∀ i, ∀ᶠ k in atTop, LipschitzWith (L i) (e k i)) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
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
    (hbound : ∀ i j (K : Set E), IsCompact K →
      K ⊆ Subtype.val '' (c i ⁻¹' range (c j)) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (f i j k) z‖ ≤ B)
    (j : ι) (hj : ∀ᶠ k in atTop, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e k j))
    {V A A' : Set Z} (hA : IsCompact A) (hA' : IsCompact A')
    (hAA' : A ⊆ interior A') (hA'V : A' ⊆ V) {C : Set (U j)} (hC : IsCompact C)
    {F : ∀ k, Z → M k} (hmodels : HasLocalSourceModels c e F V) :
    letI := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
    (∀ᶠ k in atTop, IsOpenEmbedding (V.domRestrict (F k)) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F k) V) →
    ∃ G : ∀ k, Z → M k, HasLocalSourceModels c e G (interior A ∪ c j '' interior C) ∧
      ∀ᶠ k in atTop, IsOpenEmbedding ((interior A ∪ c j '' interior C).domRestrict (G k)) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (G k) (interior A ∪ c j '' interior C) ∧
        EqOn (G k) (F k) (interior A) := by
  let := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
  intro hF
  have hAV := hAA'.trans (interior_subset.trans hA'V)
  have hV := hmodels.isOpen hc
  let : ∀ i, LocallyCompactSpace (U i) := fun i ↦ (U i).isOpen.locallyCompactSpace
  obtain ⟨i, K, s, hK, hAK⟩ := exists_finiteCompactChartCover hc (fun z _ ↦ hcover z) hA hV hAV
  have hAK' : A ⊆ ⋃ x ∈ s, c (i x) '' K x := hAK.trans <|
    iUnion_mono fun _ ↦ iUnion_mono fun _ ↦ image_mono interior_subset
  obtain ⟨a, d, hg, hav, had⟩ :=
    exists_isOpenEmbedding_union_image_of_inverseChartReadout
      (U := U j) (q := c j) (F := F) (hc j)
    (he j) (hL j)
    hV hA hA' hAA' hA'V hC (hF.mono fun _ ↦ And.left) hAK'
    (fun x hx ↦ hmodels.tendstoUniformlyOn_dist_chart hc L hL hpair (i x) (hK x hx).1 (hK x hx).2)
    (fun x hx ↦ (hpair (i x) j).tendstoLocallyUniformlyOn.tendstoUniformlyOn
      ((hK x hx).1.prod hC)) (fun z hz ↦ by
        obtain ⟨x, hx, hzx⟩ := hz
        subst z
        obtain ⟨i, B, hB, ⟨u, hu, hux⟩, _, p, hp, hpv, hpd, hfp⟩ := hmodels.local_model (c j x) hx
        exact exists_readout_near_realizedRetainedChart hc hdeck (hb j)
          ((he j).and (hlower j)) (hconn j)
          (hpair i j) (f i j) (hrep i j) (hs i j) (hbound i j) hB F p hp hpv hpd
          (eventually_eq_of_model hfp) hu hux)
  let (k : ℕ) : Nonempty (Z → M k) := ⟨F k⟩
  obtain ⟨G, hG⟩ := Filter.skolem.mp (hg.mono fun _ ↦ And.right)
  refine ⟨G, hmodels.extend (fun i ↦ (hc i).continuous) isOpen_interior
    (interior_subset.trans hAV) isOpen_interior (.of_forall fun k ↦ (a k).contMDiff.contDiff)
    hav had (hG.mono fun _ hk ↦ hk.2.1) ?_, ?_⟩
  · filter_upwards [hg, hG] with k hk hGk y hy
    exact ⟨d k y, hk.1 y, hGk.2.2 y hy⟩
  · filter_upwards [hG, hF, hj] with k hGk hFk hjk
    exact ⟨hGk.1, isLocalDiffeomorphOn_union_image
      (isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hc hcover hdeck j) hjk
      isOpen_interior isOpen_interior (interior_subset.trans hAV) hFk.2 (d k)
      hGk.2.1 hGk.2.2, hGk.2.1⟩

end TauCeti.SourceEmbedding
