/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.SuccessorReadout
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Local source readouts in a realized chart atlas

The matching equation is only required on the transition target, where the inverse
coordinates of the corrected comparison are eventually defined.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace TauCeti.SourceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem realizedChartTransition
    {ι Z : Type*} [TopologicalSpace Z] {U : ι → Opens E}
    {c : ∀ i, U i → Z} (hc : ∀ i, IsOpenEmbedding (c i))
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    {j i : ι} (u : U j) (x : U i) (hux : c j u = c i x) :
    ∃ T : OpenPartialHomeomorph E E, ContDiffOn ℝ ∞ T T.source ∧
      ContDiffOn ℝ ∞ T.symm T.target ∧
      (∀ z : E, z ∈ T.source ↔ ∃ y : U j, (y : E) = z ∧ c j y ∈ range (c i)) ∧
      (∀ z ∈ T.source, ∃ y : U j, ∃ w : U i, (y : E) = z ∧ (w : E) = T z ∧ c j y = c i w) ∧
      (x : E) ∈ T.target ∧ T.symm x = (u : E) := by
  let : Nonempty (U j) := ⟨u⟩
  let : Nonempty (U i) := ⟨x⟩
  -- The chart embeddings need only meet at this point; no atlas on all of `Z` is needed.
  let P (k : ι) [Nonempty (U k)] :=
    ((U k).openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
      ((hc k).toOpenPartialHomeomorph (c k))
  have hPs (k : ι) [Nonempty (U k)] : (P k).source = U k := by
    simp only [P, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Opens.openPartialHomeomorphSubtypeCoe_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have hP (k : ι) [Nonempty (U k)] (y : U k) : P k y = c k y := by
    let I := (U k).openPartialHomeomorphSubtypeCoe inferInstance
    change c k (I.symm (I y)) = c k y
    rw [I.left_inv (mem_univ y)]
  have hPt (k : ι) [Nonempty (U k)] : (P k).target = range (c k) := by
    simp only [P, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Opens.openPartialHomeomorphSubtypeCoe_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ]
  -- On the overlap, the inverse chart agrees locally with the smooth change in `hdeck`.
  have hsmooth (r s : ι) [Nonempty (U r)] [Nonempty (U s)] :
      ContDiffOn ℝ ∞ ((P r).trans (P s).symm) ((P r).trans (P s).symm).source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hPs, hPt,
      mem_inter_iff, mem_preimage] at hz
    let y : U r := ⟨z, hz.1⟩
    have hy : c r y ∈ range (c s) := by rw [← hP r y]; exact hz.2
    obtain ⟨w, hw⟩ := hy
    obtain ⟨D, hD, hcomp⟩ := hdeck r s y w hw.symm
    apply ContDiffAt.contDiffWithinAt
    apply contMDiffAt_iff_contDiffAt.mp
    apply (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := y)
      (f := (P r).trans (P s).symm)).mp
    have hv := (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (n := ∞) (U := U s) (D y)).comp y hD
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [hcomp] with a ha
    change (P s).symm (P r a) = (D a : E)
    rw [hP r a, ← show c s (D a) = c r a from ha, ← hP s (D a)]
    exact (P s).left_inv (by rw [hPs]; exact (D a).property)
  let T := (P j).trans (P i).symm
  have hT : ContDiffOn ℝ ∞ T T.source := hsmooth j i
  have hI : ContDiffOn ℝ ∞ T.symm T.target := by
    rw [← OpenPartialHomeomorph.symm_source]
    simp only [T, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact hsmooth i j
  have hsrc (z : E) : z ∈ T.source ↔ ∃ y : U j, (y : E) = z ∧ c j y ∈ range (c i) := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hPs, hPt]
    refine ⟨fun ⟨hz, hzr⟩ ↦ ⟨⟨z, hz⟩, rfl, hP j ⟨z, hz⟩ ▸ hzr⟩, ?_⟩
    rintro ⟨y, rfl, hyr⟩
    refine ⟨y.property, ?_⟩
    exact (mem_preimage.mpr ((hP j y).symm ▸ hyr : P j y ∈ range (c i)))
  have hmatch' (z : E) (hz : z ∈ T.source) :
      ∃ y : U j, ∃ w : U i, (y : E) = z ∧ (w : E) = T z ∧ c j y = c i w := by
    obtain ⟨y, rfl, w, hw⟩ := (hsrc z).mp hz
    have hwP : (w : E) ∈ (P i).source := (hPs i).symm ▸ w.property
    have hTw : T y = (w : E) := by
      have hcoe : ⇑T = (P i).symm ∘ P j := OpenPartialHomeomorph.coe_trans _ _
      rw [hcoe, Function.comp_apply, hP j y, ← hw, ← hP i w]
      exact (P i).left_inv hwP
    exact ⟨y, w, rfl, hTw.symm, hw.symm⟩
  have ht : (u : E) ∈ T.source := (hsrc u).mpr ⟨u, rfl, x, hux.symm⟩
  obtain ⟨u', x', huu, hxT, hu'x'⟩ := hmatch' u ht
  have hx'x : x' = x := (hc i).injective (hu'x'.symm.trans ((Subtype.ext huu : u' = u) ▸ hux))
  have hTu : T u = (x : E) := hxT.symm.trans (congrArg Subtype.val hx'x)
  have hxt : (x : E) ∈ T.target := hTu ▸ T.map_source ht
  have hxtu : T.symm x = (u : E) := by rw [← hTu, T.left_inv ht]
  exact ⟨T, hT, hI, hsrc, hmatch', hxt, hxtu⟩

variable [FiniteDimensional ℝ E]

/-- If one retained chart models the old comparison at an overlap point, the actual inverse
readout of the new source chart is locally eventually smooth and converges in `C^1`. -/
public theorem exists_readout_near_realizedRetainedChart
    {ι Z : Type*} [MetricSpace Z] {U : ι → Opens E}
    {c : ∀ i, U i → Z} (hc : ∀ i, IsOpenEmbedding (c i))
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)] {e : ∀ n i, U i → Y n} {j i : ι}
    {b : ℝ} (hb : 0 < b) (he : ∀ᶠ n in atTop, IsOpenEmbedding (e n i) ∧
      ∀ u v, b * dist u v ≤ dist (e n i u) (e n i v))
    (hconn : ∀ y : U i, ∀ r, ∀ᶠ n in atTop, IsPreconnected (Metric.ball (e n i y) r))
    (hdist : TendstoLocallyUniformly
      (fun n (p : U j × U i) ↦ dist (e n j p.1) (e n i p.2))
      (fun p ↦ dist (c j p.1) (c i p.2)) atTop)
    (f : ℕ → E → E)
    (hrep : ∀ᶠ n in atTop, ∀ (x : U j) (y : U i), e n j x = e n i y → f n x = (y : E))
    (hsmooth : ∀ (x : U j), c j x ∈ range (c i) → ∃ O : Set E, IsOpen O ∧ (x : E) ∈ O ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O)
    (hbound : ∀ K : Set E, IsCompact K →
      K ⊆ Subtype.val '' (c j ⁻¹' range (c i)) → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (f n) z‖ ≤ B)
    {B : Set (U j)} (hB : IsOpen B) (F : ∀ n, Z → Y n) (a : ℕ → E → E)
    (ha : ∀ᶠ n in atTop, ContDiff ℝ ∞ (a n)) (hav : TendstoUniformlyOn a id atTop univ)
    (had : TendstoUniformlyOn (fun n ↦ fderiv ℝ (a n))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ)
    (hF : ∀ᶠ n in atTop, ∀ (u : B) (v : U j), (v : E) = a n (u : U j) →
      F n (c j u) = e n j v)
    {u : U j} {x : U i} (hu : u ∈ B) (hux : c j u = c i x) :
    ∃ O, IsOpen O ∧ (x : E) ∈ O ∧
      (∀ᶠ n in atTop, (∀ y : U i, (y : E) ∈ O → F n (c i y) ∈ range (e n i)) ∧
        ContDiffOn ℝ ∞ (inverseChartReadout (fun y : (univ : Set (U i)) ↦ c i y)
          (e n i) (F n)) O) ∧
      TendstoUniformlyOn (fun n ↦ inverseChartReadout
        (fun y : (univ : Set (U i)) ↦ c i y) (e n i) (F n)) id atTop O ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (inverseChartReadout
        (fun y : (univ : Set (U i)) ↦ c i y) (e n i) (F n)))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop O := by
  let : Nonempty (U i) := ⟨x⟩
  -- Transfer the limiting transition to the actual source coordinates.
  obtain ⟨T, hT, hI, hsrc, hmatch', hxt, hxtu⟩ :=
    realizedChartTransition hc hdeck u x hux
  have hsd : ∀ z ∈ T.source, ∃ O ⊆ T.source, IsOpen O ∧ z ∈ O ∧
      ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O := by
    intro z hz
    obtain ⟨y, rfl, hyr⟩ := (hsrc z).mp hz
    obtain ⟨O, hO, hy, hs⟩ := hsmooth y hyr
    exact ⟨O ∩ T.source, inter_subset_right, hO.inter T.open_source, ⟨hy, hz⟩,
      hs.mono fun _ hk ↦ hk.mono inter_subset_left⟩
  have hbd : T.source ⊆ Subtype.val '' (c j ⁻¹' range (c i)) := fun z hz ↦ by
    obtain ⟨y, hzy, hyr⟩ := (hsrc z).mp hz
    exact ⟨y, hyr, hzy⟩
  obtain ⟨hs, hv, hd, hr⟩ := tendstoLocallyUniformlyOn_transition_comp_symm (hc j).continuous
    (hc i) hb he hconn hdist T hT hI hmatch' f hrep hsd
      (fun K hK hKT ↦ hbound K hK (hKT.trans hbd))
  -- Restrict to the overlap before choosing a compact neighborhood of `x`.
  let W := (Subtype.val : U i → E) ⁻¹' T.target
  have hW : IsOpen W := T.open_target.preimage continuous_subtypeVal
  let inc (y : W) := c i y
  let inc' (y : (univ : Set (U i))) := c i y
  have hm (y : W) (v : U j) (hyv : (v : E) = T.symm y) (hvB : v ∈ B) :
      inc y = (fun w : B ↦ c j w) ⟨v, hvB⟩ := by
    obtain ⟨v', y', hv', hy', hh⟩ := hmatch' (T.symm y) (T.map_target y.property)
    have hvv : v' = v := Subtype.ext (hv'.trans hyv.symm)
    have hyy : y' = (y : U i) := Subtype.ext (hy'.trans (T.right_inv y.property))
    exact (hvv ▸ hyy ▸ hh).symm
  let S := (T.target ∩ T.symm ⁻¹' (Subtype.val '' B)) ∩ Subtype.val '' W
  have hS : IsOpen S :=
    (T.isOpen_inter_preimage_symm ((U j).isOpen.isOpenMap_subtypeVal _ hB)).inter
    ((U i).isOpen.isOpenMap_subtypeVal _ hW)
  have hxS : (x : E) ∈ S := ⟨⟨hxt, ⟨u, hu, hxtu.symm⟩⟩, ⟨x, hxt, rfl⟩⟩
  obtain ⟨K, hK, hxK, hKS⟩ := exists_compact_between isCompact_singleton hS
    (singleton_subset_iff.mpr hxS)
  have hinj := he.mono fun _ hn ↦ hn.1.injective
  obtain ⟨O, hO, hKO, hOS, hloc, hval, hder⟩ :=
    exists_isOpen_tendstoUniformlyOn_inverseChartReadout hB hW
      (fun w : B ↦ c j w) inc F (fun n ↦ e n j) (fun n ↦ e n i) hinj T hT hI hm f a ha hav had
      hF hs hv hd hr hK hKS
  -- Extend the restricted readout back to the whole chart on that neighborhood.
  have hEq : ∀ n,
      EqOn (inverseChartReadout inc' (e n i) (F n))
        (inverseChartReadout inc (e n i) (F n)) O := by
    intro n z hz
    obtain ⟨y, hy, rfl⟩ := (hOS hz).2
    exact inverseChartReadout_congr inc' inc (e n i) (F n)
      ⟨y, mem_univ _⟩ ⟨y, hy⟩ rfl rfl
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton _), ?_, ?_, ?_⟩
  · filter_upwards [hloc] with n hl
    refine ⟨fun y hy ↦ hl.2.1 ⟨y, (hOS (hKO (interior_subset hy))).1.1⟩
      (hKO (interior_subset hy)), (hl.2.2.2.congr (hEq n)).mono (interior_subset.trans hKO)⟩
  · exact (hval.mono interior_subset).congr
      (.of_forall fun n ↦ (hEq n).symm.mono (interior_subset.trans hKO))
  · exact (hder.mono interior_subset).congr (.of_forall fun n _ hz ↦
      (eventuallyEq_of_mem (hO.mem_nhds (hKO (interior_subset hz))) (hEq n).symm).fderiv_eq)

end TauCeti.SourceEmbedding
