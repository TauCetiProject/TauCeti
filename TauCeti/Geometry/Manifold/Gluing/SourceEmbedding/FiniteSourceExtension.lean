/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.FiniteReadoutCorrection
import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
import TauCeti.Topology.Maps.OpenEmbeddingUnion
import TauCeti.Topology.MetricSpace.ChartDistance.Separation

/-! # Extend a source embedding across one more chart

The extended map agrees with the old embedding on its retained open domain and
with the corrected chart on the new piece.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold NNReal

namespace TauCeti.SourceEmbedding

variable {E ι Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace Q] {U : Opens E} {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
  {q : U → Q} {e : ∀ k, U → M k} {F : ∀ k, Q → M k}

/-- Eventually the embedding extends across the new chart, with its old values unchanged on the
retained open core and the new values given by a smooth diffeomorphism of the chart domain. -/
public theorem exists_isOpenEmbedding_union_image_of_inverseChartReadout
    (hq : IsOpenEmbedding q)
    (he : ∀ᶠ k in atTop, IsOpenEmbedding (e k)) {L : ℝ≥0}
    (hL : ∀ᶠ k in atTop, LipschitzWith L (e k))
    {V A A' : Set Q} (hV : IsOpen V) (hA : IsCompact A) (hA' : IsCompact A')
    (hAA' : A ⊆ interior A') (hA'V : A' ⊆ V) {C : Set U} (hC : IsCompact C)
    (hF : ∀ᶠ k in atTop, IsOpenEmbedding (fun x : V ↦ F k x))
    {X : ι → Type*} {qOld : ∀ i, X i → Q} {eOld : ∀ k i, X i → M k}
    {s : Finset ι} {K : ∀ i, Set (X i)} (hcover : A ⊆ ⋃ i ∈ s, qOld i '' K i)
    (happrox : ∀ i ∈ s, TendstoUniformlyOn
      (fun k x ↦ dist (F k (qOld i x)) (eOld k i x)) (fun _ ↦ 0) atTop (K i))
    (hpair : ∀ i ∈ s, TendstoUniformlyOn
      (fun k (p : X i × U) ↦ dist (eOld k i p.1) (e k p.2))
      (fun p ↦ dist (qOld i p.1) (q p.2)) atTop (K i ×ˢ C))
    (hlocal : ∀ x ∈ Subtype.val '' (q ⁻¹' V), ∃ O, IsOpen O ∧ x ∈ O ∧
        (∀ᶠ k in atTop, (∀ y : U, (y : E) ∈ O → F k (q y) ∈ range (e k)) ∧
          ContDiffOn ℝ ∞ (inverseChartReadout (fun y : (univ : Set U) ↦ q y)
            (e k) (F k)) O) ∧
        TendstoUniformlyOn (fun k ↦ inverseChartReadout (fun y : (univ : Set U) ↦ q y)
          (e k) (F k)) id atTop O ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (inverseChartReadout
          (fun y : (univ : Set U) ↦ q y) (e k) (F k)))
          (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop O) :
    ∃ a : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∃ b : ℕ → U ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U,
      (∀ᶠ k in atTop, (∀ y, (b k y : E) = a k y) ∧ ∃ G : Q → M k,
        IsOpenEmbedding (fun z : (interior A ∪ q '' interior C : Set Q) ↦ G z) ∧
        EqOn G (F k) (interior A) ∧ ∀ y ∈ interior C, G (q y) = e k (b k y)) ∧
      TendstoUniformlyOn (fun k ↦ (a k : E → E)) id atTop univ ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (a k : E → E))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ := by
  classical
  let B : Set U := C ∩ q ⁻¹' A'
  let Ω := Subtype.val '' (q ⁻¹' V)
  have hΩ : IsOpen Ω := U.isOpen.isOpenMap_subtypeVal _ (hV.preimage hq.continuous)
  have hB : IsCompact B := hC.inter_right (hA'.isClosed.preimage hq.continuous)
  have hBΩ : Subtype.val '' B ⊆ Ω := image_mono fun _ hy ↦ hA'V hy.2
  obtain ⟨a, ha, hav, had⟩ :=
    exists_diffeomorph_tendstoUniformlyOn_id_of_inverseChartReadout
      (fun y : (univ : Set U) ↦ q y)
      F e (he.mono fun _ hk ↦ hk.injective) hΩ (fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property)
      (hB.image continuous_subtypeVal) hBΩ (fun x hx ↦ by
        obtain ⟨O, hO, hxO, hs, hv, hd⟩ := hlocal x hx
        exact ⟨O, hO, hxO, hs.mono fun _ hk ↦ ⟨fun y hy ↦ hk.1 y hy, hk.2⟩, hv, hd⟩)
  let b : ℕ → U ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U := fun k ↦
    if h : ∀ x : E, x ∈ U ↔ a k x ∈ U then
      (a k).subtype (U := U) (V := U) h else Diffeomorph.refl _ _ _
  have hb : ∀ᶠ k in atTop, ∀ y, (b k y : E) = a k y := by
    filter_upwards [ha] with k hk
    intro y
    simp only [b, dite_eq_left hk.1, Diffeomorph.subtype_apply_coe]
  have hbval : TendstoUniformlyOn (fun k ↦ (b k : U → U)) id atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hb, Metric.tendstoUniformlyOn_iff.mp hav ε hε] with k hk hv y _
    simpa only [id_eq, Subtype.dist_eq, hk] using hv (y : E) (mem_univ _)
  have hagree : ∀ᶠ k in atTop, ∀ y ∈ C, q y ∈ A' → e k (b k y) = F k (q y) := by
    filter_upwards [ha, hb] with k hk hbk y hy hy'
    obtain ⟨z, hz, hez⟩ := hk.2 ⟨y, mem_univ _⟩ (mem_image_of_mem Subtype.val ⟨hy, hy'⟩)
    exact (congrArg (e k) (Subtype.ext ((hbk y).trans hz.symm))).trans hez
  have hsep := eventually_eq_iff_of_tendstoUniformlyOn_dist hq.continuous hA hC hAA' hA'V
    (hF.mono fun _ h ↦ injOn_iff_injective.mpr h.injective) hcover happrox hpair hL hbval hagree
  refine ⟨a, b, ?_, hav, had⟩
  filter_upwards [hF, he, hb, hsep] with k hFk hek hbk hsep
  let i' : interior A → Q := Subtype.val
  let j' : interior C → Q := q ∘ Subtype.val
  have hiV : interior A ⊆ V := interior_subset.trans (hAA'.trans (interior_subset.trans hA'V))
  have hf : IsOpenEmbedding (fun x : interior A ↦ F k x) :=
    hFk.comp (.inclusion hiV (isOpen_interior.preimage continuous_subtypeVal))
  obtain ⟨G, hG, hGi, hGj⟩ := IsOpenEmbedding.exists_extension_on_union_ranges (i := i') (j := j')
    isOpen_interior.isOpenEmbedding_subtypeVal (hq.comp isOpen_interior.isOpenEmbedding_subtypeVal)
    hf ((hek.comp (b k).toHomeomorph.isOpenEmbedding).comp
      isOpen_interior.isOpenEmbedding_subtypeVal)
    (fun x y ↦ hsep x (interior_subset x.property) y (interior_subset y.property)) (F k)
  have hD : range i' ∪ range j' = interior A ∪ q '' interior C := by
    simp only [i', j', range_comp, Subtype.range_coe]
  exact ⟨hbk, G, hG.comp (Homeomorph.setCongr hD.symm).isOpenEmbedding,
    fun x hx ↦ congrFun hGi ⟨x, hx⟩, fun y hy ↦ congrFun hGj ⟨y, hy⟩⟩

end TauCeti.SourceEmbedding
