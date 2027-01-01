/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.RealizedSourceSuccessor
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Topology.Compactness.ChartCover

/-! # Pointed source comparisons over a compact set of the realized atlas

Finite induction over compact chart pieces constructs pointed open embeddings with local
smooth inverses and keeps the chart models needed for their coordinate limits.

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
  {M : ℕ → Type*} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
  {e : ∀ k i, U i → M k}

private theorem initialPointedModel (hc : ∀ i, IsOpenEmbedding (c i))
    (hcover : ∀ z, ∃ i x, c i x = z)
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    {i₀ : ι} (p : U i₀)
    (he : ∀ᶠ k in atTop, IsOpenEmbedding (e k i₀))
    (hsm : ∀ᶠ k in atTop, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e k i₀)) :
    letI := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
    ∃ V : Set Z, IsOpen V ∧ IsCompact (closure V) ∧ {c i₀ p} ⊆ V ∧
      ∃ F : ∀ k, Z → M k, HasLocalSourceModels c e F V ∧
        ∀ᶠ k in atTop, IsOpenEmbedding (V.domRestrict (F k)) ∧
          IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F k) V ∧ F k (c i₀ p) = e k i₀ p := by
  let := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
  let : ∀ i, LocallyCompactSpace (U i) := fun i ↦ (U i).isOpen.locallyCompactSpace
  obtain ⟨B, hB, hp⟩ := exists_compact_superset (isCompact_singleton (x := p))
  let V : Set Z := c i₀ '' interior B
  have hV : IsOpen V := (hc i₀).isOpenMap _ isOpen_interior
  have hB' := hB.image (hc i₀).continuous
  have hVc : IsCompact (closure V) := hB'.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono interior_subset) hB'.isClosed)
  let : Nonempty (U i₀) := ⟨p⟩
  let C := partialDiffeomorphOfIsOpenEmbedding hc hcover hdeck i₀
  have hCsource : C.source = univ :=
    partialDiffeomorphOfIsOpenEmbedding_source hc hcover hdeck i₀
  have hCcoe : ⇑C = c i₀ := coe_partialDiffeomorphOfIsOpenEmbedding hc hcover hdeck i₀
  have hCleft (y : U i₀) : C.toPartialEquiv.symm (c i₀ y) = y := by
    simpa only [hCcoe] using C.left_inv (show y ∈ C.source by rw [hCsource]; trivial)
  have hCtarget : C.symm.source = range (c i₀) := by
    rw [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source]
    exact partialDiffeomorphOfIsOpenEmbedding_target hc hcover hdeck i₀
  have hVC : V ⊆ C.symm.source := hCtarget.symm ▸ image_subset_range _ _
  let F (k : ℕ) : Z → M k := e k i₀ ∘ C.toPartialEquiv.symm
  have hF k y : F k (c i₀ y) = e k i₀ y := congrArg (e k i₀) (hCleft y)
  have hpV : c i₀ p ∈ V := mem_image_of_mem _ (hp (mem_singleton _))
  refine ⟨V, hV, hVc, ?_, F, hasLocalSourceModels_image isOpen_interior
    (.of_forall fun k y _ ↦ hF k y), ?_⟩
  · simpa using hpV
  filter_upwards [he, hsm] with k hek hsk
  refine ⟨?_, ?_, hF k p⟩
  · let g : V → U i₀ := fun z ↦ C.toPartialEquiv.symm z
    have hg : c i₀ ∘ g = Subtype.val := funext fun z ↦ by
      rw [Function.comp_apply, ← hCcoe]
      exact C.right_inv (hVC z.property)
    exact hek.comp ((hc i₀).of_comp g (hg.symm ▸ hV.isOpenEmbedding_subtypeVal))
  · intro z
    have hl := (C.symm.isLocalDiffeomorphAt _ _ _ (hVC z.property)).comp (hg := hsk _)
    simpa only [F, PartialDiffeomorph.coe_toPartialEquiv_symm] using hl

/-- On one fixed open neighborhood `V` of the compact set and marked point, with compact closure,
there are local corrected-chart models. For all sufficiently large `k`, the maps are open
embeddings, smooth local diffeomorphisms on `V` and send the marked point to `e k i₀ p`. -/
public theorem exists_pointedSourceModels_near_compact (hc : ∀ i, IsOpenEmbedding (c i))
    (hcover : ∀ z, ∃ i x, c i x = z)
    (hdeck : ∀ i j (x : U i) (y : U j), c i x = c j y →
      ∃ T : U i → U j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧ c j ∘ T =ᶠ[𝓝 x] c i)
    (hsm : ∀ i, ∀ᶠ k in atTop, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e k i))
    (L : ι → ℝ≥0) (hL : ∀ i, ∀ᶠ k in atTop, LipschitzWith (L i) (e k i))
    (b : ι → ℝ) (hb : ∀ i, 0 < b i)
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
    {i₀ : ι} (p : U i₀) {K : Set Z} (hK : IsCompact K) :
    letI := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
    ∃ V : Set Z, IsOpen V ∧ IsCompact (closure V) ∧ K ∪ {c i₀ p} ⊆ V ∧
      ∃ F : ∀ k, Z → M k, HasLocalSourceModels c e F V ∧
        ∀ᶠ k in atTop, IsOpenEmbedding (V.domRestrict (F k)) ∧
          IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F k) V ∧ F k (c i₀ p) = e k i₀ p := by
  classical
  let := chartedSpaceOfIsOpenEmbedding (H := E) hc hcover
  let : ∀ i, LocallyCompactSpace (U i) := fun i ↦ (U i).isOpen.locallyCompactSpace
  let : LocallyCompactSpace Z := ChartedSpace.locallyCompactSpace E Z
  have he (i) : ∀ᶠ k in atTop, IsOpenEmbedding (e k i) := by
    filter_upwards [hlower i, hsm i] with k hk hsk
    have hanti : AntilipschitzWith (Real.toNNReal (b i)⁻¹) (e k i) := .of_le_mul_dist fun x y ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.2 (hb i).le), le_inv_mul_iff₀ (hb i)]
      exact hk x y
    exact hsk.isLocalHomeomorph.isOpenEmbedding_of_injective hanti.injective
  obtain ⟨i, D, s, hD, hcov⟩ :=
    exists_finiteCompactChartCover hc (fun z _ ↦ hcover z) hK isOpen_univ (subset_univ _)
  -- Keep the marked point and all previously covered compact pieces inside the open domain.
  let R (t : Finset K) : Set Z := ({c i₀ p} : Set Z) ∪ ⋃ x ∈ t, c (i x) '' D x
  have hfinite : ∀ t : Finset K, (∀ x ∈ t, IsCompact (D x)) →
      ∃ V : Set Z, IsOpen V ∧ IsCompact (closure V) ∧ R t ⊆ V ∧
        ∃ F : ∀ k, Z → M k, HasLocalSourceModels c e F V ∧
          ∀ᶠ k in atTop, IsOpenEmbedding (V.domRestrict (F k)) ∧
            IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F k) V ∧ F k (c i₀ p) = e k i₀ p := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa [R] using initialPointedModel hc hcover hdeck p (he i₀) (hsm i₀)
    | @insert x t _ ih =>
      intro hcomp
      obtain ⟨V, hV, _, hRV, F, hmodel, hF⟩ :=
        ih fun y hy ↦ hcomp y (Finset.mem_insert_of_mem hy)
      have hR : IsCompact (R t) := isCompact_singleton.union <|
        t.isCompact_biUnion fun y hy ↦
          (hcomp y (Finset.mem_insert_of_mem hy)).image (hc (i y)).continuous
      -- Keep the old models inside `A` and reserve `A'` for the overlap correction.
      obtain ⟨A, hA, hRA, hAV⟩ := exists_compact_between hR hV hRV
      obtain ⟨A', hA', hAA', hA'V⟩ := exists_compact_between hA hV hAV
      obtain ⟨C, hC, hDC⟩ := exists_compact_superset (hcomp x (Finset.mem_insert_self x t))
      obtain ⟨G, hmodelG, hG⟩ :=
        exists_hasLocalSourceModels_union_image hc hcover hdeck he L hL b hb
          hlower hconn hpair f hrep hs hbound (i x) (hsm (i x)) hA hA'
          hAA' hA'V hC hmodel (hF.mono fun _ hk ↦ ⟨hk.1, hk.2.1⟩)
      -- The two interiors cover the retained core and the new compact piece, respectively.
      let W : Set Z := interior A ∪ c (i x) '' interior C
      have hW : IsOpen W := isOpen_interior.union ((hc (i x)).isOpenMap _ isOpen_interior)
      have hIC := hC.image (hc (i x)).continuous
      have hWc : IsCompact (closure W) := (hA.union hIC).of_isClosed_subset isClosed_closure
        (closure_minimal (union_subset_union interior_subset (image_mono interior_subset))
          (hA.isClosed.union hIC.isClosed))
      refine ⟨W, hW, hWc, ?_, G, hmodelG, ?_⟩
      · have hadd : c (i x) '' D x ⊆ W := (image_mono hDC).trans subset_union_right
        have hold : R t ⊆ W := hRA.trans subset_union_left
        intro z hz
        rcases hz with hz | hz
        · exact hold (Or.inl hz)
        · simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hz
          exact hz.elim (fun hnew ↦ hadd hnew) (fun hrest ↦ hold (Or.inr hrest))
      · filter_upwards [hG, hF] with k hk hFk
        exact ⟨hk.1, hk.2.1, (hk.2.2 (hRA (Or.inl (mem_singleton _)))).trans hFk.2.2⟩
  obtain ⟨V, hV, hVc, hRV, F, hmodel, hF⟩ := hfinite s fun x hx ↦ (hD x hx).1
  have hcov' : K ⊆ ⋃ x ∈ s, c (i x) '' D x := hcov.trans <|
    iUnion_mono fun _ ↦ iUnion_mono fun _ ↦ image_mono interior_subset
  exact ⟨V, hV, hVc, (union_subset (hcov'.trans subset_union_right) subset_union_left).trans hRV,
    F, hmodel, hF⟩

end TauCeti.SourceEmbedding
