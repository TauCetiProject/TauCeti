/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.SpectralSequence.Basic

/-!
# Coherence of the spectral sequence comparison for regular cuts

Moving the cuts of a sublevel filtration inside compact bands without critical points gives an
isomorphism of spectral sequences. The comparison through the pointwise maximum of two cuts
commutes with inclusions into any common upper cut, so it composes for three choices of regular
cuts. For a Morse–Bott function, the first page is built from the negative disc bundle
attachments across the critical levels. The comparison on `E¹` is characterized by the maps on
relative homology into the bands of the pointwise maximum cut. Moving a level across a regular
band also preserves the image of its sublevel homology in the homology of the ambient manifold.

## References

* R. Bott, *Nondegenerate critical manifolds*, Ann. of Math. 60 (1954), 248–261.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {M : Type u} [TopologicalSpace M]

/-- The identity on the ambient space induces the inclusion of sublevel pairs as the step map
between two ordered sublevel filtrations. -/
theorem filteredSpaceStepMap_sublevel_id_eq_sublevelPairInclusion
    {β : Type*} [Preorder β] (g : M → β) {s t : ℤ → β} (hs : Monotone s) (ht : Monotone t)
    (hst : s ≤ t) {i j : ℤ} (hij : i ≤ j) :
    filteredSpaceStepMap (Y := TopCat.of M) (Y' := TopCat.of M)
        ((sublevel_mono g).comp hs) ((sublevel_mono g).comp ht) (𝟙 _)
        (fun k _ hx ↦ (hx : g _ ≤ s k).trans (hst k)) hij =
      sublevelPairInclusion g (hs hij) (ht hij) (hst i) (hst j) := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [sublevelPairInclusion_fst]
  exact TopCat.hom_ext (ContinuousMap.ext fun x ↦
    Subtype.ext (filteredSpaceStepMap_fst_apply ..))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b c d : ℤ → ℝ}
  {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A)

/-- Moving an increasing sequence of levels upward across compact bands without critical points
induces an isomorphism of the homological spectral sequences of the sublevel filtrations. -/
theorem isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : Monotone a) (hb : Monotone b) (hab : a ≤ b)
    (hcompact : ∀ p, IsCompact (f ⁻¹' Icc (a p) (b p)))
    (hcrit : ∀ p, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a p) (b p)) :
    IsIso (filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M)
      (Y' := TopCat.of M) R ((sublevel_mono f).comp ha) ((sublevel_mono f).comp hb) (𝟙 _)
      fun p _ hx ↦ (hx : f _ ≤ a p).trans (hab p)) := by
  -- The same map of sublevel pairs appears on the first page in either indexing.
  have := isIso_filteredSpaceSpectralSequenceMap_sublevel R hf ha hb hab hcompact hcrit
  refine isIso_filteredSpaceHomologicalSpectralSequenceMap R _ _ _ _ fun p n ↦ ?_
  let pq : ℤ × ℤ := (1 - p - n, p - 1)
  have h := filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality R
    ((sublevel_mono f).comp ha) ((sublevel_mono f).comp hb) (𝟙 (TopCat.of M))
    (fun q _ hx ↦ (hx : f _ ≤ a q).trans (hab q)) pq (p - 1) p rfl (by simp [pq])
    _ rfl n (by dsimp [pq]; omega)
  exact IsIso.of_isIso_fac_left h.symm

/-- Raising a cut from `a` to `d` crosses only subbands of the bands between `a` and `b`
when `d` lies pointwise between `a` and `a ⊔ b`. -/
private theorem isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel_of_le_sup
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : Monotone a) (hd : Monotone d) (had : a ≤ d)
    (hdu : d ≤ a ⊔ b)
    (hcompact : ∀ p, IsCompact (f ⁻¹' Icc (a p ⊓ b p) (a p ⊔ b p)))
    (hcrit : ∀ p, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a p ⊓ b p) (a p ⊔ b p)) :
    IsIso (filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M)
      (Y' := TopCat.of M) R ((sublevel_mono f).comp ha) ((sublevel_mono f).comp hd) (𝟙 _)
      fun p _ hx ↦ (hx : f _ ≤ a p).trans (had p)) :=
  isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel R hf ha hd had
    (fun p ↦ isCompact_preimage_Icc_of_subset hf.continuous (hcompact p) inf_le_left (hdu p))
    (fun p x hx hfx ↦ hcrit p x hx ⟨inf_le_left.trans hfx.1, hfx.2.trans (hdu p)⟩)

/-- The canonical comparison of homological spectral sequences for two regular cuts. When each
level of one cut is separated from the corresponding level of the other by a compact band without
critical points, the inclusions into the pointwise maximum cut induce this isomorphism. -/
def filteredSpaceHomologicalSpectralSequenceSublevelIso (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (ha : Monotone a) (hb : Monotone b)
    (hcompact : ∀ p, IsCompact (f ⁻¹' Icc (a p ⊓ b p) (a p ⊔ b p)))
    (hcrit : ∀ p, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a p ⊓ b p) (a p ⊔ b p)) :
    filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R ((sublevel_mono f).comp ha) ≅
      filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R ((sublevel_mono f).comp hb) :=
  have := isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel_of_le_sup R hf ha (ha.sup hb)
    le_sup_left le_rfl hcompact hcrit
  have := isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel_of_le_sup R hf hb (ha.sup hb)
    le_sup_right (sup_comm ..).le
    (fun p ↦ by simpa only [inf_comm (b p), sup_comm (b p)] using hcompact p)
    (fun p ↦ by simpa only [inf_comm (b p), sup_comm (b p)] using hcrit p)
  asIso (filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
      ((sublevel_mono f).comp ha) ((sublevel_mono f).comp (ha.sup hb)) (𝟙 _)
      fun p _ hx ↦ (hx : f _ ≤ a p).trans (le_sup_left : a p ≤ (a ⊔ b) p)) ≪≫
    (asIso (filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
      ((sublevel_mono f).comp hb) ((sublevel_mono f).comp (ha.sup hb)) (𝟙 _)
      fun p _ hx ↦ (hx : f _ ≤ b p).trans (le_sup_right : b p ≤ (a ⊔ b) p))).symm

/-- The comparison between two cuts commutes with the maps into any common upper cut. -/
@[reassoc]
theorem filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : Monotone a) (hb : Monotone b) (hd : Monotone d)
    (had : a ≤ d) (hbd : b ≤ d)
    (hcompact : ∀ q, IsCompact (f ⁻¹' Icc (a q ⊓ b q) (a q ⊔ b q)))
    (hcrit : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a q ⊓ b q) (a q ⊔ b q)) :
    (filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha hb hcompact hcrit).hom ≫
      filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
        ((sublevel_mono f).comp hb) ((sublevel_mono f).comp hd) (𝟙 _)
        (fun q _ hx ↦ (hx : f _ ≤ b q).trans (hbd q)) =
      filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
        ((sublevel_mono f).comp ha) ((sublevel_mono f).comp hd) (𝟙 _)
        (fun q _ hx ↦ (hx : f _ ≤ a q).trans (had q)) := by
  let hu : ∀ q, MapsTo (𝟙 (TopCat.of M) : TopCat.of M ⟶ TopCat.of M)
      {x | f x ≤ (a ⊔ b) q} {x | f x ≤ d q} :=
    fun q _ hx ↦ (hx : f _ ≤ (a ⊔ b) q).trans (sup_le (had q) (hbd q))
  have hcomp (e : ℤ → ℝ) (he : Monotone e) (heu : e ≤ a ⊔ b) (hed : e ≤ d) :
      filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
        ((sublevel_mono f).comp he) ((sublevel_mono f).comp (ha.sup hb)) (𝟙 _)
        (fun q _ hx ↦ (hx : f _ ≤ e q).trans (heu q)) ≫
      filteredSpaceHomologicalSpectralSequenceMap R ((sublevel_mono f).comp (ha.sup hb))
        ((sublevel_mono f).comp hd) (𝟙 (TopCat.of M)) hu =
      filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
        ((sublevel_mono f).comp he) ((sublevel_mono f).comp hd) (𝟙 _)
        (fun q _ hx ↦ (hx : f _ ≤ e q).trans (hed q)) := by
    simpa only [Category.id_comp] using
      (filteredSpaceHomologicalSpectralSequenceMap_comp R ((sublevel_mono f).comp he)
        ((sublevel_mono f).comp (ha.sup hb)) ((sublevel_mono f).comp hd) (𝟙 (TopCat.of M))
        (fun q _ hx ↦ (hx : f _ ≤ e q).trans (heu q)) (𝟙 _) hu
        (fun q _ hx ↦ (hx : f _ ≤ e q).trans (hed q))).symm
  rw [← hcomp b hb le_sup_right hbd, ← hcomp a ha le_sup_left had]
  simp [filteredSpaceHomologicalSpectralSequenceSublevelIso]

/-- Comparisons of the spectral sequences compose for three cuts whose corresponding levels
are separated pairwise by compact bands without critical points. -/
theorem filteredSpaceHomologicalSpectralSequenceSublevelIso_trans (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (ha : Monotone a) (hb : Monotone b) (hc : Monotone c)
    (hcompactAB : ∀ q, IsCompact (f ⁻¹' Icc (a q ⊓ b q) (a q ⊔ b q)))
    (hcritAB : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a q ⊓ b q) (a q ⊔ b q))
    (hcompactBC : ∀ q, IsCompact (f ⁻¹' Icc (b q ⊓ c q) (b q ⊔ c q)))
    (hcritBC : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (b q ⊓ c q) (b q ⊔ c q))
    (hcompactAC : ∀ q, IsCompact (f ⁻¹' Icc (a q ⊓ c q) (a q ⊔ c q)))
    (hcritAC : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a q ⊓ c q) (a q ⊔ c q)) :
    filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha hb hcompactAB hcritAB ≪≫
      filteredSpaceHomologicalSpectralSequenceSublevelIso R hf hb hc hcompactBC hcritBC =
    filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha hc hcompactAC hcritAC := by
  let d := (a ⊔ b) ⊔ c
  have hd := (ha.sup hb).sup hc
  have had : a ≤ d := le_sup_left.trans le_sup_left
  have hbd : b ≤ d := le_sup_right.trans le_sup_left
  have hcd : c ≤ d := le_sup_right
  have hband (q : ℤ) : ∃ s t, Icc (c q) (d q) ⊆ Icc s t ∧
      IsCompact (f ⁻¹' Icc s t) ∧ ∀ x ∈ criticalPoints I f, f x ∉ Icc s t := by
    rcases le_total (a q) (b q) with hab | hba
    · refine ⟨_, _, Icc_subset_Icc inf_le_right ?_, hcompactBC q, hcritBC q⟩
      exact sup_le (sup_le (hab.trans le_sup_left) le_sup_left) le_sup_right
    · refine ⟨_, _, Icc_subset_Icc inf_le_right ?_, hcompactAC q, hcritAC q⟩
      exact sup_le (sup_le le_sup_left (hba.trans le_sup_left)) le_sup_right
  have hcompact (q : ℤ) : IsCompact (f ⁻¹' Icc (c q) (d q)) := by
    obtain ⟨s, t, hsub, hcomp, -⟩ := hband q
    exact hcomp.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono hsub)
  have hcrit (q : ℤ) (x : M) (hx : x ∈ criticalPoints I f) : f x ∉ Icc (c q) (d q) := by
    obtain ⟨s, t, hsub, -, hreg⟩ := hband q
    exact fun hfx ↦ hreg x hx (hsub hfx)
  have := isIso_filteredSpaceHomologicalSpectralSequenceMap_sublevel R hf hc hd hcd hcompact hcrit
  apply Iso.ext
  apply (cancel_mono (filteredSpaceHomologicalSpectralSequenceMap
    (Y := TopCat.of M) (Y' := TopCat.of M) R ((sublevel_mono f).comp hc)
      ((sublevel_mono f).comp hd) (𝟙 _) (fun q _ hx ↦ (hx : f _ ≤ c q).trans (hcd q)))).1
  rw [Iso.trans_hom, Category.assoc,
    filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf hb hc hd hbd hcd
      hcompactBC hcritBC,
    filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf ha hb hd had hbd
      hcompactAB hcritAB,
    filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf ha hc hd had hcd
      hcompactAC hcritAC]

/-- The comparison of a cut with itself is the identity. -/
@[simp]
theorem filteredSpaceHomologicalSpectralSequenceSublevelIso_refl (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (ha : Monotone a) (hcompact : ∀ q, IsCompact (f ⁻¹' Icc (a q ⊓ a q) (a q ⊔ a q)))
    (hcrit : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a q ⊓ a q) (a q ⊔ a q)) :
    filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha ha hcompact hcrit = Iso.refl _ := by
  apply Iso.ext
  have h := filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf ha ha ha
    le_rfl le_rfl hcompact hcrit
  have hid := filteredSpaceHomologicalSpectralSequenceMap_id (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) (fun _ _ hx ↦ hx)
  rw [hid, Category.comp_id] at h
  exact h

/-- For ordered cuts, the comparison is the morphism induced by the inclusions of sublevels. -/
theorem filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_of_le
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : Monotone a) (hb : Monotone b) (hab : a ≤ b)
    (hcompact : ∀ q, IsCompact (f ⁻¹' Icc (a q ⊓ b q) (a q ⊔ b q)))
    (hcrit : ∀ q, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a q ⊓ b q) (a q ⊔ b q)) :
    (filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha hb hcompact hcrit).hom =
      filteredSpaceHomologicalSpectralSequenceMap (Y := TopCat.of M) (Y' := TopCat.of M) R
        ((sublevel_mono f).comp ha) ((sublevel_mono f).comp hb) (𝟙 _)
        (fun q _ hx ↦ (hx : f _ ≤ a q).trans (hab q)) := by
  have h := filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf ha hb hb
    hab le_rfl hcompact hcrit
  have hid := filteredSpaceHomologicalSpectralSequenceMap_id (Y := TopCat.of M) R
    ((sublevel_mono f).comp hb) (fun _ _ hx ↦ hx)
  rw [hid, Category.comp_id] at h
  exact h

/-- The image of the homology of a sublevel in the homology of the ambient manifold is unchanged
when its level moves across a compact band without critical points. Thus the two cuts give the
same filtration of the abutment under its identification with singular homology. -/
theorem imageSubobject_homologyMap_sublevel_eq (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s t : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc (s ⊓ t) (s ⊔ t)))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∉ Icc (s ⊓ t) (s ⊔ t)) (n : ℕ) :
    imageSubobject (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ s}).map) R n) =
    imageSubobject (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ t}).map) R n) := by
  have hordered (s' t' : ℝ) (hs' : s ⊓ t ≤ s') (hst : s' ≤ t') (ht' : t' ≤ s ⊔ t) :
      imageSubobject (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ s'}).map) R n) =
      imageSubobject (SSet.homologyMap (TopCat.toSSet.map
        (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ t'}).map) R n) := by
    have hband : Icc s' t' ⊆ Icc (s ⊓ t) (s ⊔ t) := Icc_subset_Icc hs' ht'
    have hiso := isIso_homologyMap_map_sublevelPair_of_mfderiv_ne_zero hf hst
      (isCompact_preimage_Icc_of_subset hf.continuous hcompact hs' ht')
      (fun x hx₁ hx₂ hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)
        (hband ⟨hx₁, hx₂⟩)) R n
    have hcomp : (sublevelPair f hst).map ≫
        (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ t'}).map =
        (TopPair.ofSubset (X := TopCat.of M) {x | f x ≤ s'}).map := by
      rw [TopPair.ofSubset_map, TopPair.ofSubset_map]
      ext x
      rfl
    rw [← hcomp, Functor.map_comp, SSet.homologyMap_comp, imageSubobject_iso_comp]
  exact (hordered s (s ⊔ t) inf_le_left le_sup_left le_rfl).trans
    (hordered t (s ⊔ t) inf_le_right le_sup_right le_rfl).symm

/-- On `E¹_{p,q}`, comparison of two regular cuts commutes with the relative homology maps of
pairs from their bands at position `p` into the corresponding band of any common upper cut. For
the pointwise maximum cut, the inclusion maps induce isomorphisms, so this characterizes the
first-page comparison. -/
@[reassoc]
theorem filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_f_comp_firstPageXIso
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : Monotone a) (hb : Monotone b) (hd : Monotone d)
    (had : a ≤ d) (hbd : b ≤ d)
    (hcompact : ∀ p, IsCompact (f ⁻¹' Icc (a p ⊓ b p) (a p ⊔ b p)))
    (hcrit : ∀ p, ∀ x ∈ criticalPoints I f, f x ∉ Icc (a p ⊓ b p) (a p ⊔ b p))
    (p q : ℤ) (n : ℕ) (hn : p + q = n) :
    ((filteredSpaceHomologicalSpectralSequenceSublevelIso R hf ha hb hcompact hcrit).hom.hom
      1 le_rfl).f (p, q) ≫
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
        ((sublevel_mono f).comp hb) p q (p - 1) p rfl rfl n hn).hom ≫
      TopPair.singularHomologyMap
        (sublevelPairInclusion f (hb (sub_le_self _ zero_le_one))
          (hd (sub_le_self _ zero_le_one)) (hbd (p - 1)) (hbd p)) R n =
      (filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
        ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hn).hom ≫
      TopPair.singularHomologyMap
        (sublevelPairInclusion f (ha (sub_le_self _ zero_le_one))
          (hd (sub_le_self _ zero_le_one)) (had (p - 1)) (had p)) R n := by
  have hnat (e : ℤ → ℝ) (he : Monotone e) (hed : e ≤ d) :=
    (filteredSpaceHomologicalSpectralSequenceFirstPageXIso_hom_naturality R
      ((sublevel_mono f).comp he) ((sublevel_mono f).comp hd) (𝟙 (TopCat.of M))
      (fun k _ hx ↦ (hx : f _ ≤ e k).trans (hed k)) p q (p - 1) p rfl rfl n hn).trans
      (congrArg (fun k ↦ _ ≫ TopPair.singularHomologyMap k R n)
        (filteredSpaceStepMap_sublevel_id_eq_sublevelPairInclusion f he hd hed
          (sub_le_self p zero_le_one)))
  rw [← hnat b hb hbd, ← hnat a ha had, ← Category.assoc,
    ← HomologicalComplex.comp_f, ← SpectralSequence.comp_hom,
    filteredSpaceHomologicalSpectralSequenceSublevelIso_hom_comp_of_le R hf ha hb hd had hbd
      hcompact hcrit]

end TauCeti
