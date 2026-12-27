/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Topology
import TauCeti.Topology.Homeomorph.Inducing

/-!
# Sheafiness of Tate rings: independence of the plus ring, and rational localisation

A Huber ring `A` is sheafy (`TauCeti.Huber.IsSheafyRing`) when the structure presheaf of
`Spa(A, A⁺)` is a sheaf for every ring of integral elements `A⁺`. For a Tate ring `A` one ring of
integral elements is enough. Hence every completed rational localisation `A⟨T/s⟩` of a sheafy Tate
ring is sheafy: for one choice of plus ring, `Spa(A⟨T/s⟩, A_U⁺)` is an open subspace of
`Spa(A, A⁺)`.

The proof uses the reduction of the sheaf condition to the two-piece Laurent covers
`W ∩ {|f| ≤ 1}`, `W ∩ {|f| ≥ 1}` of rational subsets `W`
(`TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_continuousLaurentGluing`). Such a
cover is given by elements of `A`, so it makes sense for every plus ring. The sections over `R(T/s)`
are `A⟨T/s⟩`, and the restriction maps are the refinement maps between these rings. Neither depends
on the plus ring, so the sheaf condition for a Laurent cover does not depend on it.

## Main results

* `TauCeti.Huber.isSheafyForEveryPresentation_iff_of_isRingOfIntegralElements`: for a Tate ring,
  the sheaf condition does not depend on the ring of integral elements.
* `TauCeti.Huber.isSheafyRing_iff_isSheafyForEveryPresentation`: a Tate ring is sheafy exactly when
  the sheaf condition holds for one given ring of integral elements.
* `TauCeti.Huber.PairOfDefinition.isSheafyRing_completion_locTopology`: completed rational
  localisations `A⟨T/s⟩` of a sheafy Tate ring are sheafy.

## References

* [D. Hansen and K. S. Kedlaya, *Sheafiness criteria for Huber rings*], §4, Lemma 4.3.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark 8.4, Definition 8.26 and
  Lemma 8.34.
-/

public section

open CategoryTheory TopologicalSpace Topology Opposite TauCeti.Huber TauCeti.Huber.PairOfDefinition

universe v

namespace TauCeti.ValuationSpectrum

/-! ### Sections over a rational subset do not depend on the plus ring -/

section PlusChange

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {A₁ A₂ : Subring A}
  (h₁ : ∀ ⦃a⦄, a ∈ A₁ → IsPowerBounded a) (h₂ : ∀ ⦃a⦄, a ∈ A₂ → IsPowerBounded a)

/-- Sections over the rational subset `R(p)` for the plus rings `A₁` and `A₂`, both identified with
the completed localisation of the presentation `p`. The opens are variables, so that intersections
of rational subsets are covered. -/
private noncomputable def plusChangeIso (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) {V₁ : Opens ↥(spa A₁)}
    {V₂ : Opens ↥(spa A₂)} (e₁ : V₁ = spaBasicOpen A₁ p.num p.den)
    (e₂ : V₂ = spaBasicOpen A₂ p.num p.den) :
    presentationLimit (P := P) A₁ V₁ ≅ presentationLimit (P := P) A₂ V₂ :=
  eqToIso (by rw [e₁]) ≪≫ presentationLimitRationalIso A₁ h₁ p hp ≪≫
    (presentationLimitRationalIso A₂ h₂ p hp).symm ≪≫ eqToIso (by rw [e₂])

private theorem presentationLimitMap_comp_plusChangeIso_hom {p q : Presentation P} (hpq : p ≤ q)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    {V₁ W₁ : Opens ↥(spa A₁)} {V₂ W₂ : Opens ↥(spa A₂)}
    (e₁ : V₁ = spaBasicOpen A₁ p.num p.den) (e₂ : V₂ = spaBasicOpen A₂ p.num p.den)
    (e₁' : W₁ = spaBasicOpen A₁ q.num q.den) (e₂' : W₂ = spaBasicOpen A₂ q.num q.den)
    (i₁ : W₁ ≤ V₁) (i₂ : W₂ ≤ V₂) :
    presentationLimitMap (P := P) i₁ ≫ (plusChangeIso h₁ h₂ q hq e₁' e₂').hom =
      (plusChangeIso h₁ h₂ p hp e₁ e₂).hom ≫ presentationLimitMap (P := P) i₂ := by
  subst e₁ e₂ e₁' e₂'
  -- on both sides, restriction is the refinement map `A⟨p⟩ ⟶ A⟨q⟩`
  have a := presentationLimitRationalIso_inv_comp_map_comp_hom A₁ h₁ p q hp hq i₁
  have b := presentationLimitRationalIso_inv_comp_map_comp_hom A₂ h₂ p q hp hq i₂
  rw [← restrictionHom_eq_homOfRationalSubsetSubset _ _ hpq, Iso.inv_comp_eq] at a b
  rw [← Iso.eq_comp_inv, Category.assoc] at a b
  simp only [plusChangeIso, eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp,
    Category.comp_id, Iso.symm_hom, Category.assoc, a, b, Iso.inv_hom_id_assoc]

/-- `plusChangeIso` as a homeomorphism. -/
private noncomputable def plusChangeHomeo (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) {V₁ : Opens ↥(spa A₁)}
    {V₂ : Opens ↥(spa A₂)} (e₁ : V₁ = spaBasicOpen A₁ p.num p.den)
    (e₂ : V₂ = spaBasicOpen A₂ p.num p.den) :
    presentationLimit (P := P) A₁ V₁ ≃ₜ presentationLimit (P := P) A₂ V₂ :=
  TopCat.homeoOfIso ((TopCommRingCat.isCompleteSeparated.ι ⋙
    forget₂ _root_.TopCommRingCat TopCat).mapIso (plusChangeIso h₁ h₂ p hp e₁ e₂))

private theorem plusChangeHomeo_presentationLimitMap {p q : Presentation P} (hpq : p ≤ q)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    {V₁ W₁ : Opens ↥(spa A₁)} {V₂ W₂ : Opens ↥(spa A₂)}
    (e₁ : V₁ = spaBasicOpen A₁ p.num p.den) (e₂ : V₂ = spaBasicOpen A₂ p.num p.den)
    (e₁' : W₁ = spaBasicOpen A₁ q.num q.den) (e₂' : W₂ = spaBasicOpen A₂ q.num q.den)
    (i₁ : W₁ ≤ V₁) (i₂ : W₂ ≤ V₂) (x : presentationLimit (P := P) A₁ V₁) :
    plusChangeHomeo h₁ h₂ q hq e₁' e₂' ((presentationLimitMap (P := P) i₁).hom.val x) =
      (presentationLimitMap (P := P) i₂).hom.val (plusChangeHomeo h₁ h₂ p hp e₁ e₂ x) :=
  congrArg (fun φ ↦ φ.hom.val x)
    (presentationLimitMap_comp_plusChangeIso_hom h₁ h₂ hpq hp hq e₁ e₂ e₁' e₂' i₁ i₂)

variable {ι : Type*} {p : Presentation P} {q : ι → Presentation P} (hpq : ∀ i, p ≤ q i)
  (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
  (hq : ∀ i, IsOpen (Ideal.span ((q i).num : Set A) : Set A))
  {W₁ : Opens ↥(spa A₁)} {W₂ : Opens ↥(spa A₂)}
  {U₁ : ι → Opens ↥(spa A₁)} {U₂ : ι → Opens ↥(spa A₂)}
  (eW₁ : W₁ = spaBasicOpen A₁ p.num p.den) (eW₂ : W₂ = spaBasicOpen A₂ p.num p.den)
  (eU₁ : ∀ i, U₁ i = spaBasicOpen A₁ (q i).num (q i).den)
  (eU₂ : ∀ i, U₂ i = spaBasicOpen A₂ (q i).num (q i).den)
  (hUW₁ : ∀ i, U₁ i ≤ W₁) (hUW₂ : ∀ i, U₂ i ≤ W₂)

include h₁ h₂ hpq hp hq eW₁ eW₂ eU₁ eU₂

/-- The sheaf condition for the cover of `R(p)` by the `R(q i)` does not depend on the plus ring. -/
private theorem isSheafFor_ofArrows_of_plusChange
    (h : (Presieve.ofArrows U₁ fun i ↦ homOfLE (hUW₁ i)).IsSheafFor
      (presentationLimitPresheaf P A₁ ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat)) :
    (Presieve.ofArrows U₂ fun i ↦ homOfLE (hUW₂ i)).IsSheafFor
      (presentationLimitPresheaf P A₂ ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) := by
  rw [isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap] at h ⊢
  intro x hx
  let eW := plusChangeHomeo h₁ h₂ p hp eW₁ eW₂
  let eU i := plusChangeHomeo h₁ h₂ (q i) (hq i) (eU₁ i) (eU₂ i)
  have hmap i a : eU i ((presentationLimitMap (P := P) (hUW₁ i)).hom.val a) =
      (presentationLimitMap (P := P) (hUW₂ i)).hom.val (eW a) :=
    plusChangeHomeo_presentationLimitMap h₁ h₂ (hpq i) hp (hq i) _ _ _ _ _ _ a
  -- the overlap of `R(q i)` and `R(q j)` is presented by the common refinement
  have hr i j : IsOpen (Ideal.span (((q i).commonRefinement (q j)).num : Set A) : Set A) := by
    simpa using (PresentationIndex.commonRefinement (V := (⊤ : Opens ↥(spa A₁)))
      ⟨q i, hq i, le_top⟩ ⟨q j, hq j, le_top⟩).isOpen_span
  have eO₁ i j : U₁ i ⊓ U₁ j = spaBasicOpen A₁ ((q i).commonRefinement (q j)).num
      ((q i).commonRefinement (q j)).den := by
    rw [spaBasicOpen_commonRefinement, eU₁, eU₁]
  have eO₂ i j : U₂ i ⊓ U₂ j = spaBasicOpen A₂ ((q i).commonRefinement (q j)).num
      ((q i).commonRefinement (q j)).den := by
    rw [spaBasicOpen_commonRefinement, eU₂, eU₂]
  obtain ⟨a, ha, hu⟩ := h (fun i ↦ (eU i).symm (x i)) fun i j ↦ by
    apply (plusChangeHomeo h₁ h₂ _ (hr i j) (eO₁ i j) (eO₂ i j)).injective
    rw [plusChangeHomeo_presentationLimitMap h₁ h₂ ((q i).le_commonRefinement_left (q j)) (hq i)
        (hr i j) (eU₁ i) (eU₂ i) _ _ _ inf_le_left,
      plusChangeHomeo_presentationLimitMap h₁ h₂ ((q i).le_commonRefinement_right (q j)) (hq j)
        (hr i j) (eU₁ j) (eU₂ j) _ _ _ inf_le_right]
    exact (congrArg _ ((eU i).apply_symm_apply (x i))).trans
      ((hx i j).trans (congrArg _ ((eU j).apply_symm_apply (x j)).symm))
  refine ⟨eW a, fun i ↦ by rw [← hmap, ha i, Homeomorph.apply_symm_apply], fun b hb ↦ ?_⟩
  rw [← hu (eW.symm b) fun i ↦ (eU i).injective (by
    rw [hmap, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hb i]),
    Homeomorph.apply_symm_apply]

/-- That sections over `R(p)` carry the topology induced by restriction to the `R(q i)` does not
depend on the plus ring. -/
private theorem isInducing_presentationLimitMap_of_plusChange
    (h : IsInducing fun (x : presentationLimit (P := P) A₁ W₁) i ↦
      (presentationLimitMap (P := P) (hUW₁ i)).hom.val x) :
    IsInducing fun (x : presentationLimit (P := P) A₂ W₂) i ↦
      (presentationLimitMap (P := P) (hUW₂ i)).hom.val x :=
  ((plusChangeHomeo h₁ h₂ p hp eW₁ eW₂).isInducing_pi_iff_of_homeomorph
    (fun i ↦ (plusChangeHomeo h₁ h₂ (q i) (hq i) (eU₁ i) (eU₂ i)).isInducing) fun x i ↦
      plusChangeHomeo_presentationLimitMap h₁ h₂ (hpq i) hp (hq i) _ _ _ _ _ _ x).mp h

end PlusChange

/-! ### Consequences of the sheaf property for a cover -/

section Cover

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A}
  (hF : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
    (presentationLimitPresheaf P Aplus))
  {ι : Type*} {W : Opens ↥(spa Aplus)} {U : ι → Opens ↥(spa Aplus)} (hUW : ∀ i, U i ≤ W)
  (hcov : ∀ x ∈ W, ∃ i, x ∈ U i)

omit [IsTopologicalRing A] in
include hcov in
private theorem generate_ofArrows_mem :
    Sieve.generate (Presieve.ofArrows U fun i ↦ homOfLE (hUW i)) ∈
      Opens.grothendieckTopology ↥(spa Aplus) W := fun x hx ↦
  have ⟨i, hi⟩ := hcov x hx
  ⟨U i, homOfLE (hUW i), ⟨_, 𝟙 _, _, Presieve.ofArrows.mk i, Category.id_comp _⟩, hi⟩

include hF hcov

private theorem isSheafFor_forget_of_isSheaf :
    (Presieve.ofArrows U fun i ↦ homOfLE (hUW i)).IsSheafFor
      (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) := by
  have h : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (((presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι) ⋙
        forget₂ _root_.TopCommRingCat CommRingCat) ⋙ forget CommRingCat) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ <| Presheaf.isSheaf_comp_of_isSheaf _ _ _ <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ _ hF
  exact ((isSheaf_iff_isSheaf_of_type _ _).mp h).isSheafFor _ (generate_ofArrows_mem hUW hcov)

private theorem isInducing_presentationLimitMap_of_isSheaf :
    IsInducing fun (x : presentationLimit (P := P) Aplus W) i ↦
      (presentationLimitMap (P := P) (hUW i)).hom.val x := by
  have h := TopCommRingCat.isInducing_restrictionMap_of_isSheafFor
    (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (Presieve.ofArrows U fun i ↦ homOfLE (hUW i)) fun E ↦
      (Presieve.isSheafFor_iff_generate _).mpr <|
        Presheaf.isSheaf_comp_of_isSheaf _ _ TopCommRingCat.isCompleteSeparated.ι hF E _
          (generate_ofArrows_mem hUW hcov)
  refine (isInducing_restrictionMap_iff_isInducing_presentationLimitMap P hUW).mp
    ⟨h.eq_induced.trans ?_⟩
  -- every arrow of the presieve is one of the inclusions `U i ≤ W`
  have hσ : Function.Surjective fun i ↦ (⟨U i, homOfLE (hUW i), .mk i⟩ : (V : Opens ↥(spa Aplus)) ×
      { f : V ⟶ W // Presieve.ofArrows U (fun i ↦ homOfLE (hUW i)) f }) := by
    rintro ⟨_, _, ⟨i⟩⟩
    exact ⟨i, rfl⟩
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  exact (hσ.iInf_comp _).symm

end Cover

/-! ### Laurent gluing for sheafy Tate rings -/

section Gluing

/-- The predicate to which Laurent gluing applies: the sheaf condition holds for one ring of
integral elements. -/
private def IsSheafyForSome (A : Type v) [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] : Prop :=
  ∃ Aplus : Subring A, IsSheafyForEveryPresentation Aplus

private theorem isSheafyForSome_completion {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A) {Aplus : Subring A}
    (h : IsSheafyForEveryPresentation Aplus) (T : Finset A) (s : A) (S : Type v) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isTateRing_completion_locTopology_of_isTateRing P T s S hden
    IsSheafyForSome (UniformSpace.Completion S) := by
  -- the localisation does not depend on the pair of definition, so take one inside `Aplus`
  obtain ⟨Q, hQ, -⟩ := h.exists_compatible_isSheaf
  have hdenQ := hasDenominatorPower_of_isOpen_span Q T s S hT
  have key (u : UniformSpace S) [IsUniformAddGroup S] [IsTopologicalRing S]
      [IsTateRing (UniformSpace.Completion S)] (hu : u = locUniformSpace Q T s S hdenQ) :
      IsSheafyForSome (UniformSpace.Completion S) := by
    subst hu
    exact ⟨_, isSheafyForEveryPresentation_rationalLocalizationPair Q
      ⟨Aplus, h.isRingOfIntegralElements⟩ hQ T s S hdenQ hT h⟩
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isTateRing_completion_locTopology_of_isTateRing P T s S hden
  exact key _ (locUniformSpace_congr_pairOfDefinition P Q T s S hden hdenQ)

variable {A : Type v} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
  (P : PairOfDefinition A) {A₁ A₂ : Subring A}

/-- Laurent gluing for the plus ring `A₂` from the sheaf condition for the plus ring `A₁`. -/
private theorem laurentCoverOpen_of_isSheafyForEveryPresentation
    (h : IsSheafyForEveryPresentation A₁) (h₂ : ∀ ⦃a⦄, a ∈ A₂ → IsPowerBounded a)
    {W : Opens ↥(spa A₂)} (hW : W ∈ spaRationalOpens A₂) (f : A) :
    (Presieve.ofArrows (fun b ↦ W ⊓ laurentCoverOpen A₂ f b)
      fun _ ↦ homOfLE inf_le_left).IsSheafFor
        (presentationLimitPresheaf P A₂ ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
          forget _root_.TopCommRingCat) ∧
    IsInducing fun (x : presentationLimit (P := P) A₂ W) (b : Bool) ↦
      (presentationLimitMap (P := P)
        (inf_le_left : W ⊓ laurentCoverOpen A₂ f b ≤ W)).hom.val x := by
  classical
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  have hF := ((isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mp h).2
  have h₁ := h.isRingOfIntegralElements.isPowerBounded_of_mem
  let p : Presentation P := ⟨T, s, hasDenominatorPower_of_isOpen_span P T s _ hT⟩
  -- presentations of `{|f| ≤ 1}` and `{|f| ≥ 1}`, for both plus rings
  have hl (b : Bool) : IsOpen
      (Ideal.span ((cond b {f, 1} {1} : Finset A) : Set A) : Set A) := by
    rw [(Ideal.eq_top_iff_one _).2 (Ideal.subset_span (by cases b <;> simp))]
    exact isOpen_univ
  let l (b : Bool) : Presentation P :=
    ⟨cond b {f, 1} {1}, cond b 1 f, hasDenominatorPower_of_isOpen_span P _ _ _ (hl b)⟩
  have hq (b : Bool) : IsOpen (Ideal.span ((p.commonRefinement (l b)).num : Set A) : Set A) := by
    simpa using (PresentationIndex.commonRefinement (V := (⊤ : Opens ↥(spa A₁)))
      ⟨p, hT, le_top⟩ ⟨l b, hl b, le_top⟩).isOpen_span
  have eU (B : Subring A) (b : Bool) : spaBasicOpen B T s ⊓ laurentCoverOpen B f b =
      spaBasicOpen B (p.commonRefinement (l b)).num (p.commonRefinement (l b)).den :=
    (spaBasicOpen_commonRefinement B p (l b)).symm
  have hcov : ∀ x ∈ spaBasicOpen A₁ T s, ∃ b, x ∈ spaBasicOpen A₁ T s ⊓ laurentCoverOpen A₁ f b :=
    fun x hx ↦ by
      rcases x.val.toValuativeRel.vle_total f 1 with hf | hf
      · exact ⟨true, hx, by
          simp [laurentCoverOpen, mem_spaBasicOpen, mem_rationalSubset_iff, hf, x.property]⟩
      · exact ⟨false, hx, mem_spaBasicOpen.mpr
          ((mem_rationalSubset_singleton_one_iff x.property f).mpr hf)⟩
  have hle (b : Bool) := p.le_commonRefinement_left (l b)
  exact ⟨isSheafFor_ofArrows_of_plusChange h₁ h₂ hle hT hq rfl rfl (eU A₁) (eU A₂)
      (fun _ ↦ inf_le_left) _ (isSheafFor_forget_of_isSheaf hF _ hcov),
    isInducing_presentationLimitMap_of_plusChange h₁ h₂ hle hT hq rfl rfl (eU A₁) (eU A₂)
      (fun _ ↦ inf_le_left) _ (isInducing_presentationLimitMap_of_isSheaf hF _ hcov)⟩

private theorem continuousLaurentGluing_isSheafyForSome :
    ContinuousLaurentGluing.{v} fun A _ _ _ _ ↦ IsSheafyForSome A where
  completion_localization P T s hT := fun ⟨_, h⟩ ↦ isSheafyForSome_completion P h T s _ _ hT
  isSheafFor_ofArrows_inf_laurentCoverOpen P _ := fun ⟨_, h⟩ h₂ _ hW f ↦
    (laurentCoverOpen_of_isSheafyForEveryPresentation P h h₂ hW f).1
  isInducing_inf_laurentCoverOpen P _ := fun ⟨_, h⟩ h₂ _ hW f ↦ by
    refine ⟨(laurentCoverOpen_of_isSheafyForEveryPresentation P h h₂ hW f).2.eq_induced.trans ?_⟩
    simp only [Pi.topologicalSpace, instTopologicalSpaceProd, induced_inf, induced_compose,
      iInf_bool_eq]
    rfl

end Gluing

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber

open TauCeti.ValuationSpectrum

/-- **For a Tate ring, the sheaf condition does not depend on the plus ring**: if the structure
presheaf of `Spa(A, A₁)` is a sheaf for one ring of integral elements `A₁`, then so is that of
`Spa(A, A₂)` for every other ring of integral elements `A₂`. `A` need not be complete. -/
theorem isSheafyForEveryPresentation_iff_of_isRingOfIntegralElements {A : Type v} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] {A₁ A₂ : Subring A}
    (h₁ : IsRingOfIntegralElements A₁) (h₂ : IsRingOfIntegralElements A₂) :
    IsSheafyForEveryPresentation A₁ ↔ IsSheafyForEveryPresentation A₂ := by
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  have key {B C : Subring A} (hC : IsRingOfIntegralElements C)
      (hB : IsSheafyForEveryPresentation B) : IsSheafyForEveryPresentation C :=
    ⟨hC, fun P hP ↦ isSheaf_presentationLimitPresheaf_of_continuousLaurentGluing P
      continuousLaurentGluing_isSheafyForSome ⟨B, hB⟩ hP hC.isPowerBounded_of_mem⟩
  exact ⟨key h₂, key h₁⟩

/-- **One plus ring decides whether a Tate ring is sheafy**: for any ring of integral elements `A⁺`
of a Tate ring `A`, the ring `A` is sheafy exactly when the structure presheaf of `Spa(A, A⁺)` is a
sheaf. `A` need not be complete or Hausdorff. -/
theorem isSheafyRing_iff_isSheafyForEveryPresentation {A : Type v} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] {Aplus : Subring A}
    (hAplus : IsRingOfIntegralElements Aplus) :
    IsSheafyRing A ↔ IsSheafyForEveryPresentation Aplus := by
  refine ⟨fun h ↦ h.isSheafyForEveryPresentation hAplus, fun h ↦ isSheafyRing_iff.mpr fun B hB ↦ ?_⟩
  have h' := (isSheafyForEveryPresentation_completionPlus_iff hAplus).mpr h
  exact (isSheafyForEveryPresentation_iff_of_isRingOfIntegralElements
    h'.isRingOfIntegralElements hB).mp h'

/-- **Rational localisation preserves sheafiness** of Tate rings: if `A` is a sheafy Tate ring and
`T` spans an open ideal of `A`, then the completed rational localisation `A⟨T/s⟩` is sheafy, for
every pair of definition `P` used to form its topology. `A` need not be complete or Hausdorff. -/
theorem PairOfDefinition.isSheafyRing_completion_locTopology {A : Type v} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type v) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : P.HasDenominatorPower T s S)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (hA : IsSheafyRing A) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P.isHuberRing_completion_locTopology T s S hden
    IsSheafyRing (UniformSpace.Completion S) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
  have h₀ := isRingOfIntegralElements_powerBoundedSubring (A := A)
  obtain ⟨B, hB⟩ := isSheafyForSome_completion P (hA.isSheafyForEveryPresentation h₀) T s S hden hT
  exact (isSheafyRing_iff_isSheafyForEveryPresentation hB.isRingOfIntegralElements).mpr hB

end TauCeti.Huber

end
