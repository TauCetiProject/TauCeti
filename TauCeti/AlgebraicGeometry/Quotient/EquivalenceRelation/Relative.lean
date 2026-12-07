/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equalizer
public import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-!
# Quotients of equivalence relations affine over a common base

The equalizer of the two pullbacks on functions defines a relative spectrum over the base.
Its projection is finite locally free and represents the fppf quotient when the two maps
form an equivalence relation and the first map is finite locally free. On an affine chart the
quotient is the affine coequalizer `AlgebraicGeometry.Scheme.Hom.affineCoequalizerπ` of the two
maps of spectra, identified with the spectrum of the equalizer of the two ring maps.

## References

* The Stacks Project, Proposition 39.23.9 (Tag 03BM), for the quotient on the affine charts.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace CategoryTheory.IsEquivalenceRelation

open TauCeti.CategoryTheory

/-- Restrict an equivalence relation to a subobject when the first projection pulls back
and the second projection preserves that subobject. -/
theorem of_isPullback_of_mono {C : Type*} [Category* C] {R X R' X' : C}
    {s t : R ⟶ X} [h : IsEquivalenceRelation s t] {s' t' : R' ⟶ X'} [HasPullback t' s']
    {j : R' ⟶ R} {i : X' ⟶ X} (hi : Mono i) (hs : IsPullback j s' s i)
    (ht : j ≫ t = t' ≫ i) : IsEquivalenceRelation s' t' := by
  apply isEquivalenceRelation_iff.mpr
  refine ⟨⟨fun _ a b h₁ h₂ ↦ ?_⟩, fun T ↦ ?_⟩
  · apply hs.hom_ext _ h₁
    apply JointlyMono₂.right_cancellation (p₁ := s) (p₂ := t)
    · rw [Category.assoc, Category.assoc, hs.w, ← Category.assoc, ← Category.assoc, h₁]
    · rw [Category.assoc, Category.assoc, ht, ← Category.assoc, ← Category.assoc, h₂]
  · have equiv := h.nonempty_equivalenceRelation.some.equivalence_ofPairHom T
    have iff_rel (a b : T ⟶ X') :
        Rel.ofPairHom s' t' T a b ↔ Rel.ofPairHom s t T (a ≫ i) (b ≫ i) := by
      rw [Rel.ofPairHom_iff, Rel.ofPairHom_iff]
      constructor
      · rintro ⟨r, rfl, rfl⟩
        exact ⟨r ≫ j, by rw [Category.assoc, hs.w, Category.assoc],
          by rw [Category.assoc, ht, Category.assoc]⟩
      · rintro ⟨r, hr, hr'⟩
        refine ⟨hs.lift r a hr, hs.lift_snd _ _ _, (cancel_mono i).mp ?_⟩
        rw [Category.assoc, ← ht, hs.lift_fst_assoc, hr']
    exact ⟨fun a ↦ (iff_rel a a).mpr (equiv.refl _),
      fun {a b} hab ↦ (iff_rel b a).mpr (equiv.symm ((iff_rel a b).mp hab)),
      fun {a b c} hab hbc ↦ (iff_rel a c).mpr (equiv.trans ((iff_rel a b).mp hab)
        ((iff_rel b c).mp hbc))⟩

end CategoryTheory.IsEquivalenceRelation

namespace RingHom

/-- For ring maps `s t : A →+* B` whose spectra form an equivalence relation with `Spec.map s`
finite locally free, the spectrum of the inclusion of the equalizer `s.eqLocus t` is the quotient.
This is the affine coequalizer of the two spectra, identified with `Spec (s.eqLocus t)` through
`Scheme.ΓSpecIso`. -/
private theorem quotientSpecProperties {A B : Type u} [CommRing A] [CommRing B] (s t : A →+* B)
    [IsEquivalenceRelation (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom t))]
    (hf : IsFinite (Spec.map (CommRingCat.ofHom s)))
    (hfl : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom s)))
    (hl : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom s))) :
    let q := Spec.map (CommRingCat.ofHom (s.eqLocus t).subtype)
    IsKernelPair q (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom t)) ∧
      IsFinite q ∧ AlgebraicGeometry.Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  let iA := Scheme.ΓSpecIso (.of A)
  let iB := Scheme.ΓSpecIso (.of B)
  -- on global sections, `Spec.map f` is `f` up to `ΓSpecIso`
  have key (f : A →+* B) (a : A) :
      (Spec.map (CommRingCat.ofHom f)).appTop.hom (iA.inv.hom a) = iB.inv.hom (f a) :=
    congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).hom a).symm
  let ψ := iA.symm.commRingCatIsoToRingEquiv.restrict (s.eqLocus t)
    ((Spec.map (CommRingCat.ofHom s)).appTop.hom.eqLocus
      (Spec.map (CommRingCat.ofHom t)).appTop.hom) fun a ↦ by
      change s a = t a ↔ (Spec.map (CommRingCat.ofHom s)).appTop.hom (iA.inv.hom a) =
        (Spec.map (CommRingCat.ofHom t)).appTop.hom (iA.inv.hom a)
      rw [key, key]
      exact (iB.symm.commRingCatIsoToRingEquiv.injective.eq_iff (a := s a) (b := t a)).symm
  have he : (Spec.map (CommRingCat.ofHom s)).affineCoequalizerπ (Spec.map (CommRingCat.ofHom t)) ≫
      Spec.map ψ.toCommRingCatIso.hom = Spec.map (CommRingCat.ofHom (s.eqLocus t).subtype) := by
    rw [Scheme.Hom.affineCoequalizerπ_def, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext a
    simp [ψ, iA, Iso.commRingCatIsoToRingEquiv]
  rw [← he]
  exact ⟨(Scheme.Hom.isKernelPair_affineCoequalizerπ _ _).comp_of_mono, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

end RingHom

namespace CategoryTheory.CommMon

noncomputable section

variable {X : Scheme.{u}} {A B : CommMon X.Modules} [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]
    (f g : A ⟶ B) [IsEquivalenceRelation (relativeSpecMap f) (relativeSpecMap g)]
    [IsFinite (relativeSpecMap f)] [Flat (relativeSpecMap f)]
    [LocallyOfFinitePresentation (relativeSpecMap f)]

private theorem equalizer_chart (U : X.AffineZariskiSite) :
    let s := Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom)
    let t := Spec.map (CommRingCat.ofHom (sectionsAlgHom g U.val).toRingHom)
    let q := Spec.map ((equalizerSubalgebraPresheaf f g).sectionsPresheafι.app (Opposite.op U.val))
    IsKernelPair q s t ∧ IsFinite q ∧ AlgebraicGeometry.Flat q ∧ Surjective q ∧
      LocallyOfFinitePresentation q := by
  let s := (sectionsAlgHom f U.val).toRingHom
  let t := (sectionsAlgHom g U.val).toRingHom
  let sf := Spec.map (CommRingCat.ofHom s)
  let tf := Spec.map (CommRingCat.ofHom t)
  have hs := isPullback_relativeSpecCover_f_relativeSpecMap f U
  have hi : Mono (A.relativeSpecCover.f U : Spec (CommRingCat.of Γ(A.X, U.val)) ⟶ _) :=
    inferInstanceAs (Mono (A.relativeSpecCover.f U))
  have : IsEquivalenceRelation sf tf :=
    IsEquivalenceRelation.of_isPullback_of_mono (s := relativeSpecMap f) (t := relativeSpecMap g)
      (i := (A.relativeSpecCover.f U : Spec (CommRingCat.of Γ(A.X, U.val)) ⟶ _)) hi hs
      (relativeSpecCover_f_relativeSpecMap g U)
  have hf : IsFinite sf := MorphismProperty.of_isPullback (P := @IsFinite) hs inferInstance
  have hfl : Flat sf := MorphismProperty.of_isPullback (P := @Flat) hs inferInstance
  have hl : LocallyOfFinitePresentation sf :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hs inferInstance
  let D := ((equalizerSubalgebraPresheaf f g).sections U.val).toSubring
  have hD : D = s.eqLocus t := by
    ext a
    change a ∈ (equalizerSubalgebraPresheaf f g).sections U.val ↔ _
    rw [equalizerSubalgebraPresheaf_sections, mem_equalizerSections]
    rfl
  simp only [SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap]
  change let q := Spec.map (CommRingCat.ofHom D.subtype)
         IsKernelPair q sf tf ∧ IsFinite q ∧ AlgebraicGeometry.Flat q ∧ Surjective q ∧
           LocallyOfFinitePresentation q
  rw [hD]
  exact RingHom.quotientSpecProperties s t hf hfl hl

/-- The relative quotient projection is finite. -/
instance isFinite_equalizerSubalgebraPresheaf_relativeSpecπ :
    IsFinite (equalizerSubalgebraPresheaf f g).relativeSpecπ :=
  ((equalizerSubalgebraPresheaf f g).relativeSpecπ_iff @IsFinite).mpr fun U ↦
    SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap _ U.val ▸
      (equalizer_chart f g U).2.1

/-- The relative quotient projection is faithfully flat. Its flatness comes from the
affine finite locally free quotient on each chart. -/
instance flat_equalizerSubalgebraPresheaf_relativeSpecπ :
    Flat (equalizerSubalgebraPresheaf f g).relativeSpecπ := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := RingHom.Flat)
  exact ((equalizerSubalgebraPresheaf f g).relativeSpecπ_iff @Flat).mpr fun U ↦
    SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap _ U.val ▸
      (equalizer_chart f g U).2.2.1

/-- The relative quotient projection covers its target. -/
instance surjective_equalizerSubalgebraPresheaf_relativeSpecπ :
    Surjective (equalizerSubalgebraPresheaf f g).relativeSpecπ :=
  ((equalizerSubalgebraPresheaf f g).relativeSpecπ_iff @Surjective).mpr fun U ↦
    SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap _ U.val ▸
      (equalizer_chart f g U).2.2.2.1

/-- The relative quotient projection is locally of finite presentation. -/
instance locallyOfFinitePresentation_equalizerSubalgebraPresheaf_relativeSpecπ :
    LocallyOfFinitePresentation (equalizerSubalgebraPresheaf f g).relativeSpecπ := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
    (Q := RingHom.FinitePresentation)
  exact ((equalizerSubalgebraPresheaf f g).relativeSpecπ_iff @LocallyOfFinitePresentation).mpr
    fun U ↦ SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap _ U.val ▸
      (equalizer_chart f g U).2.2.2.2

/-- The original relation is the kernel pair of the relative quotient projection. -/
theorem isKernelPair_equalizerSubalgebraPresheaf_relativeSpecπ :
    IsKernelPair (equalizerSubalgebraPresheaf f g).relativeSpecπ
      (relativeSpecMap f) (relativeSpecMap g) := by
  let D := equalizerSubalgebraPresheaf f g
  refine Scheme.isPullback_of_openCover _ _ _ _ A.relativeSpecCover ?_
  intro (U : X.AffineZariskiSite)
  have hs := isPullback_relativeSpecCover_f_relativeSpecMap f U
  have hg := relativeSpecCover_f_relativeSpecMap g U
  have hq := D.isPullback_relativeSpecπ U
  have hp := (equalizer_chart f g U).1.paste_vert hq
  rw [hq.w] at hp
  refine hp.of_iso hs.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hs.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans (hg.symm.trans
      ((hs.isoPullback_hom_fst_assoc (relativeSpecMap g)).symm.trans
        (congrArg (fun k ↦ hs.isoPullback.hom ≫ k ≫ relativeSpecMap g)
          (PreZeroHypercover.pullback₁_f _ A.relativeSpecCover.toPreZeroHypercover U).symm)))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- On the fppf site the relative spectrum of the invariant functions represents the quotient
by the given finite locally free relation. -/
def isColimitFppfYonedaEqualizerCofork :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map
      (equalizerSubalgebraPresheaf f g).relativeSpecπ)
      (by rw [← Functor.map_comp, relativeSpecMap_equalizerSubalgebraPresheaf_relativeSpecπ,
        Functor.map_comp]) : Cofork (Scheme.fppfTopology.yoneda.map (relativeSpecMap f))
          (Scheme.fppfTopology.yoneda.map (relativeSpecMap g))) :=
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology
    (isKernelPair_equalizerSubalgebraPresheaf_relativeSpecπ f g)
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

end

end CategoryTheory.CommMon

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.CommMon

/-- A finite locally free equivalence relation on a scheme affine over a common base has
a scheme quotient affine over that base. The quotient map is a finite locally free cover
whose kernel pair is the given relation. -/
theorem exists_quotient_of_affine_over {R X B : Scheme.{u}} (s t : R ⟶ X) (b : X ⟶ B)
    (w : t ≫ b = s ≫ b) [IsAffineHom b] [IsEquivalenceRelation s t] [IsFinite s] [Flat s]
    [LocallyOfFinitePresentation s] :
    ∃ (Q : Scheme.{u}) (q : X ⟶ Q) (d : Q ⟶ B), q ≫ d = b ∧ IsAffineHom d ∧
      IsKernelPair q s t ∧ IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  let r := s ≫ b
  have : IsAffineHom r := inferInstanceAs (IsAffineHom (s ≫ b))
  let f := pushforwardStructureAlgebraMap s (rfl : s ≫ b = r)
  let g := pushforwardStructureAlgebraMap t (show t ≫ b = r from w)
  let i := b.relativeSpecFunctionsToScheme
  let j := r.relativeSpecFunctionsToScheme
  have h₁ : relativeSpecMap f ≫ i = j ≫ s := relativeSpecFunctionsToScheme_naturality s rfl
  have h₂ : relativeSpecMap g ≫ i = j ≫ t := relativeSpecFunctionsToScheme_naturality t w
  have : IsIso i := inferInstanceAs (IsIso b.relativeSpecFunctionsToScheme)
  have : IsIso j := inferInstanceAs (IsIso r.relativeSpecFunctionsToScheme)
  have hs : IsPullback j (relativeSpecMap f) s i := .of_horiz_isIso ⟨h₁.symm⟩
  have := IsEquivalenceRelation.of_isPullback_of_mono (inferInstance : Mono i) hs h₂.symm
  have := MorphismProperty.of_isPullback (P := @IsFinite) hs (inferInstance : IsFinite s)
  have := MorphismProperty.of_isPullback (P := @Flat) hs (inferInstance : Flat s)
  have := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hs
    (inferInstance : LocallyOfFinitePresentation s)
  let D := equalizerSubalgebraPresheaf f g
  let π := D.relativeSpecπ
  have hπ : π ≫ D.relativeSpecToBase = i ≫ b :=
    D.relativeSpecπ_relativeSpecToBase.trans b.relativeSpecFunctionsToScheme_comp.symm
  have hk := isKernelPair_equalizerSubalgebraPresheaf_relativeSpecπ f g
  refine ⟨D.relativeSpec, inv i ≫ π, D.relativeSpecToBase, ?_, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hπ, IsIso.inv_hom_id_assoc]
  · exact hk.of_iso (asIso j) (asIso i) (asIso i) (Iso.refl _) h₁ h₂
      (by simp [π, D]) (by simp [π, D])
  all_goals dsimp only [π, D]; infer_instance

end AlgebraicGeometry.Scheme.Hom
