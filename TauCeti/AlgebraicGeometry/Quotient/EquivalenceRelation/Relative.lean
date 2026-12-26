/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation.Basic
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
maps of spectra, identified with the spectrum of the equalizer of the two maps of sections
(`AlgHom.exists_affineCoequalizerπ_comp_hom_eq_SpecMap_algebraMap_equalizer`).

## References

* The Stacks Project, Proposition 39.23.9 (Tag 03BM), for the quotient on the affine charts.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace CategoryTheory.CommMon

noncomputable section

variable {X : Scheme.{u}} {A B : CommMon X.Modules} [A.X.IsQuasicoherent] [B.X.IsQuasicoherent]
    (f g : A ⟶ B) [IsEquivalenceRelation (relativeSpecMap f) (relativeSpecMap g)]
    [IsFinite (relativeSpecMap f)] [Flat (relativeSpecMap f)]
    [LocallyOfFinitePresentation (relativeSpecMap f)]

/-- On the chart over an affine open `U`, the inclusion of the sections on which `f` and `g` agree
is the quotient of the restricted relation: its kernel pair is the restricted relation, and it is
finite, flat, surjective and locally of finite presentation. -/
private theorem equalizer_chart (U : X.AffineZariskiSite) :
    let q := Spec.map ((equalizerSubalgebraPresheaf f g).sectionsPresheafι.app (Opposite.op U.val))
    IsKernelPair q (Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom))
        (Spec.map (CommRingCat.ofHom (sectionsAlgHom g U.val).toRingHom)) ∧
      IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  have hs := isPullback_relativeSpecCover_f_relativeSpecMap f U
  -- the chart is an open immersion; `hs` gives its source as `Spec Γ(A.X, U)`, which instance
  -- search does not unfold to the source of the cover
  have : Mono (X := Spec (CommRingCat.of Γ(A.X, U.val))) (A.relativeSpecCover.f U) :=
    inferInstanceAs (Mono (A.relativeSpecCover.f U))
  have : IsEquivalenceRelation (Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom))
      (Spec.map (CommRingCat.ofHom (sectionsAlgHom g U.val).toRingHom)) :=
    IsEquivalenceRelation.of_isPullback_of_mono hs (relativeSpecCover_f_relativeSpecMap g U)
  have : IsFinite (Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hs inferInstance
  have : Flat (Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom)) :=
    MorphismProperty.of_isPullback (P := @Flat) hs inferInstance
  have : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (sectionsAlgHom f U.val).toRingHom)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hs inferInstance
  let φ := sectionsAlgHom f U.val
  let ψ := sectionsAlgHom g U.val
  -- the spectrum of the equalizer of `φ` and `ψ` is the affine coequalizer of their spectra
  have h : let q := Spec.map (CommRingCat.ofHom (algebraMap (AlgHom.equalizer φ ψ) Γ(A.X, U.val)))
      IsKernelPair q (Spec.map (CommRingCat.ofHom φ.toRingHom))
          (Spec.map (CommRingCat.ofHom ψ.toRingHom)) ∧
        IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
    obtain ⟨e, he⟩ := φ.exists_affineCoequalizerπ_comp_hom_eq_SpecMap_algebraMap_equalizer ψ
    rw [← he]
    exact ⟨(Scheme.Hom.isKernelPair_affineCoequalizerπ _ _).comp_of_mono, inferInstance,
      inferInstance, inferInstance, inferInstance⟩
  -- the sections on which `f` and `g` agree are that equalizer
  rw [← equalizerSections_eq_equalizer, ← equalizerSubalgebraPresheaf_sections] at h
  dsimp only
  rw [SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap]
  exact h

/-- The relative quotient projection is finite. -/
instance isFinite_equalizerSubalgebraPresheaf_relativeSpecπ :
    IsFinite (equalizerSubalgebraPresheaf f g).relativeSpecπ :=
  ((equalizerSubalgebraPresheaf f g).relativeSpecπ_iff @IsFinite).mpr fun U ↦
    SubalgebraPresheaf.sectionsPresheafι_app_eq_algebraMap _ U.val ▸
      (equalizer_chart f g U).2.1

/-- The relative quotient projection is flat. -/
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
  refine Scheme.isPullback_of_openCover _ _ _ _ A.relativeSpecCover ?_
  intro (U : X.AffineZariskiSite)
  have hs := isPullback_relativeSpecCover_f_relativeSpecMap f U
  have hg := relativeSpecCover_f_relativeSpecMap g U
  have hq := (equalizerSubalgebraPresheaf f g).isPullback_relativeSpecπ U
  have hp := (equalizer_chart f g U).1.paste_vert hq
  rw [hq.w] at hp
  -- the identities relate `Spec` of the sections to the charts of the covers, which agree by
  -- definition
  refine hp.of_iso hs.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hs.isoPullback_hom_snd.symm
  · rw [Iso.refl_hom, Category.comp_id]
    -- the chart of the cover pulled back along `relativeSpecMap f` is the first projection
    -- `pullback.fst`, which `hs.isoPullback` identifies with the chart of `B`
    exact hg.symm.trans (hs.isoPullback_hom_fst_assoc _).symm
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
theorem exists_quotient_of_isAffineHom {R X B : Scheme.{u}} (s t : R ⟶ X) (b : X ⟶ B)
    (w : t ≫ b = s ≫ b) [IsAffineHom b] [IsEquivalenceRelation s t] [IsFinite s] [Flat s]
    [LocallyOfFinitePresentation s] :
    ∃ (Q : Scheme.{u}) (q : X ⟶ Q) (d : Q ⟶ B), q ≫ d = b ∧ IsAffineHom d ∧
      IsKernelPair q s t ∧ IsFinite q ∧ Flat q ∧ Surjective q ∧ LocallyOfFinitePresentation q := by
  let r := s ≫ b
  have hr : t ≫ b = r := by simpa only [r] using w
  have : IsAffineHom r := inferInstanceAs (IsAffineHom (s ≫ b))
  let f := pushforwardStructureAlgebraMap s (rfl : s ≫ b = r)
  let g := pushforwardStructureAlgebraMap t hr
  let i := b.relativeSpecFunctionsToScheme
  let j := r.relativeSpecFunctionsToScheme
  have h₁ : relativeSpecMap f ≫ i = j ≫ s := relativeSpecFunctionsToScheme_naturality s rfl
  have h₂ : relativeSpecMap g ≫ i = j ≫ t := relativeSpecFunctionsToScheme_naturality t hr
  have : IsIso i := inferInstanceAs (IsIso b.relativeSpecFunctionsToScheme)
  have : IsIso j := inferInstanceAs (IsIso r.relativeSpecFunctionsToScheme)
  have hs : IsPullback j (relativeSpecMap f) s i := .of_horiz_isIso ⟨h₁.symm⟩
  have := IsEquivalenceRelation.of_isPullback_of_mono hs h₂.symm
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
