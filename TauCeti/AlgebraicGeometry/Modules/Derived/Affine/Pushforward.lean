/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.CategoryTheory.ObjectProperty.Homology

/-!
# Direct image of cochain complexes along affine morphisms

On an affine morphism, applying direct image degreewise to a termwise quasi-coherent
complex and to its K-injective replacement gives quasi-isomorphic complexes. The comparison
can be checked on sections over the affine opens of the target.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules HomologicalComplex DerivedCategory

noncomputable section

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Over an open with affine inverse image, sections of the degreewise direct image of a
quasi-coherent complex compute the sections of a K-injective replacement. -/
private theorem quasiIso_sections_map_pushforward
    {P I : CochainComplex X.Modules ℤ} (hP : ∀ n, (P.X n).IsQuasicoherent)
    (p : P ⟶ I) [QuasiIso p] [I.IsKInjective] (V : Y.Opens)
    (hV : IsAffineOpen (f ⁻¹ᵁ V)) :
    QuasiIso (((sectionsFunctor V).mapHomologicalComplex (.up ℤ)).map
      (((pushforward f).mapHomologicalComplex (.up ℤ)).map p)) := by
  let U := f ⁻¹ᵁ V
  let R := Scheme.Modules.restrictFunctor U.ι
  let S := sectionsFunctor (⊤ : U.toScheme.Opens)
  let G := sectionsFunctor V
  let A := forget₂ (ModuleCat.{u} Γ(U.toScheme, ⊤)) AddCommGrpCat
  let B := forget₂ (ModuleCat.{u} Γ(Y, V)) AddCommGrpCat
  have : IsAffine U.toScheme := hV
  have hRP (n : ℤ) : (((R.mapHomologicalComplex (.up ℤ)).obj P).X n).IsQuasicoherent :=
    have := hP n
    inferInstanceAs ((R.obj (P.X n)).IsQuasicoherent)
  have := isKInjective_restrictFunctor_mapHomologicalComplex_obj U.ι I
  let P' := (R.mapHomologicalComplex (.up ℤ)).obj P
  have hq : QuasiIso ((S.mapHomologicalComplex (.up ℤ)).map
      ((R.mapHomologicalComplex (.up ℤ)).map p)) :=
    quasiIso_map_sectionsFunctor_of_isKInjective
      (fun n ↦ ObjectProperty.prop_homology_of_prop_X_prev_X_next
        (Scheme.Modules.isQuasicoherent U) P' n (hRP _) (hRP _) (hRP _))
      (fun n ↦ by
        have : (P'.sc n).X₁.IsQuasicoherent := hRP _
        have : (P'.sc n).X₂.IsQuasicoherent := hRP _
        exact preservesLeftHomologyOf_sectionsFunctor_of_isQuasicoherent (P'.sc n)) _
  let e : R ⋙ S ⋙ A ≅ pushforward f ⋙ G ⋙ B :=
    NatIso.ofComponents (fun M ↦ M.restrictAppTopIso U)
      (fun φ ↦ restrictFunctor_map_app_restrictAppTopIso_hom φ U)
  let c := ComplexShape.up ℤ
  let e' := Functor.mapHomologicalComplexCompIso
      (Iso.refl (R ⋙ S ⋙ A)) c
  let d₁ := Functor.isoWhiskerLeft (R.mapHomologicalComplex c)
      (Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ A)) c)
  let d₂ := Functor.isoWhiskerLeft ((pushforward f).mapHomologicalComplex c)
      (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ B)) c)
  let d := d₁ ≪≫ e' ≪≫ NatIso.mapHomologicalComplex e c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (pushforward f ⋙ G ⋙ B)) c).symm ≪≫ d₂.symm
  have hq' : QuasiIso ((A.mapHomologicalComplex c).map
      ((S.mapHomologicalComplex c).map ((R.mapHomologicalComplex c).map p))) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ B).mp
  exact quasiIso_of_arrow_mk_iso _ _ (Arrow.isoMk (d.app P) (d.app I) (d.hom.naturality p).symm)
    (hφ := hq')

/-- Taking a degreewise direct image along an affine morphism takes a quasi-coherent complex
and its K-injective replacement to quasi-isomorphic complexes. -/
theorem quasiIso_map_pushforward_of_isKInjective [IsAffineHom f]
    {P I : CochainComplex X.Modules ℤ} (hP : ∀ n, (P.X n).IsQuasicoherent)
    (p : P ⟶ I) [QuasiIso p] [I.IsKInjective] :
    QuasiIso (((pushforward f).mapHomologicalComplex (.up ℤ)).map p) := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  intro n
  rw [HomologicalComplex.exactAt_iff]
  apply ShortComplex.exact_of_isBasis_sectionsFunctor _ Y.isBasis_affineOpens
  intro V hV
  let G := sectionsFunctor V
  let q := ((pushforward f).mapHomologicalComplex (.up ℤ)).map p
  have h := f.quasiIso_sections_map_pushforward hP p V (IsAffineOpen.preimage hV f)
  have hexact := (CochainComplex.quasiIso_iff_acyclic_mappingCone _).mp h n
  exact (G.mapHomologicalComplex_obj_exactAt_iff _ n).mp
    (hexact.of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso q G).symm)

/-- For an affine morphism, termwise pushforward computes the total direct image of a
quasi-coherent complex. -/
theorem isIso_rightDerivedFunctorUnit_pushforward_app [IsAffineHom f]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (P : CochainComplex X.Modules ℤ) (hP : ∀ n, (P.X n).IsQuasicoherent) :
    IsIso ((Scheme.Modules.pushforward f).rightDerivedFunctorUnit.app P) := by
  obtain ⟨I, p, hp, hI⟩ := TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective P
  have hq := f.quasiIso_map_pushforward_of_isKInjective hP p
  have h := (Scheme.Modules.pushforward f).rightDerivedFunctorUnit.naturality p
  have : IsIso ((Scheme.Modules.pushforward f).rightDerivedFunctorUnit.app P ≫
      (Q ⋙ f.totalDirectImage).map p) := by
    rw [← h]
    dsimp only [Functor.comp_map]
    infer_instance
  have : IsIso ((Q ⋙ f.totalDirectImage).map p) := by
    dsimp only [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Q ⋙ f.totalDirectImage).map p)

end AlgebraicGeometry.Scheme.Hom
