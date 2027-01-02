/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedHomology
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Exact colimits and principal décalage

The quotient by the submodule killed by `f` commutes with exact colimits, since
it is the image of multiplication by `f`. Applied to cohomology this gives a
quasi-isomorphism on diagrams of complexes, without requiring the cellular
replacement itself to commute strictly with colimits.
-/

public section

noncomputable section

open CategoryTheory Limits Submodule

universe w v u z

variable {R : Type u} [CommRing R] {J : Type w} [Category.{v} J]

namespace ModuleCat

variable (f : R)

/-- Projection onto the quotient by elements killed by `f`. -/
def quotientTorsionByπ : 𝟭 (ModuleCat.{u} R) ⟶ quotientTorsionBy f where
  app X := ofHom (torsionBy R X f).mkQ
  naturality _ _ _ := rfl

instance (X : ModuleCat.{u} R) : Epi ((quotientTorsionByπ f).app X) :=
  (epi_iff_surjective _).mpr (mkQ_surjective (torsionBy R X f))

/-- Multiplication by `f` identifies the quotient with a submodule. -/
def quotientTorsionByι : quotientTorsionBy f ⟶ 𝟭 (ModuleCat.{u} R) where
  app X := ofHom ((torsionBy R X f).liftQ (f • (LinearMap.id : X →ₗ[R] X))
    (fun x hx ↦ (mem_torsionBy_iff _ _).mp hx))
  naturality X Y φ := by
    refine ConcreteCategory.ext_apply fun x ↦ ?_
    obtain ⟨x, rfl⟩ := mkQ_surjective (torsionBy R X f) x
    exact (map_smul φ.hom f x).symm

instance (X : ModuleCat.{u} R) : Mono ((quotientTorsionByι f).app X) := by
  rw [mono_iff_injective]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x, rfl⟩ := mkQ_surjective (torsionBy R X f) x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_torsionBy_iff _ _).mpr hx)

variable [HasColimitsOfShape J (ModuleCat.{u} R)] [HasExactColimitsOfShape J (ModuleCat.{u} R)]

instance : PreservesColimitsOfShape J (quotientTorsionBy f) where
  preservesColimit {F} := by
    let α : F ⋙ quotientTorsionBy f ⟶ F :=
      Functor.whiskerLeft F (quotientTorsionByι f)
    have : ∀ j, Mono (α.app j) := fun j ↦
      inferInstanceAs (Mono ((quotientTorsionByι f).app (F.obj j)))
    have : Mono α := NatTrans.mono_of_mono_app α
    have : Mono (colimit.post F (quotientTorsionBy f)) := by
      refine mono_of_mono_fac (f := (quotientTorsionByι f).app (colimit F))
        (h := colim.map α) ?_
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_post_assoc, colimit.ι_map, NatTrans.naturality]
      rfl
    let β : F ⟶ F ⋙ quotientTorsionBy f :=
      Functor.whiskerLeft F (quotientTorsionByπ f)
    have : Epi (colimit.post F (quotientTorsionBy f)) := by
      refine epi_of_epi_fac (f := colim.map β) (h := (quotientTorsionByπ f).app (colimit F)) ?_
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_map_assoc, colimit.ι_post]
      exact ((quotientTorsionByπ f).naturality (colimit.ι F j)).symm
    have := Balanced.isIso_of_mono_of_epi (colimit.post F (quotientTorsionBy f))
    exact preservesColimit_of_isIso_post _ _

end ModuleCat

private lemma isIso_map_colimitPost {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : J ⥤ C) (G : C ⥤ D) (H : D ⥤ E) [HasColimit F] [HasColimit (F ⋙ G)]
    [PreservesColimit (F ⋙ G) H] [PreservesColimit F (G ⋙ H)] :
    IsIso (H.map (colimit.post F G)) := by
  have h : (preservesColimitIso H (F ⋙ G)).inv ≫ H.map (colimit.post F G) =
      colimit.post F (G ⋙ H) := by
    apply colimit.hom_ext
    intro j
    rw [ι_preservesColimitIso_inv_assoc, ← Functor.map_comp, colimit.ι_post]
    exact (colimit.ι_post F (G ⋙ H) j).symm
  have : IsIso ((preservesColimitIso H (F ⋙ G)).inv ≫ H.map (colimit.post F G)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (preservesColimitIso H (F ⋙ G)).inv (H.map (colimit.post F G))

namespace CochainComplex

variable {f : R} (hf : IsRegular f)
  [HasColimitsOfShape J (ModuleCat.{u} R)] [HasExactColimitsOfShape J (ModuleCat.{u} R)]

instance (q : ℤ) : PreservesColimitsOfShape J
    (resolvedPrincipalDecalage hf ⋙ HomologicalComplex.homologyFunctor _ _ q) :=
  preservesColimitsOfShape_of_natIso
    (Functor.isoWhiskerRight (DerivedCategory.cellularResolutionHomologyIso R q).symm
      (ModuleCat.quotientTorsionBy f) ≪≫ Functor.associator _ _ _ ≪≫
      DerivedCategory.resolvedPrincipalDecalageHomologyIso hf q)

/-- The canonical comparison from the colimit of resolved décalages to the
resolved décalage of the colimit is a quasi-isomorphism for any exact colimit
shape, in particular for filtered diagrams. -/
instance quasiIso_colimitPost_resolvedPrincipalDecalage
    (F : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso (colimit.post F (resolvedPrincipalDecalage hf)) := by
  constructor
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q
  let G := resolvedPrincipalDecalage hf
  exact isIso_map_colimitPost F G H

end CochainComplex

namespace DerivedCategory

open CochainComplex

variable {f : R} (hf : IsRegular f)
  [HasColimitsOfShape J (ModuleCat.{u} R)] [HasExactColimitsOfShape J (ModuleCat.{u} R)]
  [HasDerivedCategory.{z} (ModuleCat.{u} R)]

/-- Comparison for a diagram of complexes, with the colimit taken before localization. -/
def principalDecalageColimitIso (F : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :
    Q.obj (colimit (F ⋙ resolvedPrincipalDecalage hf)) ≅
      (principalDecalage hf).obj (Q.obj (colimit F)) :=
  asIso (Q.map (colimit.post F (resolvedPrincipalDecalage hf))) ≪≫
    ((principalDecalageResolutionIso hf).app (colimit F)).symm

/-- Décalage preserves colimits of any exact shape for which derived cohomology
commutes with colimits. -/
lemma preservesColimitsOfShape_principalDecalage
    [HasColimitsOfShape J (DerivedCategory (ModuleCat.{u} R))]
    [∀ n : ℤ, PreservesColimitsOfShape J (homologyFunctor (ModuleCat.{u} R) n)] :
    PreservesColimitsOfShape J (principalDecalage hf) where
  preservesColimit {F} := by
    have : IsIso (colimit.post F (principalDecalage hf)) := by
      rw [isIso_iff]
      intro q
      have : PreservesColimitsOfShape J (principalDecalage hf ⋙ homologyFunctor _ q) :=
        preservesColimitsOfShape_of_natIso (principalDecalageHomologyIso hf q)
      exact isIso_map_colimitPost F _ _
    exact preservesColimit_of_isIso_post _ _

end DerivedCategory
