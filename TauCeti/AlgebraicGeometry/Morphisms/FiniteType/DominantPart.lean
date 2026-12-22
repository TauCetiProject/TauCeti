/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.DominantPart
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coreflection into reduced maximally dominating finite-type schemes

Over a locally noetherian base `S`, taking the reduced closure of the generic fibre is
right adjoint to the inclusion of reduced maximally dominating finite-type `S`-schemes.
The counit is the closed immersion into the original scheme. Generic finiteness is not
required, so this coreflection separates removal of vertical components from finiteness.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Proposition 1.2.5, in *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- Reduced maximally dominating finite-type schemes over `S`. Generic finiteness is not
part of this property. -/
def reducedMaximallyDominatingProperty (S : Scheme.{u}) : ObjectProperty S.FiniteType :=
  fun X ↦ IsReduced X.left ∧ X.hom.IsMaximallyDominating

/-- The characteristic conditions for the reduced maximally dominating subcategory. -/
@[simp]
lemma reducedMaximallyDominatingProperty_iff (S : Scheme.{u}) (X : S.FiniteType) :
    S.reducedMaximallyDominatingProperty X ↔ IsReduced X.left ∧ X.hom.IsMaximallyDominating :=
  Iff.rfl

namespace FiniteType

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- The reduced closure of the generic fibre as a reduced maximally dominating finite-type
scheme over the base. -/
noncomputable abbrev dominantPart (X : S.FiniteType) :
    S.reducedMaximallyDominatingProperty.FullSubcategory := by
  have : IsLocallyNoetherian X.left := @LocallyOfFiniteType.isLocallyNoetherian X.left S X.hom _ _
  exact ⟨@FiniteType.mk S X.hom.dominantPart X.hom.dominantPartHom _ _,
    (reducedMaximallyDominatingProperty_iff S _).mpr
      ⟨(inferInstance : IsReduced X.hom.dominantPart),
        @Hom.isMaximallyDominating_dominantPartHom X.left S X.hom _⟩⟩

/-- The closed immersion from the coreflection to the original finite-type scheme. -/
noncomputable def dominantPartι (X : S.FiniteType) : X.dominantPart.obj ⟶ X :=
  MorphismProperty.Over.homMk X.hom.dominantPartι X.hom.dominantPartι_comp

/-- The counit is the inclusion of the reduced closure of the generic fibre. -/
@[simp]
lemma dominantPartι_left (X : S.FiniteType) :
    X.dominantPartι.left = X.hom.dominantPartι := (rfl)

/-- The universal factorization, as an equivalence of morphisms over the base. -/
noncomputable def dominantPartHomEquiv
    (X : S.reducedMaximallyDominatingProperty.FullSubcategory) (Y : S.FiniteType) :
    (X.obj ⟶ Y) ≃ (X ⟶ Y.dominantPart) where
  toFun f := by
    have : IsReduced X.obj.left := X.property.1
    exact ObjectProperty.homMk (MorphismProperty.Over.homMk
      (Y.hom.liftDominantPart f.left (by
        exact (MorphismProperty.Over.w f).symm ▸ X.property.2))
      ((Y.hom.liftDominantPart_hom _ _).trans
        (MorphismProperty.Over.w f)))
  invFun f := f.hom ≫ Y.dominantPartι
  left_inv f := by
    have : IsReduced X.obj.left := X.property.1
    apply MorphismProperty.Over.Hom.ext
    exact Y.hom.liftDominantPart_ι _ _
  right_inv f := by
    have : IsReduced X.obj.left := X.property.1
    apply ObjectProperty.hom_ext
    apply MorphismProperty.Over.Hom.ext
    apply Y.hom.dominantPart_hom_ext
    exact Y.hom.liftDominantPart_ι _ _

/-- The inverse correspondence composes with the inclusion of the dominant part. -/
@[simp]
lemma dominantPartHomEquiv_symm_apply
    (X : S.reducedMaximallyDominatingProperty.FullSubcategory) (Y : S.FiniteType)
    (g : X ⟶ Y.dominantPart) :
    (dominantPartHomEquiv X Y).symm g = g.hom ≫ Y.dominantPartι := (rfl)

/-- The forward correspondence factors the original morphism through the dominant part. -/
@[simp]
lemma dominantPartHomEquiv_apply_ι
    (X : S.reducedMaximallyDominatingProperty.FullSubcategory) (Y : S.FiniteType)
    (f : X.obj ⟶ Y) :
    (dominantPartHomEquiv X Y f).hom ≫ Y.dominantPartι = f :=
  (dominantPartHomEquiv X Y).symm_apply_apply f

private lemma dominantPartHomEquiv_naturality_left
    (X' X : S.reducedMaximallyDominatingProperty.FullSubcategory) (Y : S.FiniteType)
    (f : X' ⟶ X) (g : X.obj ⟶ Y) :
    dominantPartHomEquiv X' Y (f.hom ≫ g) = f ≫ dominantPartHomEquiv X Y g := by
  apply (dominantPartHomEquiv X' Y).symm.injective
  simp only [dominantPartHomEquiv_symm_apply, dominantPartHomEquiv_apply_ι,
    ObjectProperty.FullSubcategory.comp_hom]
  exact ((Category.assoc f.hom (dominantPartHomEquiv X Y g).hom Y.dominantPartι).trans
    (congrArg (f.hom ≫ ·) (dominantPartHomEquiv_apply_ι X Y g))).symm

/-- The coreflection of finite-type schemes into reduced maximally dominating schemes. -/
-- The object map must compute to type morphism equations with the geometric inclusion.
@[expose, implicit_reducible]
noncomputable def dominantPartFunctor (S : Scheme.{u}) [IsLocallyNoetherian S] :
    S.FiniteType ⥤ S.reducedMaximallyDominatingProperty.FullSubcategory :=
  Adjunction.rightAdjointOfEquiv (F := S.reducedMaximallyDominatingProperty.ι)
    (fun X Y ↦ dominantPartHomEquiv X Y) (by exact dominantPartHomEquiv_naturality_left)

/-- On objects, the coreflection is the reduced closure of the generic fibre. -/
@[simp]
lemma dominantPartFunctor_obj (X : S.FiniteType) :
    (dominantPartFunctor S).obj X = X.dominantPart := (rfl)

/-- The coreflection sends a morphism to its unique factorization through the dominant part. -/
@[reassoc (attr := simp)]
lemma dominantPartFunctor_map_ι {X Y : S.FiniteType} (f : X ⟶ Y) :
    ((dominantPartFunctor S).map f).hom ≫ Y.dominantPartι = X.dominantPartι ≫ f := by
  dsimp only [dominantPartFunctor, Adjunction.rightAdjointOfEquiv]
  rw [dominantPartHomEquiv_apply_ι, dominantPartHomEquiv_symm_apply]
  simp

/-- The inclusion of reduced maximally dominating finite-type schemes has right adjoint
provided by the reduced closure of the generic fibre. -/
noncomputable def dominantPartAdjunction (S : Scheme.{u}) [IsLocallyNoetherian S] :
    S.reducedMaximallyDominatingProperty.ι ⊣ dominantPartFunctor S :=
  Adjunction.adjunctionOfEquivRight (F := S.reducedMaximallyDominatingProperty.ι)
    (fun X Y ↦ dominantPartHomEquiv X Y) dominantPartHomEquiv_naturality_left

/-- The adjunction counit is the geometric inclusion of the reduced generic-fibre closure. -/
@[simp]
lemma dominantPartAdjunction_counit_app (X : S.FiniteType) :
    (dominantPartAdjunction S).counit.app X = X.dominantPartι := by
  calc
    (dominantPartAdjunction S).counit.app X =
        (dominantPartHomEquiv X.dominantPart X).symm (𝟙 _) := (rfl)
    _ = X.dominantPartι := by
      rw [dominantPartHomEquiv_symm_apply]
      simp

end FiniteType

end AlgebraicGeometry.Scheme
