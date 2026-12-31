/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Functors applied to complexes extended by zero

Let `e : c.Embedding c'` be an embedding of complex shapes and `F : C ⥤ D` a functor preserving
zero morphisms between categories with zero objects. Applying `F` termwise to the extension
`K.extend e` of a complex `K` gives the extension of `F(K)`: in the degrees of the image of `e`
both complexes have the terms of `F(K)`, and in the other degrees both are zero. This is
`CategoryTheory.Functor.mapHomologicalComplexExtendIso`, a natural isomorphism
`e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅ F.mapHomologicalComplex c ⋙ e.extendFunctor D`
whose components are the isomorphisms `HomologicalComplex.mapExtendIso`.
For an additive functor it descends to homotopy categories
(`CategoryTheory.Functor.mapHomotopyCategoryExtendIso`).

For instance, an injective resolution indexed by `ℕ` becomes a complex indexed by `ℤ` by
extension along `ComplexShape.embeddingUpNat`, and these isomorphisms say that applying a functor
commutes with this reindexing.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D]

section ZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (e : c.Embedding c')

/-- Applying `F` to extensions of complexes gives the extensions of `F` applied to them,
naturally. Its components are `HomologicalComplex.mapExtendIso`. -/
def mapHomologicalComplexExtendIso :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.mapExtendIso F K e)
    (fun φ ↦ HomologicalComplex.mapExtendIso_hom_naturality F e φ)

@[simp]
lemma mapHomologicalComplexExtendIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexExtendIso e).hom.app K = (HomologicalComplex.mapExtendIso F K e).hom :=
  (rfl)

end ZeroMorphisms

variable [Preadditive C] [HasZeroObject C] [Preadditive D] [HasZeroObject D] (F : C ⥤ D)
  [F.Additive] (e : c.Embedding c') [e.IsRelIff]

/-- Applying an additive functor `F` commutes with extension along `e` on homotopy
categories. -/
def mapHomotopyCategoryExtendIso :
    e.extendHomotopyFunctor C ⋙ F.mapHomotopyCategory c' ≅
      F.mapHomotopyCategory c ⋙ e.extendHomotopyFunctor D :=
  Quotient.natIsoLift _
    (isoWhiskerRight (F.mapHomologicalComplexExtendIso e) (HomotopyCategory.quotient D c'))

@[simp]
lemma mapHomotopyCategoryExtendIso_hom_app_quotient_obj (K : HomologicalComplex C c) :
    (F.mapHomotopyCategoryExtendIso e).hom.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient D c').map (HomologicalComplex.mapExtendIso F K e).hom :=
  (rfl)

/-- The isomorphism `mapHomotopyCategoryExtendIso` is natural in the functor: applying the
transformation induced by `τ : F ⟶ G` to the extension of `K` corresponds to extending the morphism
that `τ` induces on `K`. -/
@[reassoc]
lemma mapHomotopyCategoryExtendIso_hom_app_naturality_functor {F G : C ⥤ D} [F.Additive]
    [G.Additive] (τ : F ⟶ G) (K : HomotopyCategory C c) :
    (NatTrans.mapHomotopyCategory τ c').app ((e.extendHomotopyFunctor C).obj K) ≫
        (G.mapHomotopyCategoryExtendIso e).hom.app K =
      (F.mapHomotopyCategoryExtendIso e).hom.app K ≫
        (e.extendHomotopyFunctor D).map ((NatTrans.mapHomotopyCategory τ c).app K) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [mapHomotopyCategoryExtendIso_hom_app_quotient_obj,
    mapHomotopyCategoryExtendIso_hom_app_quotient_obj]
  -- on the class of `K`, the remaining maps are by definition the classes of the maps of complexes
  -- in `HomologicalComplex.mapExtendIso_hom_natTrans`
  exact ((HomotopyCategory.quotient D c').map_comp _ _).symm.trans
    ((congrArg _ (HomologicalComplex.mapExtendIso_hom_natTrans F K e τ)).trans
      ((HomotopyCategory.quotient D c').map_comp _ _))

end CategoryTheory.Functor
