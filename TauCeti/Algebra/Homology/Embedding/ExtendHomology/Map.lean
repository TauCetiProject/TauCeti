/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Homology of the image of an extended complex under a functor

Let `e : c.Embedding c'` be an embedding of complex shapes, `K` a complex of shape `c` and `F` a
functor which preserves zero morphisms. The homology of `F(K.extend e)` in a degree `e.f j` is the
homology of `F(K)` in degree `j` (`HomologicalComplex.mapExtendHomologyIso`), naturally in `F` and
in `K`: `F` commutes with the extension (`HomologicalComplex.mapExtendIso`), and the extension by
zero does not change the homology in degrees in the image of `e`
(`HomologicalComplex.extendHomologyIso`).

For `K` a projective resolution and `e` the embedding of `ℕ` in `ℤ` as nonpositive degrees, this
compares the left derived functors of `F` with complexes indexed by `ℤ`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c) (e : c.Embedding c')
  {j : ι} {j' : ι'} (hj' : e.f j = j')

/-- In a degree `j'` of the image of `e`, the homology of `F` applied to the extension of `K` along
`e` is the homology of `F` applied to `K` in the corresponding degree `j`. -/
def mapExtendHomologyIso :
    ((F.mapHomologicalComplex c').obj (K.extend e)).homology j' ≅
      ((F.mapHomologicalComplex c).obj K).homology j :=
  homologyMapIso (mapExtendIso F K e) j' ≪≫ extendHomologyIso _ e hj'

/-- The isomorphism `mapExtendHomologyIso` commutes `F` with the extension, and then computes the
homology of an extension. -/
lemma mapExtendHomologyIso_hom :
    (mapExtendHomologyIso F K e hj').hom =
      homologyMap (mapExtendIso F K e).hom j' ≫ (extendHomologyIso _ e hj').hom :=
  (rfl)

variable {K} in
/-- The isomorphism `mapExtendHomologyIso` is natural in the complex. -/
@[reassoc]
lemma mapExtendHomologyIso_hom_naturality {L : HomologicalComplex C c} (φ : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex c').map (extendMap φ e)) j' ≫
        (mapExtendHomologyIso F L e hj').hom =
      (mapExtendHomologyIso F K e hj').hom ≫
        homologyMap ((F.mapHomologicalComplex c).map φ) j := by
  rw [mapExtendHomologyIso_hom, mapExtendHomologyIso_hom, ← homologyMap_comp_assoc,
    mapExtendIso_hom_naturality, homologyMap_comp_assoc, extendHomologyIso_hom_naturality,
    Category.assoc]

variable {F} in
/-- The isomorphism `mapExtendHomologyIso` is natural in the functor. -/
@[reassoc]
lemma mapExtendHomologyIso_hom_natTrans {G : C ⥤ D} [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c').app (K.extend e)) j' ≫
        (mapExtendHomologyIso G K e hj').hom =
      (mapExtendHomologyIso F K e hj').hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) j := by
  rw [mapExtendHomologyIso_hom, mapExtendHomologyIso_hom, ← homologyMap_comp_assoc,
    mapExtendIso_hom_natTrans, homologyMap_comp_assoc, extendHomologyIso_hom_naturality,
    Category.assoc]

end HomologicalComplex
