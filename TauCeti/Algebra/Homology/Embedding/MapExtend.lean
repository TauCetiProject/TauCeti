/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Functors commute with the extension of complexes

Let `e : c.Embedding c'` be an embedding of complex shapes and `F : C ⥤ D` a functor between
categories with zero objects which preserves zero morphisms. Extending a complex `K` of shape `c`
along `e` (`HomologicalComplex.extend`) puts zero objects in the degrees outside the image of
`e.f`. Applying `F` degreewise to `K.extend e` therefore gives `F(0)` in those degrees, which is
again a zero object, so the result is isomorphic to the extension of the image of `K` under `F`
(`HomologicalComplex.mapExtendIso`).

This lets statements about complexes indexed by `ℕ`, such as Čech complexes, be transported to
their extensions to `ℤ`, which is the indexing used for bounded complexes, compatibly with
operations applied degreewise such as extension of scalars.

For the same reason, extension commutes with colimits: in a degree `e.f i` the functor
`e.extendFunctor C` is evaluation in degree `i`, and in the other degrees it is zero. So a colimit
of complexes indexed by `ℕ`, such as relative singular chains along a decreasing family of closed
sets, remains a colimit after extension to `ℤ`.

## Main definitions

* `HomologicalComplex.mapExtendIso`: the isomorphism
  `F(K.extend e) ≅ (F K).extend e` of complexes of shape `c'`, natural in `K`
  (`HomologicalComplex.mapExtendIso_hom_naturality`) and in `F`
  (`HomologicalComplex.mapExtendIso_hom_natTrans`), with components given by
  `HomologicalComplex.mapExtendIso_hom_f` and `HomologicalComplex.mapExtendIso_inv_f`.

## Main results

* An instance saying that `e.extendFunctor C` preserves colimits of every shape that `C` has.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (K : HomologicalComplex C c) (e : c.Embedding c')

namespace extend

/-- The canonical isomorphism `F (X K i) ≅ X (F K) i` between the terms of the extension of `K`,
mapped by `F`, and those of the extension of the image of `K` under `F`. -/
def mapXIso (i : Option ι) :
    F.obj (X K i) ≅ X ((F.mapHomologicalComplex c).obj K) i :=
  match i with
  | some _ => Iso.refl _
  | none => IsZero.iso (F.map_isZero (isZero_X _ rfl)) (isZero_X _ rfl)

/-- On a term `X K (some a)`, `mapXIso` is the identity of `F (K.X a)`, up to the identifications
`HomologicalComplex.extend.XIso`. -/
lemma mapXIso_hom_of_eq_some {i : Option ι} {a : ι} (hi : i = some a) :
    (mapXIso F K i).hom =
      F.map (XIso K hi).hom ≫ (XIso ((F.mapHomologicalComplex c).obj K) hi).inv := by
  subst hi
  rw [XIso, XIso, eqToIso.hom, eqToIso.inv, eqToHom_map, eqToHom_trans]
  -- both sides are identities, of objects which agree up to unfolding the match defining `X`
  exact (eqToHom_refl _ _).symm

@[reassoc]
lemma mapXIso_hom_d (i j : Option ι) :
    (mapXIso F K i).hom ≫ d ((F.mapHomologicalComplex c).obj K) i j =
      F.map (d K i j) ≫ (mapXIso F K j).hom :=
  match i, j with
  | none, _ => by simp only [d_none_eq_zero, comp_zero, Functor.map_zero, zero_comp]
  -- `mapXIso` is `Iso.refl` on `some _`, and `d` of either extension at `some _, some _` is the
  -- differential of the complex, so both sides are `F.map (K.d _ _)` up to identities
  | some _, some _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | some _, none => by simp only [d_none_eq_zero', comp_zero, Functor.map_zero, zero_comp]

end extend

/-- **Functors commute with extension of complexes.** For a functor `F` preserving zero
morphisms between categories with zero objects, applying `F` degreewise to the extension
`K.extend e` gives the extension of the image of `K` under `F`. -/
def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i' ↦ extend.mapXIso F K (e.r i'))
    fun i' j' _ ↦ extend.mapXIso_hom_d F K (e.r i') (e.r j')

/-- In a degree `e.f j`, the component of `mapExtendIso` is the identity of `F (K.X j)`, up to the
identifications `HomologicalComplex.extendXIso` of the terms of both extensions. -/
lemma mapExtendIso_hom_f {j : ι} {j' : ι'} (h : e.f j = j') :
    (mapExtendIso F K e).hom.f j' =
      F.map (K.extendXIso e h).hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  subst h
  exact extend.mapXIso_hom_of_eq_some F K (e.r_f j)

/-- In a degree `e.f j`, the component of the inverse of `mapExtendIso` is the identity of
`F (K.X j)`, up to the identifications `HomologicalComplex.extendXIso` of the terms of both
extensions. -/
lemma mapExtendIso_inv_f {j : ι} {j' : ι'} (h : e.f j = j') :
    (mapExtendIso F K e).inv.f j' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom ≫
        F.map (K.extendXIso e h).inv := by
  rw [← cancel_epi ((mapExtendIso F K e).hom.f j'), ← comp_f, Iso.hom_inv_id, id_f,
    mapExtendIso_hom_f F K e h]
  simp [← F.map_comp]

variable {K} {L : HomologicalComplex C c}

/-- The isomorphism `mapExtendIso` is natural in the complex: for a chain map `φ : K ⟶ L`, applying
`F` to the extension of `φ` corresponds to extending the image of `φ` under `F`. -/
@[reassoc]
lemma mapExtendIso_hom_naturality (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, extendMap_f _ e hi,
      mapExtendIso_hom_f F _ e hi, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc,
      Iso.inv_hom_id_assoc]
  · exact (((F.mapHomologicalComplex c).obj L).isZero_extend_X e i'
      fun i hi ↦ hi' ⟨i, hi⟩).eq_of_tgt _ _

/-- Let `φ : F K ⟶ L` be a chain map, and let `β : K_a ⟶ K_b` and `γ : L_a ⟶ L_b` be morphisms, of
any degree, which `φ` intertwines. Then the comparison
`F (K.extend e) ⟶ (F K).extend e ⟶ L.extend e` intertwines `β` and `γ`, read on the terms of the
extensions. -/
lemma mapExtendIso_hom_comp_extendMap_f_comp {L : HomologicalComplex D c}
    (φ : (F.mapHomologicalComplex c).obj K ⟶ L) {a b : ι} {a' b' : ι'} (ha : e.f a = a')
    (hb : e.f b = b') {β : K.X a ⟶ K.X b} {γ : L.X a ⟶ L.X b}
    (comm : φ.f a ≫ γ = F.map β ≫ φ.f b) :
    ((mapExtendIso F K e).hom ≫ extendMap φ e).f a' ≫
        (L.extendXIso e ha).hom ≫ γ ≫ (L.extendXIso e hb).inv =
      F.map ((K.extendXIso e ha).hom ≫ β ≫ (K.extendXIso e hb).inv) ≫
        ((mapExtendIso F K e).hom ≫ extendMap φ e).f b' := by
  simp only [comp_f, mapExtendIso_hom_f F K e ha, mapExtendIso_hom_f F K e hb,
    extendMap_f φ e ha, extendMap_f φ e hb, Category.assoc, Iso.inv_hom_id_assoc, F.map_comp,
    Iso.inv_hom_id_map_assoc, reassoc_of% comm]

variable (K) {G : C ⥤ D} [G.PreservesZeroMorphisms]

/-- The isomorphism `mapExtendIso` is natural in the functor: for a natural transformation
`τ : F ⟶ G`, applying `τ` degreewise to `K.extend e` corresponds to extending the morphism
`F K ⟶ G K` that `τ` induces. -/
@[reassoc]
lemma mapExtendIso_hom_natTrans (τ : F ⟶ G) :
    (NatTrans.mapHomologicalComplex τ c').app (K.extend e) ≫ (mapExtendIso G K e).hom =
      (mapExtendIso F K e).hom ≫ extendMap ((NatTrans.mapHomologicalComplex τ c).app K) e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp only [comp_f, NatTrans.mapHomologicalComplex_app_f, extendMap_f _ e hi,
      mapExtendIso_hom_f F _ e hi, mapExtendIso_hom_f G _ e hi, Category.assoc,
      Iso.inv_hom_id_assoc, NatTrans.naturality_assoc]
  · exact (((G.mapHomologicalComplex c).obj K).isZero_extend_X e i'
      fun i hi ↦ hi' ⟨i, hi⟩).eq_of_tgt _ _

end HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {J : Type*} [Category* J] [HasColimitsOfShape J C]

/-- Extension by zero along an embedding of complex shapes preserves colimits: in a degree `e.f i`
it is evaluation in degree `i`, and in the other degrees it is zero. -/
instance : PreservesColimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesColimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesColimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' fun i h ↦ hi' ⟨i, h⟩) _

end ComplexShape.Embedding
