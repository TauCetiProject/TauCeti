/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.CategoryTheory.InvolutiveDual.Sesquilinear
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Hermitian bundles

Let `w : Z ⟶ X` be a morphism of schemes and `σ` an involution of `Z` over `X`, and let `L` be a
line bundle on `X`. A _hermitian bundle_ of rank `n` on `Z` with values in `L` is a vector bundle
`E` of rank `n` with an isomorphism `h : E ≅ σ^*(E^∨) ⊗ w^* L` that is its own `σ`-conjugate
transpose, `h = (σ^* h)^∨ ⊗ w^* L`. In the applications `X` is a curve, `ν : X' ⟶ X` a double cover
with its involution, `Z = S × X'`, and hermitian bundles on `Z` are the `S`-points of the stack of
bundles for a unitary (similitude) group.

We take the form to be an isomorphism `E ≅ 𝓗om(σ^* E, w^* L)`, so that hermitian bundles are the
hermitian spaces (`TauCeti.SesquilinearDuality.HermitianSpace`) of a sesquilinear duality on vector
bundles. The isomorphism `TauCeti.AlgebraicGeometry.HermitianBundle.formIso` with values in
`(σ^* E)^∨ ⊗ w^* L` is the one above. The value `L` may be any vector bundle here, since neither the
definition nor pullback uses that its rank is one.

Hermitian bundles pull back along morphisms over `X` that commute with the involutions. This covers
both base change in `S` and the Frobenius twist.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvolutionOver`: involutions of a scheme over a base;
* `TauCeti.AlgebraicGeometry.InvolutionOver.duality`: the sesquilinear duality
  `E ↦ 𝓗om(σ^* E, w^* L)`;
* `TauCeti.AlgebraicGeometry.HermitianBundle`: hermitian bundles of rank `n`, with the
  form-preserving morphisms;
* `TauCeti.AlgebraicGeometry.HermitianBundle.pullback`: pullback along equivariant morphisms, with
  its compatibility `TauCeti.AlgebraicGeometry.HermitianBundle.pullbackCompIso` with composition.

## References

* T. Feng, Z. Yun, W. Zhang, *Higher Siegel–Weil formula for unitary groups: the non-singular
  terms*, Invent. Math. 235 (2024), §6.1, Definition 6.1.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

/-- An involution of a scheme `Z` over `X`: an endomorphism `σ` of `Z` with `σ ∘ σ = id` that
commutes with the structure morphism `w : Z ⟶ X`. -/
@[ext]
structure InvolutionOver {Z X : Scheme.{u}} (w : Z ⟶ X) where
  /-- The underlying endomorphism. -/
  hom : Z ⟶ Z
  hom_comp_hom : hom ≫ hom = 𝟙 Z
  hom_comp : hom ≫ w = w

attribute [reassoc (attr := simp)] InvolutionOver.hom_comp_hom InvolutionOver.hom_comp

noncomputable section

variable {X Y Z W : Scheme.{u}} {w : Z ⟶ X} {w' : Y ⟶ X} {w'' : W ⟶ X}

namespace InvolutionOver

/-- The sesquilinear duality of an involution `σ` of `w : Z ⟶ X` and a vector bundle `L` on `X`.
The involution is `σ^*`, and the forms take their values in `w^* L`. -/
@[expose, simps conj conjConj value valueIso]
def duality (σ : InvolutionOver w) (L : FiniteLocallyFreeSheaf X) :
    SesquilinearDuality (FiniteLocallyFreeSheaf Z) where
  conj := pullback σ.hom
  conjConj := pullbackCompIsoId σ.hom_comp_hom
  isMonoidal := isMonoidal_pullbackCompIsoId_hom _
  map_conjConj := pullback_map_pullbackCompIsoId_hom_app σ.hom_comp_hom σ.hom_comp_hom
  value := (pullback w).obj L
  valueIso := (pullbackCompIsoOfEq σ.hom_comp).app L
  map_valueIso_comp :=
    pullback_map_pullbackCompIsoOfEq_hom_app_comp_of_comp_eq_id σ.hom_comp_hom _ _ L

/-- The involution `id_S × σ` of `S × Z` over `X`, for an involution `σ` of `Z` over `X` and schemes
`S` and `X` over a base. -/
@[expose]
def baseChange {B S : Scheme.{u}} (σ : InvolutionOver w) (s : S ⟶ B) (f : X ⟶ B) :
    InvolutionOver (Limits.pullback.snd s (w ≫ f) ≫ w) where
  hom := Limits.pullback.mapSnd s (w ≫ f) (w ≫ f) σ.hom (σ.hom_comp_assoc f)
  hom_comp_hom := by ext <;> simp
  hom_comp := by simp

/-- The endomorphism underlying `baseChange` is `id_S × σ`. -/
@[simp]
theorem baseChange_hom {B S : Scheme.{u}} (σ : InvolutionOver w) (s : S ⟶ B) (f : X ⟶ B) :
    (σ.baseChange s f).hom =
      Limits.pullback.mapSnd s (w ≫ f) (w ≫ f) σ.hom (σ.hom_comp_assoc f) :=
  (rfl)

/-- Pullback along a morphism over `X` that commutes with the involutions commutes with the
sesquilinear dualities. -/
@[expose, simps]
def pullbackStructure {σ : InvolutionOver w} {σ' : InvolutionOver w'} {g : Y ⟶ Z} (hg : g ≫ w = w')
    (h : σ'.hom ≫ g = g ≫ σ.hom) (L : FiniteLocallyFreeSheaf X) :
    (σ.duality L).EquivariantStructure (σ'.duality L) (pullback g) where
  conjIso := pullbackCompIsoOfCommSq ⟨h⟩
  isMonoidal := isMonoidal_pullbackCompIsoOfCommSq_hom _
  map_conjIso_comp E := by
    -- The statement, with the fields of the dualities replaced by their values.
    have H : (pullback σ'.hom).map ((pullbackCompIsoOfCommSq ⟨h⟩).hom.app E) ≫
        (pullbackCompIsoOfCommSq ⟨h⟩).hom.app ((pullback σ.hom).obj E) ≫
          (pullback g).map ((pullbackCompIsoId σ.hom_comp_hom).hom.app E) =
        (pullbackCompIsoId σ'.hom_comp_hom).hom.app ((pullback g).obj E) := by
      rw [← pullbackCompIsoOfCommSq_hom_app_comp_map_hom_app_comp_pullbackCompIsoId
        ⟨h.symm⟩ ⟨h.symm⟩ σ'.hom_comp_hom, ← pullbackCompIsoOfCommSq_inv_app_eq_flip ⟨h⟩,
        ← pullbackCompIsoOfCommSq_inv_app_eq_flip ⟨h⟩, Iso.hom_inv_id_app_assoc,
        ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
      -- `rw` does not see that the composite functor in the type of the identity is applied.
      exact (congrArg (· ≫ _) ((pullback σ'.hom).map_id _)).trans (Category.id_comp _)
    exact H
  valueIso := (pullbackCompIsoOfEq hg).app L
  conjIso_comp_valueIso :=
    pullbackCompIsoOfCommSq_hom_app_comp_map_pullbackCompIsoOfEq ⟨h⟩ hg σ.hom_comp σ'.hom_comp hg L

end InvolutionOver

variable (σ : InvolutionOver w) (σ' : InvolutionOver w') (σ'' : InvolutionOver w'')
  (L : FiniteLocallyFreeSheaf X) (n : ℕ)

/-- A **hermitian bundle** of rank `n` on `Z` with values in `L`, for an involution `σ` of
`w : Z ⟶ X`: a vector bundle `E` of rank `n` with an isomorphism `E ≅ 𝓗om(σ^* E, w^* L)` that is
its own `σ`-conjugate transpose. Morphisms preserve the forms. -/
abbrev HermitianBundle :=
  ((isConstantRank Z n).inverseImage
    (SymmetricSpace.forget (σ.duality L).dual (σ.duality L).doubleDual)).FullSubcategory

namespace HermitianBundle

/-- The vector bundle of a hermitian bundle. -/
@[expose, simps!]
def toFixedRank : HermitianBundle σ L n ⥤ FixedRank Z n :=
  (isConstantRank Z n).lift (ObjectProperty.ι _ ⋙ SymmetricSpace.forget _ _) fun E ↦ E.property

variable {σ σ' σ'' L n}

/-- The form of a hermitian bundle as an isomorphism `E ≅ (σ^* E)^∨ ⊗ w^* L`. -/
def formIso (E : HermitianBundle σ L n) :
    E.obj.carrier ≅ dual ((pullback σ.hom).obj E.obj.carrier) ⊗ (pullback w).obj L :=
  E.obj.form ≪≫ ((asIso (dualTensorIhom ((pullback σ.hom).obj E.obj.carrier))).app _).symm

/-- Followed by the evaluation isomorphism `(σ^* E)^∨ ⊗ w^* L ≅ 𝓗om(σ^* E, w^* L)`, `formIso` is the
form. -/
@[reassoc]
theorem formIso_hom_comp_dualTensorIhom_app (E : HermitianBundle σ L n) :
    E.formIso.hom ≫ (dualTensorIhom ((FiniteLocallyFreeSheaf.pullback σ.hom).obj
      E.obj.carrier)).app ((FiniteLocallyFreeSheaf.pullback w).obj L) = E.obj.form.hom :=
  -- `w^* L` is the value of `σ.duality L` by definition.
  (Category.assoc _ _ _).trans <| (congrArg (E.obj.form.hom ≫ ·)
    ((asIso (dualTensorIhom ((FiniteLocallyFreeSheaf.pullback σ.hom).obj
      E.obj.carrier))).inv_hom_id_app _)).trans (Category.comp_id _)

/-- Pullback of hermitian bundles along a morphism over `X` that commutes with the involutions. -/
@[expose, simps! obj_obj_carrier map_hom_hom]
def pullback (g : Y ⟶ Z) (hg : g ≫ w = w') (h : σ'.hom ≫ g = g ≫ σ.hom) :
    HermitianBundle σ L n ⥤ HermitianBundle σ' L n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (InvolutionOver.pullbackStructure hg h L).mapHermitianSpace)
    fun E ↦ ((FixedRank.pullback g).obj ((toFixedRank σ L n).obj E)).property

/-- The pairing of the pullback of a hermitian bundle `E` along `g` is the pullback of the pairing
of `E`. -/
theorem pairing_pullback_obj_form (g : Y ⟶ Z) (hg : g ≫ w = w') (h : σ'.hom ≫ g = g ≫ σ.hom)
    (E : HermitianBundle σ L n) :
    SesquilinearDuality.pairing ((pullback g hg h).obj E).obj.form.hom =
      (InvolutionOver.pullbackStructure hg h L).mapPairing
        (SesquilinearDuality.pairing E.obj.form.hom) :=
  (InvolutionOver.pullbackStructure hg h L).pairing_mapHermitianSpace_obj_form E.obj

/-- Pulling back hermitian bundles twice is pulling back along the composite: the comparison
`f^* g^* E ≅ (g ∘ f)^* E` preserves the forms. -/
def pullbackCompIso {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z} (hfg : f ≫ g = k) (hf : f ≫ w' = w'')
    (hg : g ≫ w = w') (hk : k ≫ w = w'') (h : σ''.hom ≫ f = f ≫ σ'.hom)
    (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom) :
    pullback (L := L) (n := n) g hg h' ⋙ pullback f hf h ≅ pullback k hk h'' :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (((InvolutionOver.pullbackStructure hg h' L).mapHermitianSpaceCompIso
        (InvolutionOver.pullbackStructure hf h L) (InvolutionOver.pullbackStructure hk h'' L)
        (pullbackCompIsoOfEq hfg)
        (fun E ↦ pullbackCompIsoOfCommSq_hom_app_of_comp_eq hfg hfg ⟨h⟩ ⟨h'⟩ ⟨h''⟩ E)
        (pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app hfg hg hf hk
          L).symm).app E.obj))
    -- Morphisms of hermitian bundles are determined by those of the underlying vector bundles.
    fun φ ↦ ObjectProperty.hom_ext _ <|
      SymmetricSpace.hom_ext ((pullbackCompIsoOfEq hfg).hom.naturality φ.hom.hom)

/-- On the underlying vector bundles, `pullbackCompIso` is the comparison of the pullbacks. -/
@[simp]
theorem pullbackCompIso_hom_app_hom_hom {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ w' = w'') (hg : g ≫ w = w') (hk : k ≫ w = w'') (h : σ''.hom ≫ f = f ≫ σ'.hom)
    (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom) (E : HermitianBundle σ L n) :
    ((pullbackCompIso hfg hf hg hk h h' h'').hom.app E).hom.hom =
      (pullbackCompIsoOfEq hfg).hom.app E.obj.carrier :=
  (rfl)

/-- On the underlying vector bundles, the inverse of `pullbackCompIso` is the inverse comparison of
the pullbacks. -/
@[simp]
theorem pullbackCompIso_inv_app_hom_hom {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z} (hfg : f ≫ g = k)
    (hf : f ≫ w' = w'') (hg : g ≫ w = w') (hk : k ≫ w = w'') (h : σ''.hom ≫ f = f ≫ σ'.hom)
    (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom) (E : HermitianBundle σ L n) :
    ((pullbackCompIso hfg hf hg hk h h' h'').inv.app E).hom.hom =
      (pullbackCompIsoOfEq hfg).inv.app E.obj.carrier :=
  (rfl)

end HermitianBundle

end

end TauCeti.AlgebraicGeometry
