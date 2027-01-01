/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.InvolutionOver
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.CategoryTheory.InvolutiveDual.Sesquilinear

/-!
# Hermitian bundles

Let `w : Z ⟶ X` be a morphism of schemes and `σ` an involution of `Z` over `X`, and let `L` be a
line bundle on `X`. A _hermitian bundle_ of rank `n` on `Z` with values in `L` is a vector bundle
`E` of rank `n` with an isomorphism `h : E ≅ σ^*(E^∨) ⊗ w^* L` that is its own `σ`-conjugate
transpose, `h = (σ^* h)^∨ ⊗ w^* L`. In the applications `X` is a curve, `ν : X' ⟶ X` an étale double
cover with its involution and `Z = S × X'`. Hermitian bundles on `Z` and their isometries are then
the `S`-points of the stack of hermitian bundles with values in the fixed line bundle `L`, which is
the stack of bundles for a unitary group.

We take the form to be an isomorphism `E ≅ 𝓗om(σ^* E, w^* L)`, so that hermitian bundles are the
hermitian spaces (`TauCeti.SesquilinearDuality.HermitianSpace`) of a sesquilinear duality on vector
bundles. The isomorphism `TauCeti.AlgebraicGeometry.HermitianBundle.formIso` with values in
`(σ^* E)^∨ ⊗ w^* L` is the one above. The value `L` may be any vector bundle here, since neither the
definition nor pullback uses that its rank is one.

Hermitian bundles pull back along morphisms over `X` that commute with the involutions. This covers
both base change in `S` and the Frobenius twist.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvolutionOver.duality`: the sesquilinear duality
  `E ↦ 𝓗om(σ^* E, w^* L)`;
* `TauCeti.AlgebraicGeometry.HermitianBundle`: hermitian bundles of rank `n`, with the
  form-preserving morphisms, and `TauCeti.AlgebraicGeometry.HermitianBundle.mk` from a form with an
  invariant pairing;
* `TauCeti.AlgebraicGeometry.HermitianBundle.homMk` and
  `TauCeti.AlgebraicGeometry.HermitianBundle.isoMk`: morphisms and isometries from maps of the
  vector bundles that preserve the pairings;
* `TauCeti.AlgebraicGeometry.HermitianBundle.pullback`: pullback along equivariant morphisms, with
  its compatibilities `TauCeti.AlgebraicGeometry.HermitianBundle.pullbackIsoIdOfEq` with the
  identity and `TauCeti.AlgebraicGeometry.HermitianBundle.pullbackCompIsoOfEq` with composition;
* `TauCeti.AlgebraicGeometry.HermitianBundle.frobeniusTwist`: the Frobenius twist of a hermitian
  bundle on `S × X'` over a finite field. By
  `TauCeti.AlgebraicGeometry.HermitianBundle.pullbackSndTwistIso` bundles pulled back from `X'` are
  isometric to their twist.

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

/-- A morphism of hermitian bundles is determined by that of the vector bundles. -/
instance : (toFixedRank σ L n).Faithful :=
  have : (toFixedRank σ L n ⋙ ObjectProperty.ι _).Faithful :=
    inferInstanceAs (ObjectProperty.ι _ ⋙ SymmetricSpace.forget _ _).Faithful
  Functor.Faithful.of_comp _ (ObjectProperty.ι _)

/-- A morphism of hermitian bundles is an isomorphism if it is one of vector bundles. -/
instance : (toFixedRank σ L n).ReflectsIsomorphisms :=
  have : (toFixedRank σ L n ⋙ ObjectProperty.ι _).ReflectsIsomorphisms :=
    inferInstanceAs (ObjectProperty.ι _ ⋙ SymmetricSpace.forget _ _).ReflectsIsomorphisms
  reflectsIsomorphisms_of_comp _ (ObjectProperty.ι _)

variable {σ σ' σ'' L n}

/-- The hermitian bundle of a vector bundle `E` of rank `n` and an isomorphism
`E ≅ 𝓗om(σ^* E, w^* L)` whose pairing is invariant under the exchange of the arguments. -/
@[expose, simps]
def mk (E : FixedRank Z n) (form : E.obj ≅ (σ.duality L).dual.obj (Opposite.op E.obj))
    (h : (σ.duality L).flip (SesquilinearDuality.pairing form.hom) =
      SesquilinearDuality.pairing form.hom) : HermitianBundle σ L n where
  obj :=
    { carrier := E.obj
      form := form
      app_comp_map_form := ((σ.duality L).doubleDual_app_comp_map_eq_iff _ _).mpr h }
  property := E.property

/-- Two morphisms of hermitian bundles are equal if they agree on the vector bundles. -/
@[ext]
theorem hom_ext {E F : HermitianBundle σ L n} {φ ψ : E ⟶ F} (h : φ.hom.hom = ψ.hom.hom) : φ = ψ :=
  ObjectProperty.hom_ext _ (SymmetricSpace.hom_ext h)

/-- Morphisms of hermitian bundles preserve the pairings. -/
@[reassoc]
theorem conj_map_tensorHom_comp_pairing {E F : HermitianBundle σ L n} (φ : E ⟶ F) :
    ((σ.duality L).conj.map φ.hom.hom ⊗ₘ φ.hom.hom) ≫
        SesquilinearDuality.pairing F.obj.form.hom =
      SesquilinearDuality.pairing E.obj.form.hom :=
  (SesquilinearDuality.HermitianSpace.comp_form_comp_map_eq_iff _).mp φ.hom.hom_comp_form_comp_map

/-- The morphism of hermitian bundles given by a morphism of vector bundles that preserves the
pairings. -/
def homMk {E F : HermitianBundle σ L n} (f : E.obj.carrier ⟶ F.obj.carrier)
    (hf : ((σ.duality L).conj.map f ⊗ₘ f) ≫ SesquilinearDuality.pairing F.obj.form.hom =
      SesquilinearDuality.pairing E.obj.form.hom) : E ⟶ F :=
  ObjectProperty.homMk <| SymmetricSpace.homMk f <|
    (SesquilinearDuality.HermitianSpace.comp_form_comp_map_eq_iff f).mpr hf

/-- The morphism of vector bundles underlying `homMk` is the given one. -/
@[simp]
theorem homMk_hom_hom {E F : HermitianBundle σ L n} (f : E.obj.carrier ⟶ F.obj.carrier) (hf) :
    (homMk f hf).hom.hom = f := (rfl)

/-- The isometry of hermitian bundles given by an isomorphism of vector bundles that preserves the
pairings. -/
def isoMk {E F : HermitianBundle σ L n} (e : E.obj.carrier ≅ F.obj.carrier)
    (he : ((σ.duality L).conj.map e.hom ⊗ₘ e.hom) ≫ SesquilinearDuality.pairing F.obj.form.hom =
      SesquilinearDuality.pairing E.obj.form.hom) : E ≅ F :=
  ObjectProperty.isoMk _ <| SymmetricSpace.isoMk e <|
    (SesquilinearDuality.HermitianSpace.comp_form_comp_map_eq_iff e.hom).mpr he

/-- The morphism of vector bundles underlying `isoMk` is the given one. -/
@[simp]
theorem isoMk_hom_hom_hom {E F : HermitianBundle σ L n} (e : E.obj.carrier ≅ F.obj.carrier) (he) :
    (isoMk e he).hom.hom.hom = e.hom := (rfl)

/-- The morphism of vector bundles underlying the inverse of `isoMk` is the inverse of the given
one. -/
@[simp]
theorem isoMk_inv_hom_hom {E F : HermitianBundle σ L n} (e : E.obj.carrier ≅ F.obj.carrier) (he) :
    (isoMk e he).inv.hom.hom = e.inv := (rfl)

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
    -- The vector bundle of the image is `g^* E` by definition.
    fun E ↦ ((FixedRank.pullback g).obj ((toFixedRank σ L n).obj E)).property

/-- The pairing of the pullback of a hermitian bundle `E` along `g` is the pullback of the pairing
of `E`. -/
theorem pairing_pullback_obj_form (g : Y ⟶ Z) (hg : g ≫ w = w') (h : σ'.hom ≫ g = g ≫ σ.hom)
    (E : HermitianBundle σ L n) :
    SesquilinearDuality.pairing ((pullback g hg h).obj E).obj.form.hom =
      (InvolutionOver.pullbackStructure hg h L).mapPairing
        (SesquilinearDuality.pairing E.obj.form.hom) :=
  (InvolutionOver.pullbackStructure hg h L).pairing_mapHermitianSpace_obj_form E.obj

/-- Pulling back hermitian bundles along a morphism equal to the identity is the identity: the
comparison `g^* E ≅ E` preserves the forms. -/
def pullbackIsoIdOfEq {g : Z ⟶ Z} (hid : g = 𝟙 Z) (hg : g ≫ w = w)
    (h : σ.hom ≫ g = g ≫ σ.hom) : pullback (L := L) (n := n) g hg h ≅ 𝟭 (HermitianBundle σ L n) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (((InvolutionOver.pullbackStructure hg h L).mapHermitianSpaceIsoId
        (FiniteLocallyFreeSheaf.pullbackIsoIdOfEq hid)
        (fun E ↦ pullbackCompIsoOfCommSq_hom_app_of_eq_id hid hid ⟨h⟩ E)
        (pullbackIsoIdOfEq_hom_app_pullback_obj hid hg L)).app E.obj))
    -- Morphisms of hermitian bundles are determined by those of the underlying vector bundles.
    fun φ ↦ hom_ext ((FiniteLocallyFreeSheaf.pullbackIsoIdOfEq hid).hom.naturality φ.hom.hom)

/-- On the underlying vector bundles, `pullbackIsoIdOfEq` is the comparison of the pullback with the
identity. -/
@[simp]
theorem pullbackIsoIdOfEq_hom_app_hom_hom {g : Z ⟶ Z} (hid : g = 𝟙 Z) (hg : g ≫ w = w)
    (h : σ.hom ≫ g = g ≫ σ.hom) (E : HermitianBundle σ L n) :
    ((pullbackIsoIdOfEq hid hg h).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackIsoIdOfEq hid).hom.app E.obj.carrier :=
  (rfl)

/-- On the underlying vector bundles, the inverse of `pullbackIsoIdOfEq` is the inverse comparison
of the pullback with the identity. -/
@[simp]
theorem pullbackIsoIdOfEq_inv_app_hom_hom {g : Z ⟶ Z} (hid : g = 𝟙 Z) (hg : g ≫ w = w)
    (h : σ.hom ≫ g = g ≫ σ.hom) (E : HermitianBundle σ L n) :
    ((pullbackIsoIdOfEq hid hg h).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackIsoIdOfEq hid).inv.app E.obj.carrier :=
  (rfl)

/-- Pulling back hermitian bundles twice is pulling back along the composite: the comparison
`f^* g^* E ≅ (g ∘ f)^* E` preserves the forms. -/
def pullbackCompIsoOfEq {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z} (hfg : f ≫ g = k) (hf : f ≫ w' = w'')
    (hg : g ≫ w = w') (hk : k ≫ w = w'') (h : σ''.hom ≫ f = f ≫ σ'.hom)
    (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom) :
    pullback (L := L) (n := n) g hg h' ⋙ pullback f hf h ≅ pullback k hk h'' :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (((InvolutionOver.pullbackStructure hg h' L).mapHermitianSpaceCompIso
        (InvolutionOver.pullbackStructure hf h L) (InvolutionOver.pullbackStructure hk h'' L)
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hfg)
        (fun E ↦ pullbackCompIsoOfCommSq_hom_app_of_comp_eq hfg hfg ⟨h⟩ ⟨h'⟩ ⟨h''⟩ E)
        (pullback_map_pullbackCompIsoOfEq_hom_app_comp_pullbackCompIsoOfEq_hom_app hfg hg hf hk
          L).symm).app E.obj))
    -- Morphisms of hermitian bundles are determined by those of the underlying vector bundles.
    fun φ ↦ hom_ext ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hfg).hom.naturality φ.hom.hom)

/-- On the underlying vector bundles, `pullbackCompIsoOfEq` is the comparison of the pullbacks. -/
@[simp]
theorem pullbackCompIsoOfEq_hom_app_hom_hom {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z}
    (hfg : f ≫ g = k) (hf : f ≫ w' = w'') (hg : g ≫ w = w') (hk : k ≫ w = w'')
    (h : σ''.hom ≫ f = f ≫ σ'.hom) (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom)
    (E : HermitianBundle σ L n) :
    ((pullbackCompIsoOfEq hfg hf hg hk h h' h'').hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hfg).hom.app E.obj.carrier :=
  (rfl)

/-- On the underlying vector bundles, the inverse of `pullbackCompIsoOfEq` is the inverse comparison
of the pullbacks. -/
@[simp]
theorem pullbackCompIsoOfEq_inv_app_hom_hom {f : W ⟶ Y} {g : Y ⟶ Z} {k : W ⟶ Z}
    (hfg : f ≫ g = k) (hf : f ≫ w' = w'') (hg : g ≫ w = w') (hk : k ≫ w = w'')
    (h : σ''.hom ≫ f = f ≫ σ'.hom) (h' : σ'.hom ≫ g = g ≫ σ.hom) (h'' : σ''.hom ≫ k = k ≫ σ.hom)
    (E : HermitianBundle σ L n) :
    ((pullbackCompIsoOfEq hfg hf hg hk h h' h'').inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hfg).inv.app E.obj.carrier :=
  (rfl)

/-! ### The Frobenius twist -/

section FrobeniusTwist

open Scheme (partialFrobenius partialFrobenius_fst partialFrobenius_fst_assoc
  partialFrobenius_comp_mapSnd)

variable {k : Type u} [Field k] {X X' : Scheme.{u}} {ν : X' ⟶ X} {σ : InvolutionOver ν}
  {f : X ⟶ Spec (.of k)} {L : FiniteLocallyFreeSheaf X} {n : ℕ} {S : Over (Spec (.of k))}
  {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ} {ha : Nat.card k = p ^ a}

/-- The **Frobenius twist** of hermitian bundles on `S × X'`: the pullback along `Frob_S × id`,
which commutes with the involution `id_S × σ`. -/
@[expose, simps! obj_obj_carrier map_hom_hom]
def frobeniusTwist (ha : Nat.card k = p ^ a) :
    HermitianBundle (σ.baseChange S.hom f) L n ⥤ HermitianBundle (σ.baseChange S.hom f) L n :=
  pullback
    (partialFrobenius (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)
    (partialFrobenius_fst_assoc _ ha _)
    (partialFrobenius_comp_mapSnd ha S.hom σ.hom (σ.hom_comp_assoc f)).symm

/-- The pairing of the Frobenius twist of `E` is the pullback of the pairing of `E` along
`Frob_S × id`. -/
theorem pairing_frobeniusTwist_obj_form (ha : Nat.card k = p ^ a)
    (E : HermitianBundle (σ.baseChange S.hom f) L n) :
    SesquilinearDuality.pairing ((frobeniusTwist ha).obj E).obj.form.hom =
      (InvolutionOver.pullbackStructure
        (partialFrobenius_fst_assoc (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha ν)
        (partialFrobenius_comp_mapSnd ha S.hom σ.hom (σ.hom_comp_assoc f)).symm L).mapPairing
          (SesquilinearDuality.pairing E.obj.form.hom) :=
  pairing_pullback_obj_form _ _ _ E

variable (σ f L n S) in
/-- The pullback of hermitian bundles from `X'` to `S × X'`. -/
abbrev pullbackSnd : HermitianBundle σ L n ⥤ HermitianBundle (σ.baseChange S.hom f) L n :=
  pullback (Limits.pullback.snd S.hom (ν ≫ f)) rfl (by simp)

variable (σ f L n S ha) in
/-- The pullback of a hermitian bundle from `X'` to `S × X'` is isometric to its own Frobenius
twist, since `pr ∘ (Frob_S × id) = pr` for the projection `pr : S × X' ⟶ X'`. -/
def pullbackSndTwistIso :
    pullbackSnd σ f L n S ⋙ frobeniusTwist ha ≅ pullbackSnd σ f L n S :=
  pullbackCompIsoOfEq (partialFrobenius_fst _ ha) _ _ _ _ _ _

/-- On the underlying vector bundles, `pullbackSndTwistIso` is the comparison of the pullbacks. -/
@[simp]
theorem pullbackSndTwistIso_hom_app_hom_hom (E : HermitianBundle σ L n) :
    ((pullbackSndTwistIso σ f L n S ha).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)).hom.app
          E.obj.carrier :=
  pullbackCompIsoOfEq_hom_app_hom_hom _ _ _ _ _ _ _ E

/-- On the underlying vector bundles, the inverse of `pullbackSndTwistIso` is the inverse
comparison of the pullbacks. -/
@[simp]
theorem pullbackSndTwistIso_inv_app_hom_hom (E : HermitianBundle σ L n) :
    ((pullbackSndTwistIso σ f L n S ha).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)).inv.app
          E.obj.carrier :=
  pullbackCompIsoOfEq_inv_app_hom_hom _ _ _ _ _ _ _ E

end FrobeniusTwist

end HermitianBundle

end

end TauCeti.AlgebraicGeometry
