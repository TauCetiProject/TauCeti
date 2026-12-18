/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.CartierComplement
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.NatTrans

/-!
# Relative difference connections on schemes

Let `X` be a scheme with an endomorphism `σ : X ⟶ X` and an ideal sheaf `I : X.IdealSheafData`
defining a closed subscheme `D = V(I)`. A *relative difference connection* on `(X, σ, D)` consists
of a finite locally free `𝒪_X`-module `E` together with an isomorphism `A : E|_U ≅ (σ^* E)|_U` on
the open complement `U = X ∖ D` (`RelativeDifferenceConnection σ I`). When `D` is an effective
Cartier divisor (in particular, a relative effective Cartier divisor over a base `B`), localizing
at `D` agrees with restricting to `X ∖ D`.

This file constructs:
* the category `RelativeDifferenceConnection σ I` of regular horizontal morphisms, its faithful
  isomorphism-reflecting forgetful functor to `FiniteLocallyFreeSheaf X`, its preadditive
  structure, zero object, and binary biproducts;
* divisor enlargement functors `enlarge : Q_I ⥤ Q_{I'}` for `I' ≤ I` (fully faithful when `I'` is
  effective Cartier) and common-divisor comparisons `enlargeMulLeft`, `enlargeMulRight`;
* equivariant pullback `pullback` along `h : X' ⟶ X` with `h ≫ σ = σ' ≫ h` and base change
  `baseChange` along `S' ⟶ S`;
* invariant pullback connections `ofPullbackInvariant` for `σ ≫ π = π` with section recovery
  `sectionPullbackIso`.
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf
open Scheme.IdealSheafData (compl_support_mono)

universe u

noncomputable section

/-- Relative difference connections on `(X, σ, I)` are the objects of the inserter of
restriction to `U = X ∖ V(I)` and restriction after pullback by `σ` whose structural map is an
isomorphism. The inserter morphisms are the regular horizontal morphisms. -/
abbrev RelativeDifferenceConnection {X : Scheme.{u}} (σ : X ⟶ X) (I : X.IdealSheafData) :=
  ObjectProperty.FullSubcategory (C :=
    Inserter (pullback (Scheme.Opens.ι I.support.compl))
      (pullback σ ⋙ pullback (Scheme.Opens.ι I.support.compl)))
    (fun E ↦ IsIso E.hom)

namespace RelativeDifferenceConnection

section Category

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}

/-- The underlying finite locally free sheaf on `X`. -/
abbrev sheaf (E : RelativeDifferenceConnection σ I) : FiniteLocallyFreeSheaf X := E.obj.obj

/-- The connection isomorphism `E|_U ≅ (σ^* E)|_U` on the complement of the pole divisor. -/
def iso (E : RelativeDifferenceConnection σ I) :
    (pullback (Scheme.Opens.ι I.support.compl)).obj E.sheaf ≅
      (pullback (Scheme.Opens.ι I.support.compl)).obj ((pullback σ).obj E.sheaf) :=
  have : IsIso E.obj.hom := E.property
  asIso E.obj.hom

lemma iso_hom (E : RelativeDifferenceConnection σ I) : E.iso.hom = E.obj.hom := (rfl)

/-- Construct a relative difference connection from its underlying sheaf and its connection
isomorphism away from the pole divisor. -/
abbrev mk (E : FiniteLocallyFreeSheaf X)
    (e : (pullback (Scheme.Opens.ι I.support.compl)).obj E ≅
      (pullback (Scheme.Opens.ι I.support.compl)).obj ((pullback σ).obj E)) :
    RelativeDifferenceConnection σ I :=
  ⟨{ obj := E, hom := e.hom }, e.isIso_hom⟩

@[simp] lemma mk_sheaf (E : FiniteLocallyFreeSheaf X) (e) :
    (mk (σ := σ) (I := I) E e).sheaf = E := (rfl)

@[simp] lemma mk_iso (E : FiniteLocallyFreeSheaf X) (e) :
    (mk (σ := σ) (I := I) E e).iso = e := Iso.ext rfl

/-- The underlying map of a horizontal morphism intertwines the connection isomorphisms. -/
lemma comm {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    E.iso.hom ≫ (pullback (Scheme.Opens.ι I.support.compl)).map ((pullback σ).map f.hom.hom) =
      (pullback (Scheme.Opens.ι I.support.compl)).map f.hom.hom ≫ F.iso.hom :=
  f.hom.comm.symm

/-- Construct a horizontal morphism from a map of sheaves that intertwines the connection
isomorphisms away from the pole divisor. -/
abbrev homMk {E F : RelativeDifferenceConnection σ I} (f : E.sheaf ⟶ F.sheaf)
    (h : E.iso.hom ≫ (pullback (Scheme.Opens.ι I.support.compl)).map ((pullback σ).map f) =
      (pullback (Scheme.Opens.ι I.support.compl)).map f ≫ F.iso.hom) : E ⟶ F :=
  ObjectProperty.homMk ⟨f, by simpa only [iso_hom, Functor.comp_map] using h.symm⟩

@[simp] lemma homMk_hom_hom {E F : RelativeDifferenceConnection σ I} (f : E.sheaf ⟶ F.sheaf) (h) :
    (homMk f h).hom.hom = f := (rfl)

@[ext] lemma hom_ext {E F : RelativeDifferenceConnection σ I} {f g : E ⟶ F}
    (h : f.hom.hom = g.hom.hom) : f = g := ObjectProperty.hom_ext _ (Inserter.hom_ext h)

variable (σ I) in
/-- The forgetful functor from relative difference connections to finite locally free sheaves. -/
def forget : RelativeDifferenceConnection σ I ⥤ FiniteLocallyFreeSheaf X :=
  ObjectProperty.ι _ ⋙ Inserter.proj _ _

@[simp] lemma forget_obj (E : RelativeDifferenceConnection σ I) :
    (forget σ I).obj E = E.sheaf := (rfl)

@[simp] lemma forget_map {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (forget σ I).map f =
      eqToHom (forget_obj E) ≫ f.hom.hom ≫ eqToHom (forget_obj F).symm := by
  -- The object transports are identities for the composite inclusion and projection.
  change f.hom.hom = 𝟙 E.sheaf ≫ f.hom.hom ≫ 𝟙 F.sheaf
  simp

instance : (forget σ I).Faithful := by
  unfold forget
  infer_instance

instance : (forget σ I).ReflectsIsomorphisms := by
  unfold forget
  infer_instance

instance : Preadditive (RelativeDifferenceConnection σ I) where
  homGroup E F := by
    letI : Zero (E ⟶ F) := ⟨homMk 0 (by simp)⟩
    letI : Add (E ⟶ F) := ⟨fun f g ↦
      homMk (f.hom.hom + g.hom.hom) (by simp [Preadditive.comp_add, comm f, comm g])⟩
    letI : Neg (E ⟶ F) := ⟨fun f ↦ homMk (-f.hom.hom) (by simp [comm f])⟩
    letI : Sub (E ⟶ F) := ⟨fun f g ↦
      homMk (f.hom.hom - g.hom.hom) (by simp [Preadditive.comp_sub, comm f, comm g])⟩
    letI : SMul ℕ (E ⟶ F) := ⟨fun n f ↦ homMk (n • f.hom.hom) (by simp [comm f])⟩
    letI : SMul ℤ (E ⟶ F) := ⟨fun n f ↦ homMk (n • f.hom.hom) (by simp [comm f])⟩
    exact Function.Injective.addCommGroup (fun f : E ⟶ F ↦ f.hom.hom) (fun _ _ ↦ hom_ext)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

section HomProjections

variable {E F : RelativeDifferenceConnection σ I}

@[simp] lemma hom_hom_zero : (0 : E ⟶ F).hom.hom = 0 := (rfl)

@[simp] lemma hom_hom_add (f g : E ⟶ F) : (f + g).hom.hom = f.hom.hom + g.hom.hom := (rfl)

@[simp] lemma hom_hom_neg (f : E ⟶ F) : (-f).hom.hom = -f.hom.hom := (rfl)

@[simp] lemma hom_hom_sub (f g : E ⟶ F) : (f - g).hom.hom = f.hom.hom - g.hom.hom := (rfl)

@[simp] lemma hom_hom_nsmul (n : ℕ) (f : E ⟶ F) : (n • f).hom.hom = n • f.hom.hom := (rfl)

@[simp] lemma hom_hom_zsmul (n : ℤ) (f : E ⟶ F) : (n • f).hom.hom = n • f.hom.hom := (rfl)

end HomProjections

instance : (forget σ I).Additive where
  map_add := by
    intros
    rfl

instance : HasZeroObject (RelativeDifferenceConnection σ I) := by
  obtain ⟨Z₀, hZ₀⟩ := HasZeroObject.zero (C := FiniteLocallyFreeSheaf X)
  let Z : RelativeDifferenceConnection σ I :=
    mk Z₀ (IsZero.iso (Functor.map_isZero _ hZ₀) (Functor.map_isZero _ (Functor.map_isZero _ hZ₀)))
  exact ⟨Z, (forget σ I).isZero_of_isZero_obj (X := Z) hZ₀⟩

private theorem hasBinaryBiproduct (E F : RelativeDifferenceConnection σ I) :
    HasBinaryBiproduct E F := by
  let Uj := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
  let σp := FiniteLocallyFreeSheaf.pullback σ
  have := preservesBinaryBiproducts_of_preservesBiproducts Uj
  have := preservesBinaryBiproducts_of_preservesBiproducts σp
  have := preservesBinaryBiproducts_of_preservesBiproducts (σp ⋙ Uj)
  let P : RelativeDifferenceConnection σ I :=
    mk (E.sheaf ⊞ F.sheaf) (Uj.mapBiprod E.sheaf F.sheaf ≪≫ biprod.mapIso E.iso F.iso ≪≫
      ((σp ⋙ Uj).mapBiprod E.sheaf F.sheaf).symm)
  have hfst : P.iso.hom ≫ (σp ⋙ Uj).map biprod.fst = Uj.map biprod.fst ≫ E.iso.hom := by
    simp only [P, mk_iso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [(σp ⋙ Uj).mapBiprod_inv_map_fst]
    erw [biprod.mapIso_hom, biprod.map_fst, Functor.mapBiprod_hom, biprod.lift_fst_assoc]
  have hsnd : P.iso.hom ≫ (σp ⋙ Uj).map biprod.snd = Uj.map biprod.snd ≫ F.iso.hom := by
    simp only [P, mk_iso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [(σp ⋙ Uj).mapBiprod_inv_map_snd]
    erw [biprod.mapIso_hom, biprod.map_snd, Functor.mapBiprod_hom, biprod.lift_snd_assoc]
  simp only [Functor.comp_map] at hfst hsnd
  have hinj {G : RelativeDifferenceConnection σ I} (ιG : G.sheaf ⟶ E.sheaf ⊞ F.sheaf)
      (h1 : G.iso.hom ≫ Uj.map (σp.map (ιG ≫ biprod.fst)) =
        Uj.map (ιG ≫ biprod.fst) ≫ E.iso.hom)
      (h2 : G.iso.hom ≫ Uj.map (σp.map (ιG ≫ biprod.snd)) =
        Uj.map (ιG ≫ biprod.snd) ≫ F.iso.hom) :
      G.iso.hom ≫ Uj.map (σp.map ιG) = Uj.map ιG ≫ P.iso.hom := by
    refine Functor.map_biprod_hom_ext (F := σp ⋙ Uj) ?_ ?_
    · simpa only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc, hfst]
        using h1
    · simpa only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc, hsnd]
        using h2
  exact hasBinaryBiproduct_of_total
    { pt := P, fst := homMk biprod.fst hfst, snd := homMk biprod.snd hsnd,
      inl := homMk biprod.inl
        (hinj biprod.inl (by dsimp [Uj, σp]; simp) (by dsimp [Uj, σp]; simp)),
      inr := homMk biprod.inr
        (hinj biprod.inr (by dsimp [Uj, σp]; simp) (by dsimp [Uj, σp]; simp)),
      inl_fst := hom_ext biprod.inl_fst, inl_snd := hom_ext biprod.inl_snd,
      inr_fst := hom_ext biprod.inr_fst, inr_snd := hom_ext biprod.inr_snd }
    (hom_ext biprod.total)

instance : HasBinaryBiproducts (RelativeDifferenceConnection σ I) :=
  HasBinaryBiproducts.mk hasBinaryBiproduct

end Category

section Enlargement

variable {X : Scheme.{u}} (σ : X ⟶ X)

private def enlargeLeftIso {I' I : X.IdealSheafData} (h : I' ≤ I) :
    FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl) ≅
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback (X.homOfLE (compl_support_mono h)) :=
  (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι (compl_support_mono h)))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp (X.homOfLE (compl_support_mono h))
      (Scheme.Opens.ι I.support.compl)).symm

/-- Enlarging the allowed pole divisor `D` to `D' ≥ D` (i.e. `I' ≤ I`) restricts the connection
isomorphism from `X ∖ D` to `X ∖ D'`. -/
def enlarge {I' I : X.IdealSheafData} (h : I' ≤ I) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ I' where
  obj E :=
    let j := X.homOfLE (compl_support_mono h)
    mk E.sheaf ((enlargeLeftIso h).app E.sheaf ≪≫
      (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
      (enlargeLeftIso h).symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))
  map f := homMk f.hom.hom ((Iso.naturality_iff_of_trans (enlargeLeftIso h)
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso _)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso _) f.hom.hom).mpr (by
      simp only [Functor.comp_map, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp, comm f]))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] lemma enlarge_obj_sheaf {I' I : X.IdealSheafData} (h : I' ≤ I)
    (E : RelativeDifferenceConnection σ I) : ((enlarge σ h).obj E).sheaf = E.sheaf := (rfl)

/-- Enlargement restricts the connection isomorphism along the inclusion of pole complements,
using the pullback composition comparison on the source and target sheaves. -/
@[simp] lemma enlarge_obj_iso {I' I : X.IdealSheafData} (h : I' ≤ I)
    (E : RelativeDifferenceConnection σ I) :
    let j := X.homOfLE (compl_support_mono h)
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl)
    let c := (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι (compl_support_mono h)))).symm ≪≫
      (pullbackComp j (Scheme.Opens.ι I.support.compl)).symm
    ((enlarge σ h).obj E).iso =
      eqToIso (congrArg R.obj (enlarge_obj_sheaf σ h E)) ≪≫
      (c.app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
        c.symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)) ≪≫
      eqToIso (congrArg (fun L ↦ R.obj ((FiniteLocallyFreeSheaf.pullback σ).obj L))
        (enlarge_obj_sheaf σ h E)).symm := by
  -- Both object comparisons reduce to reflexivity on the underlying sheaf.
  change _ = Iso.refl _ ≪≫ _ ≪≫ Iso.refl _
  simp [enlarge, enlargeLeftIso]

@[simp] lemma enlarge_map_hom {I' I : X.IdealSheafData} (h : I' ≤ I)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((enlarge σ h).map f).hom.hom =
      eqToHom (enlarge_obj_sheaf σ h E) ≫ f.hom.hom ≫ eqToHom (enlarge_obj_sheaf σ h F).symm := by
  -- Rewrite the `eqToHom` object transports to identities by unfolding `enlarge`.
  change f.hom.hom = 𝟙 E.sheaf ≫ f.hom.hom ≫ 𝟙 F.sheaf; simp

instance enlarge_faithful {I' I : X.IdealSheafData} (h : I' ≤ I) : (enlarge σ h).Faithful where
  map_injective h' := hom_ext (by simpa [enlarge] using congrArg (fun f ↦ f.hom.hom) h')

instance enlarge_additive {I' I : X.IdealSheafData} (h : I' ≤ I) : (enlarge σ h).Additive where
  map_add := hom_ext rfl

/-- Enlarging an effective Cartier divisor `D` to `D' ≥ D` (`I' ≤ I` with `I'` effective Cartier)
induces a **fully faithful** functor on regular horizontal morphisms. -/
theorem enlarge_full {I' I : X.IdealSheafData} (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).Full where
  map_surjective {E F} g := by
    have : (FiniteLocallyFreeSheaf.pullback (X.homOfLE (compl_support_mono h))).Faithful :=
      pullback_homOfLE_faithful_of_isEffectiveCartier h hI'
    let j := X.homOfLE (compl_support_mono h)
    have hc := comm g
    dsimp only [enlarge] at hc
    refine ⟨homMk g.hom.hom ((FiniteLocallyFreeSheaf.pullback j).map_injective ?_), hom_ext rfl⟩
    have hnat := (Iso.naturality_iff_of_trans (enlargeLeftIso h)
      (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
      ((FiniteLocallyFreeSheaf.pullback j).mapIso E.iso)
      ((FiniteLocallyFreeSheaf.pullback j).mapIso F.iso) g.hom.hom).mp hc
    -- Unfold composite functor maps (`(F ⋙ G).map`) to match `map_comp` of `pullback j`.
    change (FiniteLocallyFreeSheaf.pullback j).map E.iso.hom ≫
        (FiniteLocallyFreeSheaf.pullback j).map
          ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map
            ((FiniteLocallyFreeSheaf.pullback σ).map g.hom.hom)) =
      (FiniteLocallyFreeSheaf.pullback j).map
          ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).map g.hom.hom) ≫
        (FiniteLocallyFreeSheaf.pullback j).map F.iso.hom at hnat
    exact (CategoryTheory.Functor.map_comp _ _ _).trans
      (hnat.trans (CategoryTheory.Functor.map_comp _ _ _).symm)

/-- Fully faithful enlargement functor when `I'` is effective Cartier. -/
def enlargeFullyFaithful {I' I : X.IdealSheafData} (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).FullyFaithful :=
  @Functor.FullyFaithful.ofFullyFaithful _ _ _ _ (enlarge σ h) (enlarge_full σ h hI')
    (enlarge_faithful σ h)

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `I`. -/
def enlargeMulLeft (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ (mul_le_of_le_one_right bot_le le_top)

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `J`. -/
def enlargeMulRight (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ J ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ (mul_le_of_le_one_left bot_le le_top)

/-- The left comparison into the common pole divisor is enlargement along `I * J ≤ I`. -/
@[simp] lemma enlargeMulLeft_def (I J : X.IdealSheafData) :
    enlargeMulLeft σ I J = enlarge σ (mul_le_of_le_one_right bot_le le_top) := (rfl)

/-- The right comparison into the common pole divisor is enlargement along `I * J ≤ J`. -/
@[simp] lemma enlargeMulRight_def (I J : X.IdealSheafData) :
    enlargeMulRight σ I J = enlarge σ (mul_le_of_le_one_left bot_le le_top) := (rfl)

instance enlargeMulLeft_faithful (I J : X.IdealSheafData) : (enlargeMulLeft σ I J).Faithful :=
  enlarge_faithful σ _

instance enlargeMulLeft_additive (I J : X.IdealSheafData) : (enlargeMulLeft σ I J).Additive :=
  enlarge_additive σ _

instance enlargeMulRight_faithful (I J : X.IdealSheafData) : (enlargeMulRight σ I J).Faithful :=
  enlarge_faithful σ _

instance enlargeMulRight_additive (I J : X.IdealSheafData) : (enlargeMulRight σ I J).Additive :=
  enlarge_additive σ _

end Enlargement

section Pullback

private def pullbackLeftIso {X X' : Scheme.{u}} (h : X' ⟶ X) (I : X.IdealSheafData) :
    FiniteLocallyFreeSheaf.pullback h ⋙
        FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl) ≅
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback
          (h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le) :=
  (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
    ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm

/-- Pullback of relative difference connections along an equivariant morphism `h : X' ⟶ X`
satisfying `h ≫ σ = σ' ≫ h`. -/
def pullback {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ' (I.comap h) where
  obj E :=
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    mk ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf) ((pullbackLeftIso h I).app E.sheaf ≪≫
      (FiniteLocallyFreeSheaf.pullback hU).mapIso E.iso ≪≫
      (pullbackLeftIso h I).symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) ≪≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)).mapIso
        ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm.app E.sheaf))
  map f := homMk ((FiniteLocallyFreeSheaf.pullback h).map f.hom.hom)
    ((Iso.naturality_iff_of_trans (pullbackLeftIso h I)
      ((Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (pullbackLeftIso h I).symm) ≪≫
        Functor.isoWhiskerRight (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)))
      ((FiniteLocallyFreeSheaf.pullback _).mapIso _)
      ((FiniteLocallyFreeSheaf.pullback _).mapIso _) f.hom.hom).mpr (by
        simp only [Functor.comp_map, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp,
          (comm f)]))
  map_id _ := hom_ext (CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := hom_ext (CategoryTheory.Functor.map_comp _ _ _)

@[simp] lemma pullback_obj_sheaf {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    ((pullback h hcomm I).obj E).sheaf = (FiniteLocallyFreeSheaf.pullback h).obj E.sheaf := (rfl)

/-- Equivariant pullback transports the restricted connection around the square of pole
complements and then uses the square expressing equivariance. -/
@[simp] lemma pullback_obj_iso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    let c := (pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm
    ((pullback h hcomm I).obj E).iso =
      eqToIso (congrArg R.obj (pullback_obj_sheaf h hcomm I E)) ≪≫
      (c.app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback hU).mapIso E.iso ≪≫
        c.symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) ≪≫
        R.mapIso ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm.app E.sheaf)) ≪≫
      eqToIso (congrArg (fun L ↦ R.obj ((FiniteLocallyFreeSheaf.pullback σ').obj L))
        (pullback_obj_sheaf h hcomm I E)).symm := by
  -- Both object comparisons reduce to reflexivity on the pullback sheaf.
  change _ = Iso.refl _ ≪≫ _ ≪≫ Iso.refl _
  simp [pullback, pullbackLeftIso]

@[simp] lemma pullback_map_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((pullback h hcomm I).map f).hom.hom =
      eqToHom (pullback_obj_sheaf h hcomm I E) ≫ (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom ≫
        eqToHom (pullback_obj_sheaf h hcomm I F).symm := by
  -- Rewrite the `eqToHom` object transports to identities by unfolding `pullback`.
  change (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom =
    𝟙 _ ≫ (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom ≫ 𝟙 _; simp

instance pullback_additive {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) : (pullback h hcomm I).Additive where
  map_add := hom_ext ((FiniteLocallyFreeSheaf.pullback h).map_add)

/-- Base change of relative difference connections along `g : S' ⟶ S` for a scheme `X ⟶ B` with
`B`-endomorphism `σ`, using `X ×_B S' ⟶ X ×_B S`. -/
def baseChange {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData) :
    RelativeDifferenceConnection
        (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) I ⥤
      RelativeDifferenceConnection
        (Limits.pullback.map f (g ≫ s) f (g ≫ s) σ (𝟙 S') (𝟙 B) (by simp [hσ]) (by simp))
        (I.comap (Limits.pullback.map f (g ≫ s) f s (𝟙 X) g (𝟙 B) (by simp) (by simp))) :=
  pullback (Limits.pullback.map f (g ≫ s) f s (𝟙 X) g (𝟙 B) (by simp) (by simp))
    (by ext <;> simp) I

/-- Base change is equivariant pullback along the canonical map of fiber products. -/
@[simp] lemma baseChange_def {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData) :
    baseChange f s g σ hσ I =
      pullback (Limits.pullback.map f (g ≫ s) f s (𝟙 X) g (𝟙 B) (by simp) (by simp))
        (by ext <;> simp) I := (rfl)

instance baseChange_additive {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData) :
    (baseChange f s g σ hσ I).Additive :=
  pullback_additive _ _ I

/-- For a projection `π : Y ⟶ B` invariant under `σ : Y ⟶ Y` (`σ ≫ π = π`) and any finite
locally free sheaf `L` on `B`, the pullback `π^* L` carries a canonical relative difference
connection on `(Y, σ, I)`. -/
def ofPullbackInvariant {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y} (hπ : σ ≫ π = π)
    (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) :
    RelativeDifferenceConnection σ I :=
  mk ((FiniteLocallyFreeSheaf.pullback π).obj L)
    ((FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)).mapIso
      ((FiniteLocallyFreeSheaf.pullbackComp σ π ≪≫
        eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) hπ)).symm.app L))

@[simp] lemma ofPullbackInvariant_sheaf {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y}
    (hπ : σ ≫ π = π) (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) :
    (ofPullbackInvariant π hπ I L).sheaf = (FiniteLocallyFreeSheaf.pullback π).obj L := (rfl)

/-- The invariant pullback connection is induced by the composition comparison for `σ` and `π`
and the equality `σ ≫ π = π`. -/
@[simp] lemma ofPullbackInvariant_iso {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y}
    (hπ : σ ≫ π = π) (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) :
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
    (ofPullbackInvariant π hπ I L).iso =
      eqToIso (congrArg R.obj (ofPullbackInvariant_sheaf π hπ I L)) ≪≫
      R.mapIso ((pullbackComp σ π ≪≫
        eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) hπ)).symm.app L) ≪≫
      eqToIso (congrArg (fun M ↦ R.obj ((FiniteLocallyFreeSheaf.pullback σ).obj M))
        (ofPullbackInvariant_sheaf π hπ I L)).symm := by
  -- Both object comparisons reduce to reflexivity on the pullback sheaf.
  change _ = Iso.refl _ ≪≫ _ ≪≫ Iso.refl _
  simp [ofPullbackInvariant]

/-- Along any section `s : B ⟶ Y` of `π` (`s ≫ π = 𝟙 B`), restricting the underlying sheaf of
`ofPullbackInvariant π hπ I L` recovers `L`. -/
def sectionPullbackIso {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y} (hπ : σ ≫ π = π)
    (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) (s : B ⟶ Y) (hs : s ≫ π = 𝟙 B) :
    (FiniteLocallyFreeSheaf.pullback s).obj (ofPullbackInvariant π hπ I L).sheaf ≅ L :=
  (FiniteLocallyFreeSheaf.pullbackCompIsoId hs).app L

/-- Section recovery uses the pullback comparison for a composite equal to the identity. -/
@[simp] lemma sectionPullbackIso_def {Y B : Scheme.{u}} (π : Y ⟶ B) {σ : Y ⟶ Y} (hπ : σ ≫ π = π)
    (I : Y.IdealSheafData) (L : FiniteLocallyFreeSheaf B) (s : B ⟶ Y) (hs : s ≫ π = 𝟙 B) :
    sectionPullbackIso π hπ I L s hs =
      eqToIso (congrArg (FiniteLocallyFreeSheaf.pullback s).obj
        (ofPullbackInvariant_sheaf π hπ I L)) ≪≫ (pullbackCompIsoId hs).app L := by
  -- The transport identifies the underlying sheaf with its defining pullback.
  change _ = Iso.refl _ ≪≫ _
  exact (Iso.refl_trans _).symm

end Pullback

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
