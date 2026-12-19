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
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import Mathlib.CategoryTheory.Inserter.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import TauCeti.AlgebraicGeometry.VectorBundle.CartierComplement
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.NatTrans

/-!
# Relative difference connections on schemes

Let `X` be a scheme with an endomorphism `σ : X ⟶ X` and an ideal sheaf `I : X.IdealSheafData`
defining a closed subscheme `D = V(I)`. A *relative difference connection* on `(X, σ, D)` consists
of a finite locally free `𝒪_X`-module `E` together with an isomorphism `A : E|_U ≅ (σ^* E)|_U` on
the open complement `U = X ∖ D` (`RelativeDifferenceConnection σ I`).

This file constructs:
* the category `RelativeDifferenceConnection σ I` of regular horizontal morphisms, its faithful
  isomorphism-reflecting forgetful functor to `FiniteLocallyFreeSheaf X`, its preadditive
  structure, zero object, and binary biproducts;
* divisor enlargement functors `enlarge : Q_I ⥤ Q_{I'}` for `I' ≤ I` (fully faithful when `I'` is
  effective Cartier) and common-divisor comparisons `enlargeMulLeft`, `enlargeMulRight`;
* equivariant pullback `pullback` along `h : X' ⟶ X` with `h ≫ σ = σ' ≫ h` and base change
  `baseChange` along `S' ⟶ S`;
* invariant pullback connections `ofPullbackInvariant` for `σ ≫ π = π`.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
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

private theorem isIso_closedUnderLimits {C D J : Type*} [Category C] [Category D] [Category J]
    (F G : C ⥤ D) [HasLimitsOfShape J C] [PreservesLimitsOfShape J F]
    [PreservesLimitsOfShape J G] :
    ObjectProperty.IsClosedUnderLimitsOfShape (fun E : Inserter F G ↦ IsIso E.hom) J where
  limitsOfShape_le E h := by
    obtain ⟨p⟩ := h
    have (j : J) : IsIso (p.diag.obj j).hom := p.prop_diag_obj j
    let K := p.diag ⋙ Inserter.proj F G
    let e : K ⋙ F ≅ K ⋙ G :=
      NatIso.ofComponents (fun j ↦ asIso (p.diag.obj j).hom) (fun f ↦ Inserter.comm (p.diag.map f))
    let hc := isLimitOfPreserves (Inserter.proj F G) p.isLimit
    let hF := isLimitOfPreserves F hc
    let hG := isLimitOfPreserves G hc
    have he : E.hom = (hF.conePointsIsoOfNatIso hG e).hom := by
      apply hG.hom_ext
      intro j
      rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
      exact (Inserter.comm (p.π.app j)).symm
    change IsIso E.hom
    rw [he]
    infer_instance

instance : HasBinaryBiproducts (RelativeDifferenceConnection σ I) := by
  let Uj := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
  let σp := FiniteLocallyFreeSheaf.pullback σ
  have := preservesBinaryProducts_of_preservesBinaryBiproducts Uj
  have := preservesBinaryProducts_of_preservesBinaryBiproducts (σp ⋙ Uj)
  have := isIso_closedUnderLimits (J := Discrete WalkingPair) Uj (σp ⋙ Uj)
  exact HasBinaryBiproducts.of_hasBinaryProducts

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

private lemma enlarge_comm_iff {I' I : X.IdealSheafData} (h : I' ≤ I)
    {E F : RelativeDifferenceConnection σ I} (f : E.sheaf ⟶ F.sheaf) :
    let R := FiniteLocallyFreeSheaf.pullback (X.homOfLE (compl_support_mono h))
    let U := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
    let V := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl)
    let S := FiniteLocallyFreeSheaf.pullback σ
    let c := enlargeLeftIso h
    let A := fun M : RelativeDifferenceConnection σ I ↦
      c.app M.sheaf ≪≫ R.mapIso M.iso ≪≫ c.symm.app (S.obj M.sheaf)
    (A E).hom ≫ V.map (S.map f) = V.map f ≫ (A F).hom ↔
      R.map (E.iso.hom ≫ U.map (S.map f)) = R.map (U.map f ≫ F.iso.hom) := by
  simp only [CategoryTheory.Functor.map_comp]
  exact Iso.naturality_iff_of_trans (enlargeLeftIso h)
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso E.iso)
    ((FiniteLocallyFreeSheaf.pullback _).mapIso F.iso) f

/-- Enlarging the allowed pole divisor `D` to `D' ≥ D` (i.e. `I' ≤ I`) restricts the connection
isomorphism from `X ∖ D` to `X ∖ D'`. -/
def enlarge {I' I : X.IdealSheafData} (h : I' ≤ I) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ I' where
  obj E :=
    let j := X.homOfLE (compl_support_mono h)
    mk E.sheaf ((enlargeLeftIso h).app E.sheaf ≪≫
      (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
      (enlargeLeftIso h).symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf))
  map {E F} f := homMk f.hom.hom
    ((enlarge_comm_iff σ h (E := E) (F := F) f.hom.hom).mpr
      (congrArg (FiniteLocallyFreeSheaf.pullback (X.homOfLE (compl_support_mono h))).map (comm f)))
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

/-- Enlargement is full when `I'` is effective Cartier. See `enlargeFullyFaithful` for the
fully faithful functor. -/
theorem enlarge_full {I' I : X.IdealSheafData} (h : I' ≤ I) (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).Full where
  map_surjective {E F} g := by
    have : (FiniteLocallyFreeSheaf.pullback (X.homOfLE (compl_support_mono h))).Faithful :=
      pullback_homOfLE_faithful_of_isEffectiveCartier h hI'
    let j := X.homOfLE (compl_support_mono h)
    refine ⟨homMk g.hom.hom ((FiniteLocallyFreeSheaf.pullback j).map_injective ?_), hom_ext rfl⟩
    exact (enlarge_comm_iff σ h (E := E) (F := F) g.hom.hom).mp (comm g)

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
lemma enlargeMulLeft_def (I J : X.IdealSheafData) :
    enlargeMulLeft σ I J = enlarge σ (mul_le_of_le_one_right bot_le le_top) := (rfl)

/-- The right comparison into the common pole divisor is enlargement along `I * J ≤ J`. -/
lemma enlargeMulRight_def (I J : X.IdealSheafData) :
    enlargeMulRight σ I J = enlarge σ (mul_le_of_le_one_left bot_le le_top) := (rfl)

@[simp] lemma enlargeMulLeft_obj_sheaf (I J : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) : ((enlargeMulLeft σ I J).obj E).sheaf = E.sheaf := (rfl)

/-- Enlargement restricts the connection isomorphism along the inclusion of pole complements,
using the pullback composition comparison on the source and target sheaves. -/
@[simp] lemma enlargeMulLeft_obj_iso (I J : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    let h : I * J ≤ I := mul_le_of_le_one_right bot_le le_top
    let j := X.homOfLE (compl_support_mono h)
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I * J).support.compl)
    let c := (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι (compl_support_mono h)))).symm ≪≫
      (pullbackComp j (Scheme.Opens.ι I.support.compl)).symm
    ((enlargeMulLeft σ I J).obj E).iso =
      eqToIso (congrArg R.obj (enlargeMulLeft_obj_sheaf σ I J E)) ≪≫
      (c.app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
        c.symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)) ≪≫
      eqToIso (congrArg (fun L ↦ R.obj ((FiniteLocallyFreeSheaf.pullback σ).obj L))
        (enlargeMulLeft_obj_sheaf σ I J E)).symm :=
  enlarge_obj_iso σ _ E

@[simp] lemma enlargeMulLeft_map_hom (I J : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((enlargeMulLeft σ I J).map f).hom.hom =
      eqToHom (enlargeMulLeft_obj_sheaf σ I J E) ≫ f.hom.hom ≫
        eqToHom (enlargeMulLeft_obj_sheaf σ I J F).symm :=
  enlarge_map_hom σ _ f

@[simp] lemma enlargeMulRight_obj_sheaf (I J : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ J) :
    ((enlargeMulRight σ I J).obj E).sheaf = E.sheaf := (rfl)

/-- Enlargement restricts the connection isomorphism along the inclusion of pole complements,
using the pullback composition comparison on the source and target sheaves. -/
@[simp] lemma enlargeMulRight_obj_iso (I J : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ J) :
    let h : I * J ≤ J := mul_le_of_le_one_left bot_le le_top
    let j := X.homOfLE (compl_support_mono h)
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I * J).support.compl)
    let c := (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι (compl_support_mono h)))).symm ≪≫
      (pullbackComp j (Scheme.Opens.ι J.support.compl)).symm
    ((enlargeMulRight σ I J).obj E).iso =
      eqToIso (congrArg R.obj (enlargeMulRight_obj_sheaf σ I J E)) ≪≫
      (c.app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback j).mapIso E.iso ≪≫
        c.symm.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf)) ≪≫
      eqToIso (congrArg (fun L ↦ R.obj ((FiniteLocallyFreeSheaf.pullback σ).obj L))
        (enlargeMulRight_obj_sheaf σ I J E)).symm :=
  enlarge_obj_iso σ _ E

@[simp] lemma enlargeMulRight_map_hom (I J : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ J} (f : E ⟶ F) :
    ((enlargeMulRight σ I J).map f).hom.hom =
      eqToHom (enlargeMulRight_obj_sheaf σ I J E) ≫ f.hom.hom ≫
        eqToHom (enlargeMulRight_obj_sheaf σ I J F).symm :=
  enlarge_map_hom σ _ f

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
        (I.comap (Limits.pullback.mapSnd f s (g ≫ s) g rfl)) :=
  pullback (Limits.pullback.mapSnd f s (g ≫ s) g rfl)
    (by ext <;> simp) I

/-- Base change is equivariant pullback along the canonical map of fiber products. -/
lemma baseChange_def {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData) :
    baseChange f s g σ hσ I =
      pullback (Limits.pullback.mapSnd f s (g ≫ s) g rfl)
        (by ext <;> simp) I := (rfl)

@[simp] lemma baseChange_obj_sheaf {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData)
    (E : RelativeDifferenceConnection
      (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) I) :
    ((baseChange f s g σ hσ I).obj E).sheaf =
      (FiniteLocallyFreeSheaf.pullback (Limits.pullback.mapSnd f s (g ≫ s) g rfl)).obj E.sheaf :=
  (rfl)

/-- Equivariant pullback transports the restricted connection around the square of pole
complements and then uses the square expressing equivariance. -/
@[simp] lemma baseChange_obj_iso {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData)
    (E : RelativeDifferenceConnection
      (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) I) :
    let h := Limits.pullback.mapSnd f s (g ≫ s) g rfl
    let τ := Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)
    let τ' := Limits.pullback.map f (g ≫ s) f (g ≫ s) σ (𝟙 S') (𝟙 B) (by simp [hσ]) (by simp)
    let R := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    let c := (pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm
    ((baseChange f s g σ hσ I).obj E).iso =
      eqToIso (congrArg R.obj (baseChange_obj_sheaf f s g σ hσ I E)) ≪≫
      (c.app E.sheaf ≪≫ (FiniteLocallyFreeSheaf.pullback hU).mapIso E.iso ≪≫
        c.symm.app ((FiniteLocallyFreeSheaf.pullback τ).obj E.sheaf) ≪≫
        R.mapIso ((pullbackCompIsoOfCommSq
          (show CommSq τ' h h τ from ⟨by ext <;> simp [τ, τ', h]⟩)).symm.app E.sheaf)) ≪≫
      eqToIso (congrArg (fun L ↦ R.obj ((FiniteLocallyFreeSheaf.pullback τ').obj L))
        (baseChange_obj_sheaf f s g σ hσ I E)).symm :=
  pullback_obj_iso _ _ I E

@[simp] lemma baseChange_map_hom {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
    (σ : X ⟶ X) (hσ : σ ≫ f = f) (I : (Limits.pullback f s).IdealSheafData)
    {E F : RelativeDifferenceConnection
      (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) I} (φ : E ⟶ F) :
    ((baseChange f s g σ hσ I).map φ).hom.hom =
      eqToHom (baseChange_obj_sheaf f s g σ hσ I E) ≫
        (FiniteLocallyFreeSheaf.pullback (Limits.pullback.mapSnd f s (g ≫ s) g rfl)).map φ.hom.hom ≫
        eqToHom (baseChange_obj_sheaf f s g σ hσ I F).symm :=
  pullback_map_hom _ _ I φ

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

end Pullback

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
