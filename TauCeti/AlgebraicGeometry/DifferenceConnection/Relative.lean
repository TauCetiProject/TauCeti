/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.CategoryTheory.Inserter.Limits
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
import TauCeti.CategoryTheory.Functor.Basic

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
* divisor enlargement functors
  `enlarge : RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ I'`
  for nested complements (fully faithful when
  `I'` is effective Cartier) and common-divisor comparisons `enlargeMulLeft`, `enlargeMulRight`;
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
open Scheme.IdealSheafData (compl_support_mul)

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
@[reassoc (attr := simp)]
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

/-- Construct an isomorphism of relative difference connections from an isomorphism of underlying
sheaves intertwining the connection isomorphisms away from the pole divisor. -/
def isoMk {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf)
    (h : E.iso.hom ≫ (pullback (Scheme.Opens.ι I.support.compl)).map ((pullback σ).map e.hom) =
      (pullback (Scheme.Opens.ι I.support.compl)).map e.hom ≫ F.iso.hom) : E ≅ F :=
  ObjectProperty.isoMk _ (Inserter.mkIso e h.symm)

@[simp] lemma isoMk_hom_hom_hom {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf)
    (h) : (isoMk e h).hom.hom.hom = e.hom := (rfl)

@[simp] lemma isoMk_inv_hom_hom {E F : RelativeDifferenceConnection σ I} (e : E.sheaf ≅ F.sheaf)
    (h) : (isoMk e h).inv.hom.hom = e.inv := (rfl)

/-- Composing horizontal morphisms with `isoMk` commutes whenever the underlying sheaf square
commutes. -/
lemma comp_isoMk_hom {E₁ E₂ F₁ F₂ : RelativeDifferenceConnection σ I}
    (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) (e₁ : E₁.sheaf ≅ F₁.sheaf) (e₂ : E₂.sheaf ≅ F₂.sheaf)
    (h₁ h₂) (hsq : f.hom.hom ≫ e₂.hom = e₁.hom ≫ g.hom.hom) :
    f ≫ (isoMk e₂ h₂).hom = (isoMk e₁ h₁).hom ≫ g :=
  hom_ext (by simpa only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    isoMk_hom_hom_hom] using hsq)

-- The functor body must reduce in the public forget_map statement to type its right side.
variable (σ I) in
/-- The forgetful functor from relative difference connections to finite locally free sheaves. -/
@[expose]
def forget : RelativeDifferenceConnection σ I ⥤ FiniteLocallyFreeSheaf X :=
  ObjectProperty.ι _ ⋙ Inserter.proj _ _

@[simp] lemma forget_obj (E : RelativeDifferenceConnection σ I) :
    (forget σ I).obj E = E.sheaf := (rfl)

@[simp] lemma forget_map {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (forget σ I).map f = f.hom.hom := (rfl)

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

instance : HasBinaryBiproducts (RelativeDifferenceConnection σ I) := by
  let Uj := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
  let σp := FiniteLocallyFreeSheaf.pullback σ
  have := preservesBinaryProducts_of_preservesBinaryBiproducts Uj
  have := preservesBinaryProducts_of_preservesBinaryBiproducts (σp ⋙ Uj)
  have := Inserter.isClosedUnderLimitsOfShape_isIso_hom (J := Discrete WalkingPair) Uj (σp ⋙ Uj)
  exact HasBinaryBiproducts.of_hasBinaryProducts

end Category

section Enlargement

variable {X : Scheme.{u}} (σ : X ⟶ X)

private def enlargeLeftIso {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl) :
    FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl) ≅
      FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl) ⋙
        FiniteLocallyFreeSheaf.pullback (X.homOfLE h) :=
  (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι h))).symm ≪≫
    (FiniteLocallyFreeSheaf.pullbackComp (X.homOfLE h)
      (Scheme.Opens.ι I.support.compl)).symm

/-- The connection isomorphism restricted to the smaller pole complement. -/
def enlargeIso {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :=
  (enlargeLeftIso h).app E.sheaf ≪≫
    (FiniteLocallyFreeSheaf.pullback (X.homOfLE h)).mapIso E.iso ≪≫
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ)
      (enlargeLeftIso h).symm).app E.sheaf

/-- The arrow on the smaller pole complement is obtained by restricting the original arrow. -/
lemma enlargeIso_hom {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    let c := (eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k)
      (X.homOfLE_ι h))).symm ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp (X.homOfLE h) (Scheme.Opens.ι I.support.compl)).symm
    (enlargeIso σ h E).hom = c.hom.app E.sheaf ≫
      (FiniteLocallyFreeSheaf.pullback (X.homOfLE h)).map E.iso.hom ≫
      c.inv.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) := (rfl)

/-- The restricted connections intertwine `f` exactly when restriction along `X.homOfLE h`
identifies the two composites in the original intertwining square. -/
lemma enlarge_comm_iff {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    {E F : RelativeDifferenceConnection σ I} (f : E.sheaf ⟶ F.sheaf) :
    let R := FiniteLocallyFreeSheaf.pullback (X.homOfLE h)
    let U := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
    let V := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I'.support.compl)
    let S := FiniteLocallyFreeSheaf.pullback σ
    let A := enlargeIso σ h
    (A E).hom ≫ V.map (S.map f) = V.map f ≫ (A F).hom ↔
      R.map (E.iso.hom ≫ U.map (S.map f)) = R.map (U.map f ≫ F.iso.hom) := by
  simp only [CategoryTheory.Functor.map_comp]
  exact NatIso.naturality_conj_iff (enlargeLeftIso h)
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (enlargeLeftIso h).symm)
    ((FiniteLocallyFreeSheaf.pullback _).map E.iso.hom)
    ((FiniteLocallyFreeSheaf.pullback _).map F.iso.hom) f

-- enlarge_obj_iso and enlarge_map_hom compare dependent arrows on the original sheaves.
-- Their public types require the object projection to reduce.
/-- For `I'` whose support contains that of `I`, restrict the connection isomorphism
from `X ∖ V(I)` to `X ∖ V(I')`. -/
@[expose]
def enlarge {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ I' where
  obj E := mk E.sheaf (enlargeIso σ h E)
  map {E F} f := homMk f.hom.hom
    (by
      rw [mk_iso, mk_iso]
      exact (enlarge_comm_iff σ h (E := E) (F := F) f.hom.hom).mpr
        (congrArg (FiniteLocallyFreeSheaf.pullback (X.homOfLE h)).map (comm f)))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] lemma enlarge_obj_sheaf {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) : ((enlarge σ h).obj E).sheaf = E.sheaf := (rfl)

/-- Enlargement restricts the connection isomorphism along the inclusion of pole complements,
using the pullback composition comparison on the source and target sheaves. -/
@[simp] lemma enlarge_obj_iso {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((enlarge σ h).obj E).iso = enlargeIso σ h E := Iso.ext rfl

@[simp] lemma enlarge_map_hom {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((enlarge σ h).map f).hom.hom = f.hom.hom := (rfl)

instance enlarge_faithful {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl) :
    (enlarge σ h).Faithful where
  -- Enlargement preserves the underlying sheaf morphism definitionally.
  map_injective h' := hom_ext (congrArg (fun f ↦ f.hom.hom) h')

instance enlarge_additive {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl) :
    (enlarge σ h).Additive where
  map_add := hom_ext rfl

/-- Enlargement is full if restriction to the smaller open detects equal morphisms. -/
theorem enlarge_full_of_faithful {I' I : X.IdealSheafData}
    (h : I'.support.compl ≤ I.support.compl)
    [(FiniteLocallyFreeSheaf.pullback (X.homOfLE h)).Faithful] :
    (enlarge σ h).Full where
  map_surjective {E F} g := by
    let j := X.homOfLE h
    refine ⟨homMk g.hom.hom ((FiniteLocallyFreeSheaf.pullback j).map_injective ?_), hom_ext rfl⟩
    exact (enlarge_comm_iff σ h (E := E) (F := F) g.hom.hom).mp (comm g)

/-- Enlargement is full when the larger pole divisor is effective Cartier. -/
theorem enlarge_full {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (hI' : I'.IsEffectiveCartier) : (enlarge σ h).Full := by
  have := pullback_homOfLE_faithful_of_isEffectiveCartier h hI'
  exact enlarge_full_of_faithful σ h

/-- Fully faithful enlargement functor when `I'` is effective Cartier. -/
def fullyFaithfulEnlarge {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (hI' : I'.IsEffectiveCartier) :
    (enlarge σ h).FullyFaithful :=
  haveI := enlarge_full σ h hI'
  Functor.FullyFaithful.ofFullyFaithful _

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `I`. -/
abbrev enlargeMulLeft (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ ((compl_support_mul I J).le.trans inf_le_left)

/-- Enlargement to the common divisor `I * J` (representing `D₁ + D₂`) from `J`. -/
abbrev enlargeMulRight (I J : X.IdealSheafData) :
    RelativeDifferenceConnection σ J ⥤ RelativeDifferenceConnection σ (I * J) :=
  enlarge σ ((compl_support_mul I J).le.trans inf_le_right)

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

/-- Transport the connection along the square of pole complements and the equivariance square. -/
def pullbackIso {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :=
  let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
  (pullbackLeftIso h I).app E.sheaf ≪≫
    (FiniteLocallyFreeSheaf.pullback hU).mapIso E.iso ≪≫
    (Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (pullbackLeftIso h I).symm ≪≫
      Functor.isoWhiskerRight (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm
        (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl))).app E.sheaf

/-- The pulled-back arrow is transported along the two commutative squares. -/
lemma pullbackIso_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) (E : RelativeDifferenceConnection σ I) :
    let hU := h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le
    let c := (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
      ⟨Scheme.Hom.resLE_comp_ι h (I.compl_support_comap h).le⟩).symm
    (pullbackIso h hcomm I E).hom = c.hom.app E.sheaf ≫
      (FiniteLocallyFreeSheaf.pullback hU).map E.iso.hom ≫
      c.inv.app ((FiniteLocallyFreeSheaf.pullback σ).obj E.sheaf) ≫
      (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf) := (rfl)

/-- The pulled-back connections intertwine the pullback of `f` exactly when pullback along
`h.resLE` identifies the two composites in the original intertwining square. -/
lemma pullback_comm_iff {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E.sheaf ⟶ F.sheaf) :
    let R := FiniteLocallyFreeSheaf.pullback
      (h.resLE I.support.compl (I.comap h).support.compl (I.compl_support_comap h).le)
    let U := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
    let V := FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)
    let S := FiniteLocallyFreeSheaf.pullback σ
    let T := FiniteLocallyFreeSheaf.pullback σ'
    let H := FiniteLocallyFreeSheaf.pullback h
    let A := pullbackIso h hcomm I
    (A E).hom ≫ V.map (T.map (H.map f)) = V.map (H.map f) ≫ (A F).hom ↔
      R.map (E.iso.hom ≫ U.map (S.map f)) = R.map (U.map f ≫ F.iso.hom) := by
  simp only [CategoryTheory.Functor.map_comp]
  exact (NatIso.naturality_conj_iff (pullbackLeftIso h I)
      ((Functor.isoWhiskerLeft (FiniteLocallyFreeSheaf.pullback σ) (pullbackLeftIso h I).symm) ≪≫
        Functor.isoWhiskerRight (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).symm
          (FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι (I.comap h).support.compl)))
      ((FiniteLocallyFreeSheaf.pullback _).map E.iso.hom)
      ((FiniteLocallyFreeSheaf.pullback _).map F.iso.hom) f)

-- pullback_obj_iso and pullback_map_hom require the object projection to reduce in their types.
/-- Pullback of relative difference connections along an equivariant morphism `h : X' ⟶ X`
satisfying `h ≫ σ = σ' ≫ h`. -/
@[expose]
def pullback {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) :
    RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ' (I.comap h) where
  obj E := mk ((FiniteLocallyFreeSheaf.pullback h).obj E.sheaf) (pullbackIso h hcomm I E)
  map {E F} f := homMk ((FiniteLocallyFreeSheaf.pullback h).map f.hom.hom)
    (by
      rw [mk_iso, mk_iso]
      exact (pullback_comm_iff h hcomm I (E := E) (F := F) f.hom.hom).mpr
        (congrArg (FiniteLocallyFreeSheaf.pullback _).map (comm f)))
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
    ((pullback h hcomm I).obj E).iso = pullbackIso h hcomm I E := Iso.ext rfl

@[simp] lemma pullback_map_hom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((pullback h hcomm I).map f).hom.hom =
      (FiniteLocallyFreeSheaf.pullback h).map f.hom.hom := (rfl)

instance pullback_additive {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'} (h : X' ⟶ X)
    (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData) : (pullback h hcomm I).Additive where
  map_add := hom_ext ((FiniteLocallyFreeSheaf.pullback h).map_add)

/-- Base change of relative difference connections along `g : S' ⟶ S` for a scheme `X ⟶ B` with
`B`-endomorphism `σ`, using `X ×_B S' ⟶ X ×_B S`. -/
abbrev baseChange {B S S' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (g : S' ⟶ S)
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

/-- For a projection `π : Y ⟶ B` invariant under `σ : Y ⟶ Y` (`σ ≫ π = π`) and any finite
locally free sheaf `L` on `B`, the pullback `π^* L` carries a canonical relative difference
connection on `(Y, σ, I)`. -/
@[expose]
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
      R.mapIso ((pullbackComp σ π ≪≫
        eqToIso (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) hπ)).symm.app L) :=
  Iso.ext rfl

end Pullback

open Scheme.Opens (ι)

/-- The enlarged connection agrees with restriction of its isomorphism to a smaller open. -/
theorem enlargeIso_hom_eq_restrictOpenHom {X : Scheme.{u}} (σ : X ⟶ X)
    {I' I : X.IdealSheafData} (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeIso σ h E).hom = restrictOpenHom h E.iso.hom := by
  rw [enlargeIso_hom, restrictOpenHom_def]

/-- The pullback connection is obtained by pulling back its isomorphism on the complement
and transporting along the comparison for the equivariant square. -/
theorem pullbackIso_hom_eq_pullbackOpenHom {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
    (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h) (I : X.IdealSheafData)
    (E : RelativeDifferenceConnection σ I) :
    (pullbackIso h hcomm I E).hom = pullbackOpenHom h (I.compl_support_comap h).le E.iso.hom ≫
      (FiniteLocallyFreeSheaf.pullback (ι (I.comap h).support.compl)).map
        ((pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app E.sheaf) := by
  simp only [pullbackIso_hom, pullbackOpenHom_def, Category.assoc]

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
