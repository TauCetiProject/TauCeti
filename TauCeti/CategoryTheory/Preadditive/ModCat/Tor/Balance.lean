/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Balance
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

/-!
# Computing Tor from a projective resolution of the right module

For an essentially small preadditive category, `Tor⁽ᶜ⁾ₙ(G, F)` can be computed using a
projective resolution of either the right module `G` or the left module `F`. The comparison
between the two partial derived functors is natural in both modules.

Tensoring with a projective preserves homology by the preservation of monomorphisms and
cokernels. This is the exactness used in Mitchell, *Rings with several objects*,
Proposition 10.1 and Corollary 10.2. The balance comparison then uses the two augmentations
of the total tensor complex, as in Weibel, *An Introduction to Homological Algebra*,
Theorem 2.7.2.
-/

public section

noncomputable section

open CategoryTheory Category Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The tensor product derived in the right module. Its first argument is the fixed left module. -/
def torRight (n : ℕ) : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj F := (tensor.flip.obj F).leftDerived n
  map f := NatTrans.leftDerived (tensor.flip.map f) n

@[simp]
theorem torRight_obj (n : ℕ) (F : ModCat.{w} C) :
    (torRight n).obj F = (tensor.flip.obj F).leftDerived n :=
  (rfl)

/-- After identifying the slices, maps of left modules induce the left derived natural
transformation of the corresponding tensor map. -/
@[simp]
theorem torRight_map (n : ℕ) {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (torRight n).map f = eqToHom (torRight_obj n F) ≫
      NatTrans.leftDerived (tensor.flip.map f) n ≫ eqToHom (torRight_obj n F').symm := by
  have hF := eqToHom_refl ((torRight n).obj F) (torRight_obj n F)
  have hF' := eqToHom_refl ((torRight n).obj F') (torRight_obj n F').symm
  simpa only [id_comp, comp_id] using!
    (congrArg₂ (fun a b ↦ a ≫ NatTrans.leftDerived (tensor.flip.map f) n ≫ b) hF hF').symm

/-- The right-derived Tor bifunctor is additive in the left module. -/
instance (n : ℕ) : (torRight (C := C) n).Additive where
  map_add := by
    have := (tensor (C := C)).flip.additive_of_flip_obj
    intro F F' f g
    simp only [torRight_map, Functor.map_add, NatTrans.leftDerived_add,
      Preadditive.comp_add, Preadditive.add_comp]

/-- For a fixed left module, the right-derived Tor functor is additive in the right module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((torRight n).obj F).Additive := by
  rw [torRight_obj]
  infer_instance

/-- The two partial derived functors of the coend tensor product agree naturally in both modules. -/
def torIsoTorRightFlip (n : ℕ) : tor (C := C) n ≅ (torRight n).flip := by
  let h₁ (F : ModCat.{w} C) [Projective F] : (tensor.flip.obj F).PreservesHomology := inferInstance
  let h₂ (G : ModCat.{w} Cᵒᵖ) [Projective G] : (tensor.obj G).PreservesHomology := inferInstance
  let e (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
      ((tor n).obj G).obj F ≅ ((torRight n).obj F).obj G :=
    ProjectiveResolution.leftDerivedBalanceIso tensor
      (projectiveResolution G) (projectiveResolution F) n h₁ h₂
  refine NatIso.ofComponents (fun G ↦ NatIso.ofComponents (e G) ?_) ?_
  · intro F F' f
    simpa [NatTrans.leftDerived_id] using!
      ProjectiveResolution.leftDerivedBalanceIso_hom_naturality tensor
        (projectiveResolution G) (projectiveResolution F) n h₁ h₂
        (projectiveResolution G) (projectiveResolution F') (𝟙 G) f
  · intro G G' g
    apply NatTrans.ext
    funext F
    simpa [NatTrans.leftDerived_id] using!
      ProjectiveResolution.leftDerivedBalanceIso_hom_naturality tensor
        (projectiveResolution G) (projectiveResolution F) n h₁ h₂
        (projectiveResolution G') (projectiveResolution F) g (𝟙 F)

/-- The Tor balance comparison is the partial-derived-functor comparison on the chosen
projective resolutions. -/
@[simp]
theorem torIsoTorRightFlip_app_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((torIsoTorRightFlip n).app G).app F =
      ProjectiveResolution.leftDerivedBalanceIso tensor
        (projectiveResolution G) (projectiveResolution F) n
        (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) ≪≫
          eqToIso (congrArg (Functor.obj · G) (torRight_obj n F)).symm := by
  have h := eqToIso_refl (X := ((tensor.flip.obj F).leftDerived n).obj G)
    (congrArg (Functor.obj · G) (torRight_obj n F)).symm
  simpa only [Iso.trans_refl] using!
    (congrArg (((torIsoTorRightFlip n).app G).app F ≪≫ ·) h).symm

/-- Compute Tor using any projective resolution of the right module and tensoring it with the
fixed left module. -/
def torIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((tor n).obj G).obj F ≅ (((tensor.flip.obj F).mapHomologicalComplex
      (.down ℕ)).obj P.complex).homology n :=
  ((torIsoTorRightFlip n).app G).app F ≪≫ P.isoLeftDerivedObj (tensor.flip.obj F) n

/-- The right-resolution computation of Tor first applies balance and then computes the
derived functor on the chosen resolution. -/
theorem torIsoHomologyRight_hom {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    (F : ModCat.{w} C) (n : ℕ) :
    (torIsoHomologyRight P F n).hom =
      ((torIsoTorRightFlip n).hom.app G).app F ≫
        eqToHom (congrArg (Functor.obj · G) (torRight_obj n F)) ≫
        (P.isoLeftDerivedObj (tensor.flip.obj F) n).hom := by
  simp [torIsoHomologyRight, torRight, Iso.app_hom]
  rfl

/-- A morphism of left modules acts on the right-resolution computation of Tor by the induced
map on the homology of the tensor complexes. -/
@[reassoc]
theorem torIsoHomologyRight_hom_naturality_left {G : ModCat.{w} Cᵒᵖ}
    (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F') (n : ℕ) :
    ((tor n).obj G).map f ≫ (torIsoHomologyRight P F' n).hom =
      (torIsoHomologyRight P F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (tensor.flip.map f) _).app P.complex) n := by
  let e := ((torIsoTorRightFlip n).app G).hom
  let i := P.isoLeftDerivedObj (tensor.flip.obj F) n
  let i' := P.isoLeftDerivedObj (tensor.flip.obj F') n
  calc
    _ = ((tor n).obj G).map f ≫ e.app F' ≫ i'.hom := rfl
    _ = e.app F ≫ ((torRight n).flip.obj G).map f ≫ i'.hom := e.naturality_assoc f i'.hom
    _ = e.app F ≫ i.hom ≫ _ :=
      congrArg (e.app F ≫ ·) (P.leftDerived_app_comp_isoLeftDerivedObj_hom (tensor.flip.map f) n)
    _ = _ := (assoc _ _ _).symm

/-- Compute `Tor_n(G, -)` with a projective resolution `P` of the right module `G`: the left
module `F` goes to the homology of the complex `P ⊗_C F`, naturally in `F`. -/
@[expose, simps! hom_app]
def torObjIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (n : ℕ) :
    (tor n).obj G ≅ ((tensor.mapHomologicalComplex _).obj P.complex).asFunctor ⋙
      HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents (fun F ↦ torIsoHomologyRight P F n)
    (fun f ↦ torIsoHomologyRight_hom_naturality_left P f n)

/-- A morphism of right modules acts on the right-resolution computation of Tor by the induced
map on homology for any lift to a map of projective resolutions. -/
@[reassoc]
theorem torIsoHomologyRight_hom_naturality_right {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (P : ProjectiveResolution G) (P' : ProjectiveResolution G') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (F : ModCat.{w} C) (n : ℕ) :
    ((tor n).map g).app F ≫ (torIsoHomologyRight P' F n).hom =
      (torIsoHomologyRight P F n).hom ≫ HomologicalComplex.homologyMap
        (((tensor.flip.obj F).mapHomologicalComplex _).map φ) n := by
  let e := (torIsoTorRightFlip (C := C) n).hom
  let i := P.isoLeftDerivedObj (tensor.flip.obj F) n
  let i' := P'.isoLeftDerivedObj (tensor.flip.obj F) n
  have h := NatTrans.congr_app (e.naturality g) F
  simp only [NatTrans.comp_app] at h
  calc
    _ = ((tor n).map g).app F ≫ (e.app G').app F ≫ i'.hom := rfl
    _ = (e.app G).app F ≫ ((torRight n).flip.map g).app F ≫ i'.hom := (reassoc_of% h) i'.hom
    _ = (e.app G).app F ≫ i.hom ≫ _ :=
      congrArg ((e.app G).app F ≫ ·)
        (ProjectiveResolution.isoLeftDerivedObj_hom_naturality g P P' φ hφ (tensor.flip.obj F) n)
    _ = _ := (assoc _ _ _).symm

/-- Positive-degree Tor vanishes when the right module is projective. -/
theorem isZero_tor_succ_of_projective_right (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective G] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) :=
  IsZero.of_iso ((tensor.flip.obj F).isZero_leftDerived_obj_projective_succ n G)
    (((torIsoTorRightFlip (n + 1)).app G).app F)

end TauCeti.ModCat
