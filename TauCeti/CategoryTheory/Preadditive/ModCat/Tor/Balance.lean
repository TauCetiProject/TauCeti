/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
Proposition 10.1 and Corollary 10.2. The balance comparison then specializes the generic bifunctor
balance of `TauCeti.CategoryTheory.Abelian.LeftDerived.Balance` (Weibel, *An Introduction to
Homological Algebra*, Theorem 2.7.2).
-/

public section

noncomputable section

open CategoryTheory Category Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The tensor product derived in the right module. Its first argument is the fixed left module. -/
def torRight (n : ℕ) : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  (tensor (C := C)).flip.leftDerivedLeft n

@[simp]
theorem torRight_obj (n : ℕ) (F : ModCat.{w} C) :
    (torRight n).obj F = (tensor.flip.obj F).leftDerived n :=
  (tensor (C := C)).flip.leftDerivedLeft_obj n F

/-- After identifying the slices, maps of left modules induce the left derived natural
transformation of the corresponding tensor map. -/
@[simp]
theorem torRight_map (n : ℕ) {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (torRight n).map f = eqToHom (torRight_obj n F) ≫
      NatTrans.leftDerived (tensor.flip.map f) n ≫ eqToHom (torRight_obj n F').symm :=
  (tensor (C := C)).flip.leftDerivedLeft_map n f

/-- The right-derived Tor bifunctor is additive in the left module. -/
instance (n : ℕ) : (torRight (C := C) n).Additive := by
  have := (tensor (C := C)).flip.additive_of_flip_obj
  exact inferInstanceAs ((tensor (C := C)).flip.leftDerivedLeft n).Additive

/-- For a fixed left module, the right-derived Tor functor is additive in the right module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((torRight n).obj F).Additive :=
  inferInstanceAs (((tensor (C := C)).flip.leftDerivedLeft n).obj F).Additive

private theorem tor_eq_leftDerivedLeft (n : ℕ) :
    tor (C := C) n = (tensor (C := C)).leftDerivedLeft n :=
  CategoryTheory.Functor.ext
    (fun G ↦ (tor_obj n G).trans ((tensor (C := C)).leftDerivedLeft_obj n G).symm)
    (fun G G' g ↦ by
      simp only [Functor.leftDerivedLeft_map, assoc]
      have hL : eqToHom ((tor_obj (C := C) n G).trans
            ((tensor (C := C)).leftDerivedLeft_obj n G).symm) ≫
          eqToHom ((tensor (C := C)).leftDerivedLeft_obj n G) = eqToHom (tor_obj n G) :=
        eqToHom_trans _ _
      have hR : eqToHom ((tensor (C := C)).leftDerivedLeft_obj n G').symm ≫
          eqToHom ((tor_obj (C := C) n G').trans
            ((tensor (C := C)).leftDerivedLeft_obj n G').symm).symm =
          eqToHom (tor_obj n G').symm := eqToHom_trans _ _
      rw [reassoc_of% hL, hR]
      exact (id_comp (NatTrans.leftDerived (tensor.map g) n)).symm.trans <|
        (congrArg (𝟙 _ ≫ ·) (comp_id (NatTrans.leftDerived (tensor.map g) n)).symm).trans <|
          congrArg₂ (fun a b ↦ a ≫ NatTrans.leftDerived (tensor.map g) n ≫ b)
            (eqToHom_refl ((tensor.obj G).leftDerived n) (tor_obj n G)).symm
            (eqToHom_refl ((tensor.obj G').leftDerived n) (tor_obj n G').symm).symm)

/-- The two partial derived functors of the coend tensor product agree naturally in both modules. -/
def torIsoTorRightFlip (n : ℕ) : tor (C := C) n ≅ (torRight n).flip :=
  eqToIso (tor_eq_leftDerivedLeft n) ≪≫
    (tensor (C := C)).leftDerivedBalanceNatIso (fun _ _ ↦ inferInstance)
      (fun _ _ ↦ inferInstance) n

/-- The Tor balance comparison is the partial-derived-functor comparison on the chosen
projective resolutions. -/
@[simp]
theorem torIsoTorRightFlip_app_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((torIsoTorRightFlip n).app G).app F =
      ProjectiveResolution.leftDerivedBalanceIso tensor
        (projectiveResolution G) (projectiveResolution F) n
        (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) ≪≫
          eqToIso (congrArg (Functor.obj · G) (torRight_obj n F)).symm := by
  apply Iso.ext
  change ((eqToIso (tor_eq_leftDerivedLeft (C := C) n)).hom.app G).app F ≫
      ((((tensor (C := C)).leftDerivedBalanceNatIso (fun _ _ ↦ inferInstance)
        (fun _ _ ↦ inferInstance) n).app G).app F).hom = _
  rw [Functor.leftDerivedBalanceNatIso_app_app]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  rfl

/-- Compute Tor using any projective resolution of the right module and tensoring it with the
fixed left module. -/
def torIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((tor n).obj G).obj F ≅ (((tensor.flip.obj F).mapHomologicalComplex
      (.down ℕ)).obj P.complex).homology n :=
  ((eqToIso (tor_eq_leftDerivedLeft n)).app G).app F ≪≫
    P.leftDerivedLeftIsoHomologyRight (tensor (C := C)) (fun _ _ ↦ inferInstance)
      (fun _ _ ↦ inferInstance) F n

/-- The right-resolution computation of Tor first applies balance and then computes the
derived functor on the chosen resolution. -/
theorem torIsoHomologyRight_hom {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    (F : ModCat.{w} C) (n : ℕ) :
    (torIsoHomologyRight P F n).hom =
      ((torIsoTorRightFlip n).hom.app G).app F ≫
        eqToHom (congrArg (Functor.obj · G) (torRight_obj n F)) ≫
        (P.isoLeftDerivedObj (tensor.flip.obj F) n).hom := by
  simp only [torIsoHomologyRight, torIsoTorRightFlip, Iso.trans_hom, Iso.app_hom,
    ProjectiveResolution.leftDerivedLeftIsoHomologyRight_hom]
  rfl

/-- A morphism of left modules acts on the right-resolution computation of Tor by the induced
map on the homology of the tensor complexes. -/
@[reassoc]
theorem torIsoHomologyRight_hom_naturality_left {G : ModCat.{w} Cᵒᵖ}
    (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F') (n : ℕ) :
    ((tor n).obj G).map f ≫ (torIsoHomologyRight P F' n).hom =
      (torIsoHomologyRight P F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (tensor.flip.map f) (.down ℕ)).app P.complex) n := by
  have hn := (((eqToIso (tor_eq_leftDerivedLeft (C := C) n)).hom.app G).naturality f)
  simp only [torIsoHomologyRight, Iso.trans_hom, Iso.app_hom, assoc]
  rw [reassoc_of% hn, P.leftDerivedLeftIsoHomologyRight_hom_naturality_left (tensor (C := C))
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) f n]

/-- A morphism of right modules acts on the right-resolution computation of Tor by the induced
map on homology for any lift to a map of projective resolutions. -/
@[reassoc]
theorem torIsoHomologyRight_hom_naturality_right {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (P : ProjectiveResolution G) (P' : ProjectiveResolution G') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (F : ModCat.{w} C) (n : ℕ) :
    ((tor n).map g).app F ≫ (torIsoHomologyRight P' F n).hom =
      (torIsoHomologyRight P F n).hom ≫ HomologicalComplex.homologyMap
        (((tensor.flip.obj F).mapHomologicalComplex (.down ℕ)).map φ) n := by
  have hn := NatTrans.congr_app ((eqToIso (tor_eq_leftDerivedLeft (C := C) n)).hom.naturality g) F
  simp only [NatTrans.comp_app] at hn
  simp only [torIsoHomologyRight, Iso.trans_hom, Iso.app_hom, assoc]
  rw [reassoc_of% hn, P.leftDerivedLeftIsoHomologyRight_hom_naturality_right g P' φ hφ
    (tensor (C := C)) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) F n]

/-- Positive-degree Tor vanishes when the right module is projective. -/
theorem isZero_tor_succ_of_projective_right (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective G] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) :=
  IsZero.of_iso ((tensor.flip.obj F).isZero_leftDerived_obj_projective_succ n G)
    (((torIsoTorRightFlip (n + 1)).app G).app F ≪≫
      eqToIso (congrArg (Functor.obj · G) (torRight_obj (n + 1) F)))

end TauCeti.ModCat
