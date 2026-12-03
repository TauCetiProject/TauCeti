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
  (tensor (C := C)).flip.eqToHom_comp_leftDerivedLeft_map n f

/-- The right-derived Tor bifunctor is additive in the left module. -/
instance (n : ℕ) : (torRight (C := C) n).Additive := by
  have := (tensor (C := C)).flip.additive_of_flip_obj
  exact inferInstanceAs ((tensor (C := C)).flip.leftDerivedLeft n).Additive

/-- For a fixed left module, the right-derived Tor functor is additive in the right module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((torRight n).obj F).Additive :=
  inferInstanceAs (((tensor (C := C)).flip.leftDerivedLeft n).obj F).Additive

/-- The two partial derived functors of the coend tensor product agree naturally in both modules. -/
def torIsoTorRightFlip (n : ℕ) : tor (C := C) n ≅ (torRight n).flip :=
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
  -- `torIsoTorRightFlip` is `tensor.leftDerivedBalanceNatIso`, whose leading `eqToIso` is
  -- `Iso.refl` since `tor` and `leftDerivedLeft` unfold definitionally to `leftDerived`.
  let lhs : ((tensor.obj G).leftDerived n).obj F ≅ ((torRight n).flip.obj G).obj F :=
    ((torIsoTorRightFlip n).app G).app F
  have h := (tensor (C := C)).leftDerivedBalanceNatIso_app_app (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) n G F
  change lhs = eqToIso rfl ≪≫
    ProjectiveResolution.leftDerivedBalanceIso tensor (projectiveResolution G)
      (projectiveResolution F) n (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) ≪≫
      eqToIso (congrArg (Functor.obj · G) (torRight_obj n F)).symm at h
  rw [eqToIso_refl, Iso.refl_trans] at h
  exact h

/-- Compute Tor using any projective resolution of the right module and tensoring it with the
fixed left module. -/
def torIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((tor n).obj G).obj F ≅ (((tensor.flip.obj F).mapHomologicalComplex
      (.down ℕ)).obj P.complex).homology n :=
  P.leftDerivedLeftIsoHomologyRight (tensor (C := C)) (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) F n

/-- The right-resolution computation of Tor first applies balance and then computes the
derived functor on the chosen resolution. -/
theorem torIsoHomologyRight_hom {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    (F : ModCat.{w} C) (n : ℕ) :
    (torIsoHomologyRight P F n).hom =
      ((torIsoTorRightFlip n).hom.app G).app F ≫
        eqToHom (congrArg (Functor.obj · G) (torRight_obj n F)) ≫
        (P.isoLeftDerivedObj (tensor.flip.obj F) n).hom :=
  P.leftDerivedLeftIsoHomologyRight_hom (tensor (C := C)) (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) F n

/-- A morphism of left modules acts on the right-resolution computation of Tor by the induced
map on the homology of the tensor complexes. -/
@[reassoc]
theorem torIsoHomologyRight_hom_naturality_left {G : ModCat.{w} Cᵒᵖ}
    (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F') (n : ℕ) :
    ((tor n).obj G).map f ≫ (torIsoHomologyRight P F' n).hom =
      (torIsoHomologyRight P F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (tensor.flip.map f) (.down ℕ)).app P.complex) n :=
  P.leftDerivedLeftIsoHomologyRight_hom_naturality_left (tensor (C := C))
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) f n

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
        (((tensor.flip.obj F).mapHomologicalComplex (.down ℕ)).map φ) n :=
  P.leftDerivedLeftIsoHomologyRight_hom_naturality_right g P' φ hφ
    (tensor (C := C)) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) F n

/-- Positive-degree Tor vanishes when the right module is projective. -/
theorem isZero_tor_succ_of_projective_right (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective G] (n : ℕ) : IsZero (((tor (n + 1)).obj G).obj F) :=
  (tensor (C := C)).isZero_leftDerivedLeft_succ_of_projective_right
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) G F n

end TauCeti.ModCat
