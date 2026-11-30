/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import TauCeti.CategoryTheory.Limits.FinallySmall
public import TauCeti.CategoryTheory.Sites.Point.Basic
public import TauCeti.CategoryTheory.Sites.Point.Category

/-!
# Fibres of pullback and direct-image sheaves, and left exactness of pullback

For a continuous functor `F : (C, J) ⥤ (D, K)` and points `Φ` of `(D, K)` and `Ψ` of `(C, J)` with
`e : F ⋙ Φ.fiber ≅ Ψ.fiber`:

* `Point.skyscraperSheafFunctorCompSheafPushforwardContinuousIso` and
  `Point.sheafPullbackCompSheafFiberIso` identify stalks of `F^* G` at `Φ` with stalks of `G` at
  `Ψ` (with action on germs `Point.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app`,
  `Point.unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app`), without assuming
  `RepresentablyFlat F` or `CoverPreserving J K F`.
* When `F` is representably flat and cover-preserving, `Point.comapIsoOfFiberIso` yields
  `Φ.comap F hF ≅ Ψ` and `Point.sheafPullbackCompSheafFiberIso_eq_sheafFiberComapIso` compares
  with Mathlib's `sheafFiberComapIso`.
* A fibre map `η : Ψ.fiber ⟶ F ⋙ Φ.fiber` induces `Point.sheafPushforwardCompSheafFiber`, a
  natural map from the `Ψ`-stalk of the direct image `F_* S` to the `Φ`-stalk of `S`. It takes
  the germ of a section over `U` to its germ over `F.obj U`
  (`Point.toSheafFiber_sheafPushforwardCompSheafFiber_app`), is compatible with composition of
  site functors, natural transformations of site functors and the identity site functor
  (`Point.sheafPushforwardCompSheafFiber_comp_app`,
  `Point.sheafPushforwardCompSheafFiber_precompose_app`,
  `Point.sheafPushforwardCompSheafFiber_id_app`), and for `η = e.inv` it is the inverse of
  `Point.sheafPullbackCompSheafFiberIso` followed by the stalk of the adjunction counit
  (`Point.sheafPushforwardCompSheafFiber_app_eq_inv_app_comp_map_counit`).
* `Functor.preservesFiniteLimits_sheafPullback_of_jointlyReflectIsomorphisms` deduces left
  exactness of `F.sheafPullback A J K` in an `AB5` category from a conservative family of points.

## References

* A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IV, §3.2 and §6.2.
-/

public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory

namespace GrothendieckTopology.Point

section Comap

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : Point.{w} K) (F : C ⥤ D) {Ψ : Point.{w} J}

section Skyscraper

variable (e : F ⋙ Φ.fiber ≅ Ψ.fiber) (A : Type*) [Category* A] [HasProducts.{w} A]
  [F.IsContinuous J K]

/-- Given a continuous functor `F : C ⥤ D` between sites `(C, J)` and `(D, K)`, points `Φ` of
`(D, K)` and `Ψ` of `(C, J)`, and a natural isomorphism `e : F ⋙ Φ.fiber ≅ Ψ.fiber`, pushing
forward skyscraper sheaves at `Φ` along `F` yields skyscraper sheaves at `Ψ`. -/
noncomputable def skyscraperSheafFunctorCompSheafPushforwardContinuousIso :
    Φ.skyscraperSheafFunctor ⋙ F.sheafPushforwardContinuous A J K ≅
      Ψ.skyscraperSheafFunctor :=
  NatIso.ofComponents
    (fun M ↦
      let α := Functor.isoWhiskerRight (NatIso.op e.symm) (piConst.obj M)
      { hom := ⟨α.hom⟩
        inv := ⟨α.inv⟩
        hom_inv_id := by ext : 1; exact α.hom_inv_id
        inv_hom_id := by ext : 1; exact α.inv_hom_id })
    (fun {M N} f ↦ by
      ext X
      exact ((piConst.map f).naturality (e.inv.app X.unop).op).symm)

@[simp]
lemma skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π
    (M : A) (X : C) (y : Ψ.fiber.obj X) :
    ((Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A).hom.app M).hom.app
        (op X) ≫ Pi.π (fun (_ : Ψ.fiber.obj X) ↦ M) y =
      Pi.π (fun (_ : Φ.fiber.obj (F.obj X)) ↦ M) (e.inv.app X y) :=
  (Pi.map'_comp_π _ _ y).trans (Category.comp_id _)

-- Explicit: `@[reassoc]` leaves the four `_assoc` lemmas left-associated across `Point` `def`s.
@[simp]
lemma skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π_assoc
    (M : A) (X : C) (y : Ψ.fiber.obj X) {Z : A} (h : M ⟶ Z) :
    ((Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A).hom.app M).hom.app
        (op X) ≫ Pi.π (fun (_ : Ψ.fiber.obj X) ↦ M) y ≫ h =
      Pi.π (fun (_ : Φ.fiber.obj (F.obj X)) ↦ M) (e.inv.app X y) ≫ h := by
  erw [← Category.assoc,
    Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π]
  rfl

@[simp]
lemma skyscraperSheafFunctorCompSheafPushforwardContinuousIso_inv_app_hom_app_π
    (M : A) (X : C) (x : Φ.fiber.obj (F.obj X)) :
    ((Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A).inv.app M).hom.app
        (op X) ≫ Pi.π (fun (_ : Φ.fiber.obj (F.obj X)) ↦ M) x =
      Pi.π (fun (_ : Ψ.fiber.obj X) ↦ M) (e.hom.app X x) :=
  (Pi.map'_comp_π _ _ x).trans (Category.comp_id _)

@[simp]
lemma skyscraperSheafFunctorCompSheafPushforwardContinuousIso_inv_app_hom_app_π_assoc
    (M : A) (X : C) (x : Φ.fiber.obj (F.obj X)) {Z : A} (h : M ⟶ Z) :
    ((Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A).inv.app M).hom.app
        (op X) ≫ Pi.π (fun (_ : Φ.fiber.obj (F.obj X)) ↦ M) x ≫ h =
      Pi.π (fun (_ : Ψ.fiber.obj X) ↦ M) (e.hom.app X x) ≫ h := by
  erw [← Category.assoc,
    Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso_inv_app_hom_app_π]
  rfl

variable [HasColimitsOfSize.{w, w} A] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- When `F : (C, J) ⥤ (D, K)` is continuous and `e : F ⋙ Φ.fiber ≅ Ψ.fiber`, taking the stalk at
`Φ` after sheaf pullback along `F` is naturally isomorphic to taking the stalk at `Ψ`. -/
noncomputable def sheafPullbackCompSheafFiberIso :
    F.sheafPullback A J K ⋙ Φ.sheafFiber ≅ Ψ.sheafFiber :=
  ((conjugateIsoEquiv ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
    Ψ.skyscraperSheafAdjunction).symm
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A)).symm

@[simp]
lemma conjugateEquiv_sheafPullbackCompSheafFiberIso_inv :
    conjugateEquiv ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
      Ψ.skyscraperSheafAdjunction (Φ.sheafPullbackCompSheafFiberIso F e A).inv =
      (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso F e A).hom := by
  simp [sheafPullbackCompSheafFiberIso]

/-- Under the inverse of `sheafPullbackCompSheafFiberIso`, the germ at `Ψ` of a section of `G` over
`X` maps to the germ at `Φ` of its pullback along the adjunction unit. -/
@[simp]
lemma toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app
    (G : Sheaf J A) (X : C) (y : Ψ.fiber.obj X) :
    Ψ.toPresheafFiber X y G.obj ≫ (Φ.sheafPullbackCompSheafFiberIso F e A).inv.app G =
      ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) (e.inv.app X y) ((F.sheafPullback A J K).obj G).obj := by
  have h := unit_conjugateEquiv ((F.sheafAdjunctionContinuous A J K).comp
    Φ.skyscraperSheafAdjunction) Ψ.skyscraperSheafAdjunction
    (Φ.sheafPullbackCompSheafFiberIso F e A).inv G
  rw [conjugateEquiv_sheafPullbackCompSheafFiberIso_inv] at h
  let α : Ψ.presheafFiber.obj G.obj ⟶ (F.sheafPullback A J K ⋙ Φ.sheafFiber).obj G :=
    (Φ.sheafPullbackCompSheafFiberIso F e A).inv.app G
  let idΦ : Φ.presheafFiber.obj ((F.sheafPullback A J K).obj G).obj ⟶
      (F.sheafPullback A J K ⋙ Φ.sheafFiber).obj G := 𝟙 _
  have hrhs : (Ψ.skyscraperSheafAdjunction.unit.app G ≫ Ψ.skyscraperSheafFunctor.map α).hom =
      Ψ.skyscraperPresheafHomEquiv α := by
    rw [← Ψ.skyscraperSheafAdjunction.homEquiv_unit G _ α]
    exact Ψ.skyscraperSheafAdjunction_homEquiv_apply_hom α
  have hlhs : (Φ.skyscraperSheafAdjunction.unit.app ((F.sheafPullback A J K).obj G)).hom =
      Φ.skyscraperPresheafHomEquiv idΦ := by
    rw [← Φ.skyscraperSheafAdjunction.homEquiv_id ((F.sheafPullback A J K).obj G)]
    exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom idΦ
  have h1 := congrArg (fun f : G ⟶ _ ↦ f.hom.app (op X) ≫ Pi.π _ y) h.symm
  -- `erw` crosses the semireducible `Point.sheafFiber` / `Point.skyscraperSheafFunctor` boundaries.
  erw [hrhs, Ψ.skyscraperPresheafHomEquiv_app_π] at h1
  refine h1.trans ?_
  simp only [Adjunction.comp_unit_app]
  erw [Category.assoc,
    Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π, Category.assoc]
  congr 1
  erw [congrArg (·.app (op (F.obj X))) hlhs, Φ.skyscraperPresheafHomEquiv_app_π, Category.comp_id]
  rfl

@[simp]
lemma toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app_assoc
    (G : Sheaf J A) (X : C) (y : Ψ.fiber.obj X) {Z : A}
    (h : Φ.sheafFiber.obj ((F.sheafPullback A J K).obj G) ⟶ Z) :
    Ψ.toPresheafFiber X y G.obj ≫ (Φ.sheafPullbackCompSheafFiberIso F e A).inv.app G ≫ h =
      ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) (e.inv.app X y) ((F.sheafPullback A J K).obj G).obj ≫ h := by
  erw [← Category.assoc, Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app, Category.assoc]
  rfl

/-- Under `sheafPullbackCompSheafFiberIso`, the germ at `Φ` of the pullback of a section of `G`
over `X` along the adjunction unit maps to its germ at `Ψ`. -/
@[simp]
lemma unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app
    (G : Sheaf J A) (X : C) (x : Φ.fiber.obj (F.obj X)) :
    ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback A J K).obj G).obj ≫
          (Φ.sheafPullbackCompSheafFiberIso F e A).hom.app G =
      Ψ.toPresheafFiber X (e.hom.app X x) G.obj := by
  have h := Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app_assoc F e A G X
    (e.hom.app X x) ((Φ.sheafPullbackCompSheafFiberIso F e A).hom.app G)
  rw [Iso.hom_inv_id_app_apply] at h
  erw [← h, (Φ.sheafPullbackCompSheafFiberIso F e A).inv_hom_id_app G, Category.comp_id]

@[simp]
lemma unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app_assoc
    (G : Sheaf J A) (X : C) (x : Φ.fiber.obj (F.obj X)) {Z : A} (h : Ψ.sheafFiber.obj G ⟶ Z) :
    ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X) ≫
        Φ.toPresheafFiber (F.obj X) x ((F.sheafPullback A J K).obj G).obj ≫
          (Φ.sheafPullbackCompSheafFiberIso F e A).hom.app G ≫ h =
      Ψ.toPresheafFiber X (e.hom.app X x) G.obj ≫ h := by
  rw [← Φ.unit_toPresheafFiber_sheafPullbackCompSheafFiberIso_hom_app]
  symm
  erw [Category.assoc, Category.assoc]
  rfl

end Skyscraper

variable [RepresentablyFlat F] (hF : CoverPreserving J K F)

/-- When `F ⋙ Φ.fiber ≅ Ψ.fiber`, the inverse image point `Φ.comap F hF` is isomorphic to `Ψ`. -/
def comapIsoOfFiberIso (e : F ⋙ Φ.fiber ≅ Ψ.fiber) :
    letI := initiallySmall_elements_of_iso.{w} e
    Φ.comap F hF ≅ Ψ :=
  letI := initiallySmall_elements_of_iso.{w} e
  isoMk e.symm

@[simp]
lemma comapIsoOfFiberIso_hom_hom (e : F ⋙ Φ.fiber ≅ Ψ.fiber) :
    let := initiallySmall_elements_of_iso.{w} e
    (comapIsoOfFiberIso Φ F hF e).hom.hom = e.inv :=
  letI := initiallySmall_elements_of_iso.{w} e
  isoMk_hom_hom (Φ₁ := Φ.comap F hF) (Φ₂ := Ψ) e.symm

@[simp]
lemma comapIsoOfFiberIso_inv_hom (e : F ⋙ Φ.fiber ≅ Ψ.fiber) :
    let := initiallySmall_elements_of_iso.{w} e
    (comapIsoOfFiberIso Φ F hF e).inv.hom = e.hom :=
  letI := initiallySmall_elements_of_iso.{w} e
  isoMk_inv_hom (Φ₁ := Φ.comap F hF) (Φ₂ := Ψ) e.symm

/-- When `F` is representably flat and cover-preserving, `sheafPullbackCompSheafFiberIso` agrees
with Mathlib's `sheafFiberComapIso` composed with `sheafFiberIso (comapIsoOfFiberIso ...)`. -/
lemma sheafPullbackCompSheafFiberIso_eq_sheafFiberComapIso (e : F ⋙ Φ.fiber ≅ Ψ.fiber)
    (A : Type*) [Category* A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]
    [F.IsContinuous J K] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    let := initiallySmall_elements_of_iso.{w} e
    Φ.sheafPullbackCompSheafFiberIso F e A =
      (Φ.sheafFiberComapIso F hF A).symm ≪≫ sheafFiberIso (Φ.comapIsoOfFiberIso F hF e) A := by
  let := initiallySmall_elements_of_iso.{w} e
  let e₀ : F ⋙ Φ.fiber ≅ (Φ.comap F hF).fiber := Iso.refl _
  have hrefl : Φ.sheafPullbackCompSheafFiberIso F (Ψ := Φ.comap F hF) e₀ A =
      (Φ.sheafFiberComapIso F hF A).symm := by
    refine Iso.symm_eq_iff.mp (Iso.ext ((conjugateEquiv
      ((F.sheafAdjunctionContinuous A J K).comp Φ.skyscraperSheafAdjunction)
      (Φ.comap F hF).skyscraperSheafAdjunction).injective ?_))
    simp only [Iso.symm_hom, Iso.symm_inv, conjugateEquiv_sheafPullbackCompSheafFiberIso_inv,
      sheafFiberComapIso, conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply]
    ext M ⟨X⟩; apply Pi.hom_ext; intro x
    erw [Φ.skyscraperSheafFunctorCompSheafPushforwardContinuousIso_hom_app_hom_app_π,
      Category.id_comp]
    rfl
  refine Iso.symm_eq_iff.mp (Iso.ext ?_)
  ext G : 2
  refine Ψ.presheafFiber_hom_ext fun X y ↦ ?_
  have h0 := Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app F
    (Ψ := Φ.comap F hF) e₀ A G X (e.inv.app X y)
  rw [hrefl] at h0
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, sheafFiberIso_inv]
  erw [Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app, ← h0]
  symm
  erw [NatTrans.comp_app, Functor.whiskerLeft_app, Hom.presheafFiber_app,
    Ψ.toPresheafFiber_presheafFiberDesc_assoc _ _ X y, comapIsoOfFiberIso_hom_hom]
  rfl

end Comap

section DirectImage

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : Point.{w} K) (F : C ⥤ D) {Ψ : Point.{w} J}
  (η : Ψ.fiber ⟶ F ⋙ Φ.fiber) (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]
  [F.IsContinuous J K]

/-- The presheaf-level stalk map underlying `Point.sheafPushforwardCompSheafFiber`. -/
private noncomputable def presheafPushforwardCompPresheafFiber :
    (Functor.whiskeringLeft _ _ A).obj F.op ⋙ Ψ.presheafFiber ⟶ Φ.presheafFiber where
  app P := Ψ.presheafFiberDesc (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) P) <| by
    intro U V a x
    -- Restriction along `a` in the direct image is restriction along `F.map a` in `P`.
    refine (Φ.toPresheafFiber_w (F.map a) (η.app U x) P).trans ?_
    congr 1
    exact (ConcreteCategory.congr_hom (η.naturality a) x).symm
  naturality P Q g := Ψ.presheafFiber_hom_ext fun U y ↦ by simp

/-- A map from the fibre of `Ψ` to the fibre of `Φ` after `F` induces a natural map from the
`Ψ`-stalk of a direct image to the `Φ`-stalk of the original sheaf. -/
noncomputable def sheafPushforwardCompSheafFiber :
    F.sheafPushforwardContinuous A J K ⋙ Ψ.sheafFiber ⟶ Φ.sheafFiber :=
  Functor.whiskerLeft (sheafToPresheaf K A) (presheafPushforwardCompPresheafFiber Φ F η A)

/-- On germs, the stalk map takes the section over `U` to its germ over `F.obj U` at the
image of the chosen fibre element. -/
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S =
        Φ.toSheafFiber (F.obj U) (η.app U y) S :=
  Ψ.toPresheafFiber_presheafFiberDesc (P := F.op ⋙ S.obj)
    (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) S.obj) (by intros; simp) U y

-- Explicit: `@[reassoc]` would give the right side the source of the left side, the sections of
-- the direct image over `U`, so later rewrites on the right side would not match.
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) {Z : A} (h : Φ.sheafFiber.obj S ⟶ Z) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S ≫ h =
        Φ.toSheafFiber (F.obj U) (η.app U y) S ≫ h :=
  Ψ.toPresheafFiber_presheafFiberDesc_assoc (P := F.op ⋙ S.obj)
    (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) S.obj) (by intros; simp) U y h

/-- When the fibre map is the inverse of a comparison isomorphism, the direct-image stalk
map is the inverse-image stalk comparison followed by the stalk of the adjunction counit. -/
theorem sheafPushforwardCompSheafFiber_app_eq_inv_app_comp_map_counit
    [HasProducts.{w} A] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    (e : F ⋙ Φ.fiber ≅ Ψ.fiber)
    (S : Sheaf K A) :
    (Φ.sheafPushforwardCompSheafFiber F e.inv A).app S =
      (Φ.sheafPullbackCompSheafFiberIso F e A).inv.app
        ((F.sheafPushforwardContinuous A J K).obj S) ≫
          Φ.sheafFiber.map ((F.sheafAdjunctionContinuous A J K).counit.app S) := by
  let adj := F.sheafAdjunctionContinuous A J K
  refine Ψ.sheafFiber_hom_ext fun U y ↦ ?_
  have h := congrArg (fun g ↦ g.hom.app (op U)) (adj.right_triangle_components S)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    NatTrans.comp_app, NatTrans.id_app, Functor.sheafPushforwardContinuous_map_hom_app] at h
  -- The germ rule of `sheafPullbackCompSheafFiberIso` is stated with `Point.toPresheafFiber`;
  -- `Point.toSheafFiber` is that map with its target written through `Point.sheafFiber`.
  have hinv : Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPullbackCompSheafFiberIso F e A).inv.app
        ((F.sheafPushforwardContinuous A J K).obj S) ≫ Φ.sheafFiber.map (adj.counit.app S) =
      (adj.unit.app ((F.sheafPushforwardContinuous A J K).obj S)).hom.app (op U) ≫
        Φ.toSheafFiber (F.obj U) (e.inv.app U y)
          ((F.sheafPushforwardContinuous A J K ⋙ F.sheafPullback A J K).obj S) ≫
            Φ.sheafFiber.map (adj.counit.app S) :=
    Φ.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app_assoc F e A _ U y _
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app, hinv]
  -- The unit and counit components compose through the sections of the direct image over `U`,
  -- which are the sections of `S` over `F.obj U` only after unfolding the direct image, so the
  -- triangle identity is applied as a term rather than by rewriting.
  exact ((congrArg (_ ≫ ·) (Φ.toSheafFiber_naturality _ _ _)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans (Category.id_comp _))).symm

/-- Restriction to the final stalk along a composite is restriction along its two factors. -/
theorem sheafPushforwardCompSheafFiber_comp_app
    {E : Type*} [Category* E] {L : GrothendieckTopology E}
    (Ξ : Point.{w} L) (G : D ⥤ E) [G.IsContinuous K L]
    (θ : Φ.fiber ⟶ G ⋙ Ξ.fiber) (S : Sheaf L A) :
    letI := Functor.isContinuous_comp F G J K L
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousComp F G A J K L).hom.app S) ≫
        (Ξ.sheafPushforwardCompSheafFiber (F ⋙ G)
          (η ≫ Functor.whiskerLeft F θ ≫ (Functor.associator F G Ξ.fiber).inv) A).app S =
      (Φ.sheafPushforwardCompSheafFiber F η A).app
          ((G.sheafPushforwardContinuous A K L).obj S) ≫
        (Ξ.sheafPushforwardCompSheafFiber G θ A).app S := by
  let := Functor.isContinuous_comp F G J K L
  refine Ψ.sheafFiber_hom_ext fun U x ↦ ?_
  rw [toSheafFiber_naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc,
    toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousComp_hom_app_hom_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app]
  -- The identity is taken in the sections of the direct image along `F ⋙ G` over `U`.
  exact Category.id_comp _

/-- Replacing the site functor by a natural transformation transports the chosen fibre
elements by that transformation. -/
theorem sheafPushforwardCompSheafFiber_precompose_app
    {F' : C ⥤ D} [F'.IsContinuous J K] (α : F ⟶ F') (S : Sheaf K A) :
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousNatTrans α A J K).app S) ≫
        (Φ.sheafPushforwardCompSheafFiber F η A).app S =
      (Φ.sheafPushforwardCompSheafFiber F' (η ≫ Functor.whiskerRight α Φ.fiber) A).app S := by
  refine Ψ.sheafFiber_hom_ext fun U y ↦ ?_
  rw [toSheafFiber_naturality_assoc, toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app,
    NatTrans.op_app, NatTrans.comp_app]
  -- Restriction along `α.app U` starts in the sections of the direct image along `F'` over `U`.
  exact Φ.toSheafFiber_w (α.app U) (η.app U y) S

/-- Along the identity site functor, the stalk map for a morphism of points `f` is the stalk map
`Point.Hom.sheafFiber f`, once the direct image is identified with the sheaf itself. -/
theorem sheafPushforwardCompSheafFiber_id_app {Φ₁ Φ₂ : Point.{w} J} (f : Φ₁ ⟶ Φ₂)
    (S : Sheaf J A) :
    (Φ₁.sheafPushforwardCompSheafFiber (𝟭 C) (f.hom ≫ (Functor.leftUnitor Φ₁.fiber).inv) A).app S =
      Φ₂.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) ≫
        (Hom.sheafFiber f).app S := by
  refine Φ₂.sheafFiber_hom_ext (S := (Functor.sheafPushforwardContinuous (𝟭 C) A J J).obj S)
    fun U y ↦ ?_
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app, toSheafFiber_naturality_assoc]
  dsimp only [Functor.id_obj]
  rw [Hom.toSheafFiber_sheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousId_hom_app_hom_app, NatTrans.comp_app,
    Functor.leftUnitor_inv_app]
  -- The identity is taken in the sections of the direct image along `𝟭 C` over `U`.
  exact (Category.id_comp _).symm

/-- Along the identity site functor and the identity fibre map, the stalk map is the stalk of
the identification of the direct image with the sheaf itself. -/
@[simp]
theorem sheafPushforwardCompSheafFiber_leftUnitor_inv_app (Θ : Point.{w} J) (S : Sheaf J A) :
    (Θ.sheafPushforwardCompSheafFiber (𝟭 C) (Functor.leftUnitor Θ.fiber).inv A).app S =
      Θ.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) := by
  simpa using Θ.sheafPushforwardCompSheafFiber_id_app A (𝟙 Θ) S

end DirectImage

end GrothendieckTopology.Point

namespace Functor

/-- **Left exactness of sheaf pullback from conservative points.** Let `F : (C, J) ⥤ (D, K)` be a
continuous functor admitting a sheaf pullback into an `AB5` category `A`. If `Φ : ι → Point.{w} K`
is a family of points whose sheaf fibre functors in `A` jointly reflect isomorphisms, and each
`F ⋙ (Φ i).fiber` is isomorphic to `(Ψ i).fiber` for a point `Ψ i` of `(C, J)`, then
`F.sheafPullback A J K` preserves finite limits. -/
lemma preservesFiniteLimits_sheafPullback_of_jointlyReflectIsomorphisms
    {C D : Type*} [Category* C] [Category* D] [LocallySmall.{w} C] [LocallySmall.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    {A : Type*} [Category* A] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [HasFiniteLimits A] [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A]
    {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{w} K)
    (Ψ : ι → GrothendieckTopology.Point.{w} J)
    (e : ∀ i, F ⋙ (Φ i).fiber ≅ (Ψ i).fiber)
    (hΦ : JointlyReflectIsomorphisms fun i ↦ (Φ i).sheafFiber (A := A)) :
    PreservesFiniteLimits (F.sheafPullback A J K) where
  preservesFiniteLimits _ _ _ := ⟨fun {_} ↦
    { preserves {_} hc :=
        ⟨hΦ.jointlyReflectsLimit fun i ↦
          IsLimit.mapConeEquiv ((Φ i).sheafPullbackCompSheafFiberIso F (e i) A).symm
            (isLimitOfPreserves (Ψ i).sheafFiber hc)⟩ }⟩

end Functor

end CategoryTheory
