/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# A local criterion for a right adjoint in a bicategory

Let `f : Y ⟶ X` be a 1-morphism of a bicategory. Suppose that postcomposition with `f` has a
right adjoint `GX` on the hom-category `X ⟶ X` and a right adjoint `GZ` on `Z ⟶ X`. Put
`g = GX (𝟙 X)`, with counit component `ε : g ≫ f ⟶ 𝟙 X`. For `h : Z ⟶ X`, the map `h ◁ ε` has a
transpose `h ≫ g ⟶ GZ h`, natural in `h`. If `f` has a right adjoint in the bicategory, then all
these transposes are isomorphisms. Conversely, if `Z = Y` and the transpose at `h = f` is an
isomorphism, then `g` is a right adjoint of `f` with counit `ε`.

## Main results

* `CategoryTheory.Bicategory.counitTranspose`: the natural transformation
  `postcomp Z g ⟶ GZ` given by the transposes of `h ◁ ε`.
* `CategoryTheory.Bicategory.counitTranspose_app`: its components.
* `CategoryTheory.Bicategory.isIso_counitTranspose`: it is an isomorphism when `f` has a
  bicategorical right adjoint.
* `CategoryTheory.Bicategory.adjunctionOfIsIsoCounitTranspose`: the adjunction `f ⊣ GX (𝟙 X)`
  when the component at `f` is an isomorphism.
* `CategoryTheory.Bicategory.isLeftAdjoint_iff_isIso_counitTranspose_app`: if postcomposition with
  `f` has right adjoints on `X ⟶ X` and `Y ⟶ X`, then `f` has a bicategorical right adjoint exactly
  when the component of `counitTranspose` at `f` is an isomorphism.

## References

* Heyer, C. and Mann, L., *6-functor formalisms and smooth representations*,
  arXiv:2410.13038 (2024), Appendix D.2.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {X Y Z : B} {f : Y ⟶ X}
  {GX : (X ⟶ X) ⥤ (X ⟶ Y)} {GZ : (Z ⟶ X) ⥤ (Z ⟶ Y)}

/-- Whiskering with `k : h ⟶ h'` commutes with `h ◁ ε` up to the structure isomorphisms. -/
private lemma whisker_counit {g : X ⟶ Y} (ε : g ≫ f ⟶ 𝟙 X) {h h' : Z ⟶ X} (k : h ⟶ h') :
    (k ▷ g) ▷ f ≫ (α_ h' g f).hom ≫ h' ◁ ε ≫ (ρ_ h').hom =
      ((α_ h g f).hom ≫ h ◁ ε ≫ (ρ_ h).hom) ≫ k := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- A map `c : r ≫ f ⟶ 𝟙 X`, whiskered by `𝟙 X` and precomposed with `a : g ⟶ 𝟙 X ≫ r`. -/
private lemma whisker_unit {g r : X ⟶ Y} (a : g ⟶ 𝟙 X ≫ r) (c : r ≫ f ⟶ 𝟙 X) :
    a ▷ f ≫ (α_ (𝟙 X) r f).hom ≫ 𝟙 X ◁ c ≫ (ρ_ (𝟙 X)).hom = (a ≫ (λ_ r).hom) ▷ f ≫ c := by
  rw [comp_whiskerRight, leftUnitor_whiskerRight, ← unitors_equal, leftUnitor_naturality]
  simp only [Category.assoc]

/-- Whiskering `h` with a composite `φ ▷ f ≫ c`. -/
private lemma whisker_middle {g r : X ⟶ Y} (φ : g ⟶ r) (c : r ≫ f ⟶ 𝟙 X) (h : Z ⟶ X) :
    (h ◁ φ) ▷ f ≫ (α_ h r f).hom ≫ h ◁ c ≫ (ρ_ h).hom =
      (α_ h g f).hom ≫ h ◁ (φ ▷ f ≫ c) ≫ (ρ_ h).hom := by
  rw [associator_naturality_middle_assoc, whiskerLeft_comp, Category.assoc]

/-- The transposes of `h ◁ ε` as a natural transformation, where `ε` is the counit of `GX` at
`𝟙 X`: the component at `h` is the map `h ≫ GX (𝟙 X) ⟶ GZ h`. -/
def counitTranspose (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjZ : CategoryTheory.Adjunction (Bicategory.postcomp Z f) GZ) :
    Bicategory.postcomp Z (GX.obj (𝟙 X)) ⟶ GZ where
  app h := adjZ.homEquiv (h ≫ GX.obj (𝟙 X)) h
    ((α_ h _ f).hom ≫
      h ◁ (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) ≫ (ρ_ h).hom)
  naturality _ _ k :=
    adjZ.homEquiv_naturality_left_square _ _ _ _ (whisker_counit (adjX.counit.app (𝟙 X)) k)

/-- The component of `counitTranspose` at `h` is the transpose of `h ◁ ε`. -/
theorem counitTranspose_app
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjZ : CategoryTheory.Adjunction (Bicategory.postcomp Z f) GZ) (h : Z ⟶ X) :
    (counitTranspose adjX adjZ).app h = adjZ.homEquiv (h ≫ GX.obj (𝟙 X)) h
      ((α_ h _ f).hom ≫
        h ◁ (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) ≫ (ρ_ h).hom) :=
  (rfl)

/-- Transposing the component of `counitTranspose` at `h` back gives `h ◁ ε`. -/
@[simp]
theorem homEquiv_symm_counitTranspose_app
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjZ : CategoryTheory.Adjunction (Bicategory.postcomp Z f) GZ) (h : Z ⟶ X) :
    (adjZ.homEquiv (h ≫ GX.obj (𝟙 X)) h).symm ((counitTranspose adjX adjZ).app h) =
      (α_ h _ f).hom ≫
        h ◁ (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) ≫ (ρ_ h).hom :=
  (adjZ.homEquiv (h ≫ GX.obj (𝟙 X)) h).symm_apply_apply _

/-- Transposing back a composite `u ≫ (counitTranspose adjX adjZ).app h` gives `u ▷ f` followed by
`h ◁ ε`. -/
theorem homEquiv_symm_comp_counitTranspose_app
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjZ : CategoryTheory.Adjunction (Bicategory.postcomp Z f) GZ) {k : Z ⟶ Y} {h : Z ⟶ X}
    (u : k ⟶ h ≫ GX.obj (𝟙 X)) :
    (adjZ.homEquiv k h).symm (u ≫ (counitTranspose adjX adjZ).app h) =
      u ▷ f ≫ (α_ h _ f).hom ≫
        h ◁ (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) ≫ (ρ_ h).hom :=
  (adjZ.homEquiv_naturality_left_symm u _).trans
    (congrArg (u ▷ f ≫ ·) (homEquiv_symm_counitTranspose_app adjX adjZ h))

/-- If `f` has a bicategorical right adjoint, then the transpose `h ≫ g ⟶ GZ h` of `h ◁ ε` is
an isomorphism for every `h`, naturally in `h`. -/
theorem isIso_counitTranspose {r : X ⟶ Y} (adj : Bicategory.Adjunction f r)
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjZ : CategoryTheory.Adjunction (Bicategory.postcomp Z f) GZ) :
    IsIso (counitTranspose adjX adjZ) := by
  -- Compare `GX` and `GZ` with postcomposition by `r`, by uniqueness of adjoints.
  let eX := CategoryTheory.Adjunction.rightAdjointUniq adjX (adj.postcomp X)
  let e := CategoryTheory.Adjunction.rightAdjointUniq adjZ (adj.postcomp Z)
  -- The isomorphism `GX (𝟙 X) ≅ r` induced by `eX`.
  let φ : GX.obj (𝟙 X) ≅ r := (eX.app (𝟙 X)).trans (λ_ r)
  have hε : (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) =
      φ.hom ▷ f ≫ adj.counit :=
    (CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit adjX (adj.postcomp X)
      (𝟙 X)).symm.trans
        ((congrArg ((Bicategory.postcomp X f).map (eX.hom.app (𝟙 X)) ≫ ·)
          (adj.postcomp_counit_app X (𝟙 X))).trans (whisker_unit (eX.hom.app (𝟙 X)) adj.counit))
  have hT (h : Z ⟶ X) : (counitTranspose adjX adjZ).app h ≫ e.hom.app h = h ◁ φ.hom := by
    apply ((adj.postcomp Z).homEquiv (h ≫ GX.obj (𝟙 X)) h).symm.injective
    -- The transpose of the left side is `h ◁ ε` up to the structure isomorphisms.
    have h₁ : (Bicategory.postcomp Z f).map ((counitTranspose adjX adjZ).app h) ≫
        adjZ.counit.app h = (α_ h _ f).hom ≫
          h ◁ (adjX.counit.app (𝟙 X) : GX.obj (𝟙 X) ≫ f ⟶ 𝟙 X) ≫ (ρ_ h).hom := by
      rw [← homEquiv_symm_counitTranspose_app adjX adjZ h]
      exact (CategoryTheory.Adjunction.homEquiv_counit ..).symm
    have h₂ : ((adj.postcomp Z).homEquiv (h ≫ GX.obj (𝟙 X)) h).symm (h ◁ φ.hom) =
        (h ◁ φ.hom) ▷ f ≫ (α_ h r f).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom := by
      rw [Bicategory.Adjunction.postcomp_homEquiv]
      exact Bicategory.Adjunction.homEquiv₂_symm_apply ..
    refine ((adj.postcomp Z).homEquiv_naturality_left_symm _ _).trans ?_
    refine (congrArg ((Bicategory.postcomp Z f).map ((counitTranspose adjX adjZ).app h) ≫ ·)
      (CategoryTheory.Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adjZ
        (adj.postcomp Z) h)).trans ?_
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hε]
    exact (whisker_middle φ.hom adj.counit h).symm
  have (h : Z ⟶ X) : IsIso ((counitTranspose adjX adjZ).app h) := by
    have : IsIso ((counitTranspose adjX adjZ).app h ≫ e.hom.app h) := by
      rw [hT]
      exact inferInstanceAs (IsIso (whiskerLeftIso h φ).hom)
    exact (isIso_comp_right_iff _ _).mp this
  exact NatIso.isIso_of_isIso_app _

section Criterion

/-- The left triangle identity, with the right unitor moved to the other side. -/
private lemma leftZigzag_eq_of_comp_eq {g : X ⟶ Y} (η : 𝟙 Y ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 X)
    (h : η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = (λ_ f).hom) :
    leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  rw [leftZigzag_eq, Iso.eq_comp_inv]
  simpa only [Category.assoc] using h

variable {GY : (Y ⟶ X) ⥤ (Y ⟶ Y)}

/-- If the transpose `f ≫ g ⟶ GY f` of `f ◁ ε` is an isomorphism, then `g = GX (𝟙 X)` is a
bicategorical right adjoint of `f`, with counit `ε`. The unit corresponds under this isomorphism
to the transpose of the left unitor of `f`. -/
noncomputable def adjunctionOfIsIsoCounitTranspose
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjY : CategoryTheory.Adjunction (Bicategory.postcomp Y f) GY)
    [IsIso ((counitTranspose adjX adjY).app f)] : Bicategory.Adjunction f (GX.obj (𝟙 X)) :=
  .mkOfLeftTriangle
    (adjY.homEquiv (𝟙 Y) f (λ_ f).hom ≫ (asIso ((counitTranspose adjX adjY).app f)).inv)
    (adjX.counit.app (𝟙 X))
    (by
      have h := (homEquiv_symm_comp_counitTranspose_app adjX adjY
        (adjY.homEquiv (𝟙 Y) f (λ_ f).hom ≫
          (asIso ((counitTranspose adjX adjY).app f)).inv)).symm.trans
        ((congrArg (adjY.homEquiv (𝟙 Y) f).symm ((Category.assoc _ _ _).trans
          ((congrArg (adjY.homEquiv (𝟙 Y) f (λ_ f).hom ≫ ·)
            (asIso ((counitTranspose adjX adjY).app f)).inv_hom_id).trans
              (Category.comp_id _)))).trans
          ((adjY.homEquiv (𝟙 Y) f).symm_apply_apply (λ_ f).hom))
      exact leftZigzag_eq_of_comp_eq _ _ h)
    fun t t' h => (adjX.homEquiv (GX.obj (𝟙 X)) (𝟙 X)).symm.injective <|
      (adjX.homEquiv_counit ..).trans (Eq.trans h (adjX.homEquiv_counit ..).symm)

/-- The counit of `adjunctionOfIsIsoCounitTranspose` is the counit of `adjX` at `𝟙 X`. -/
@[simp]
theorem adjunctionOfIsIsoCounitTranspose_counit
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjY : CategoryTheory.Adjunction (Bicategory.postcomp Y f) GY)
    [IsIso ((counitTranspose adjX adjY).app f)] :
    (adjunctionOfIsIsoCounitTranspose adjX adjY).counit = adjX.counit.app (𝟙 X) :=
  Bicategory.Adjunction.mkOfLeftTriangle_counit ..

/-- The unit of `adjunctionOfIsIsoCounitTranspose`, followed by the component of
`counitTranspose` at `f`, is the transpose of the left unitor of `f`. -/
theorem adjunctionOfIsIsoCounitTranspose_unit_comp
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjY : CategoryTheory.Adjunction (Bicategory.postcomp Y f) GY)
    [IsIso ((counitTranspose adjX adjY).app f)] :
    (adjunctionOfIsIsoCounitTranspose adjX adjY).unit ≫ (counitTranspose adjX adjY).app f =
      adjY.homEquiv (𝟙 Y) f (λ_ f).hom :=
  (congrArg (· ≫ (counitTranspose adjX adjY).app f)
    (Bicategory.Adjunction.mkOfLeftTriangle_unit ..)).trans <|
      (Category.assoc _ _ _).trans
        ((congrArg (adjY.homEquiv (𝟙 Y) f (λ_ f).hom ≫ ·)
          (asIso ((counitTranspose adjX adjY).app f)).inv_hom_id).trans (Category.comp_id _))

/-- Suppose that postcomposition with `f : Y ⟶ X` has right adjoints on `X ⟶ X` and on `Y ⟶ X`.
Then `f` has a right adjoint in the bicategory exactly when the component of `counitTranspose` at
`f` is an isomorphism. -/
theorem isLeftAdjoint_iff_isIso_counitTranspose_app
    (adjX : CategoryTheory.Adjunction (Bicategory.postcomp X f) GX)
    (adjY : CategoryTheory.Adjunction (Bicategory.postcomp Y f) GY) :
    IsLeftAdjoint f ↔ IsIso ((counitTranspose adjX adjY).app f) := by
  refine ⟨fun _ => ?_, fun _ => .mk (adjunctionOfIsIsoCounitTranspose adjX adjY)⟩
  have := isIso_counitTranspose (Adjunction.ofIsLeftAdjoint f) adjX adjY
  infer_instance

end Criterion

end CategoryTheory.Bicategory
