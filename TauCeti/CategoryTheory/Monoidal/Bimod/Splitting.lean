/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# Bimodules on splittings of idempotent bimodule endomorphisms

Let `B` be a bimodule over monoid objects `P` and `R` of a monoidal category, with actions
`λ : P ⊗ B ⟶ B` and `ρ : B ⊗ R ⟶ B`, and let `e : B ⟶ B` be a morphism of bimodules. A splitting
`r : B ⟶ W`, `s : W ⟶ B` of `e`, that is `r ≫ s = e` and `s ≫ r = 𝟙 W` in diagrammatic order,
makes `W` a bimodule, with actions `r(λ)(1 ⊗ s)` and `r(ρ)(s ⊗ 1)`, and then `r` and `s` are
morphisms of bimodules. So an idempotent bimodule endomorphism splits as a morphism of bimodules
whenever its underlying morphism splits in the ambient category. Two splittings of `e` give
isomorphic bimodules, by the unique isomorphism compatible with the two retractions.

This is how a relative tensor product is formed from the range of a projector onto balanced
tensors, and how a self-adjoint idempotent bimodule intertwiner is split in a category of
bimodules between Q-systems.

## Main definitions

* `Bimod.ofSplitting B e r s hsr hrs`: the bimodule structure on a splitting of a bimodule
  endomorphism `e`.
* `Bimod.ofSplittingπ`, `Bimod.ofSplittingι`: the retraction `r` and the section `s` as morphisms of
  bimodules. They are a split epimorphism and a split monomorphism, so the isomorphisms below are
  determined by their composites with `Bimod.ofSplittingπ`.
* `Bimod.ofSplittingIsoOfHom`, `Bimod.ofSplittingIsoOfSection`: the isomorphism from the bimodule on
  a splitting of `e : B ⟶ B` to a bimodule `M`, given a morphism of bimodules `f : B ⟶ M` which
  corresponds to `r` under an isomorphism of underlying objects, or which itself splits `e`.
* `Bimod.ofSplittingIso`: the isomorphism between the bimodules on two splittings of `e`.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}
variable (B : Bimod P R) (e : B ⟶ B) {W : C} (r : B.X ⟶ W) (s : W ⟶ B.X)

section Lemmas

variable {B e r s}

/-- A section of a splitting of `e` is fixed by `e`. -/
private theorem comp_hom_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    s ≫ e.hom = s := by
  rw [← hrs, reassoc_of% hsr]

/-- A retraction of a splitting of `e` absorbs `e`. -/
private theorem hom_comp_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    e.hom ≫ r = r := by
  rw [← hrs, Category.assoc, hsr, Category.comp_id]

/-- The left action on a splitting is associative. -/
private theorem left_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    μ[P.X] ▷ W ≫ P.X ◁ s ≫ B.actLeft ≫ r =
      (α_ P.X P.X W).hom ≫ P.X ◁ (P.X ◁ s ≫ B.actLeft ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r := by
  have h : P.X ◁ (B.actLeft ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r = P.X ◁ B.actLeft ≫ B.actLeft ≫ r := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hrs,
      MonoidalCategory.whiskerLeft_comp_assoc, ← Hom.left_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]
  rw [← whisker_exchange_assoc, Bimod.left_assoc_assoc, MonoidalCategory.whiskerLeft_comp_assoc, h,
    associator_naturality_right_assoc]

/-- The right action on a splitting is associative. -/
private theorem right_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    W ◁ μ[R.X] ≫ s ▷ R.X ≫ B.actRight ≫ r =
      (α_ W R.X R.X).inv ≫ (s ▷ R.X ≫ B.actRight ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r := by
  have h :
      (B.actRight ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r = B.actRight ▷ R.X ≫ B.actRight ≫ r := by
    rw [← comp_whiskerRight_assoc, Category.assoc, hrs, comp_whiskerRight_assoc,
      ← Hom.right_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  rw [whisker_exchange_assoc, Bimod.right_assoc_assoc, comp_whiskerRight_assoc, h,
    associator_inv_naturality_left_assoc]

/-- The actions on a splitting commute. -/
private theorem middle_assoc_of_splitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) :
    (P.X ◁ s ≫ B.actLeft ≫ r) ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r =
      (α_ P.X W R.X).hom ≫ P.X ◁ (s ▷ R.X ≫ B.actRight ≫ r) ≫ P.X ◁ s ≫ B.actLeft ≫ r := by
  have hl : r ▷ R.X ≫ s ▷ R.X ≫ B.actRight ≫ r = B.actRight ≫ r := by
    rw [← comp_whiskerRight_assoc, hrs, ← Hom.right_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  have hr : P.X ◁ r ≫ P.X ◁ s ≫ B.actLeft ≫ r = B.actLeft ≫ r := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hrs, ← Hom.left_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hl, hr, Bimod.middle_assoc_assoc, associator_naturality_middle_assoc]

end Lemmas

/-- The bimodule structure on a splitting `r ≫ s = e`, `s ≫ r = 𝟙 W` of a bimodule endomorphism
`e : B ⟶ B`, with left action `r(λ)(1 ⊗ s)` and right action `r(ρ)(s ⊗ 1)`. Then `r` and `s` are
morphisms of bimodules (`Bimod.ofSplittingπ`, `Bimod.ofSplittingι`). -/
@[expose, implicit_reducible, simps X actLeft actRight]
def ofSplitting (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom) : Bimod P R where
  X := W
  actLeft := P.X ◁ s ≫ B.actLeft ≫ r
  one_actLeft := by
    rw [← whisker_exchange_assoc, Bimod.one_actLeft_assoc, leftUnitor_naturality_assoc, hsr,
      Category.comp_id]
  -- The proofs refer to private lemmas from tactic blocks, which an exposed body allows.
  left_assoc := by exact left_assoc_of_splitting hsr hrs
  actRight := s ▷ R.X ≫ B.actRight ≫ r
  actRight_one := by
    rw [whisker_exchange_assoc, Bimod.actRight_one_assoc, rightUnitor_naturality_assoc, hsr,
      Category.comp_id]
  right_assoc := by exact right_assoc_of_splitting hsr hrs
  middle_assoc := by exact middle_assoc_of_splitting hsr hrs

variable {B e r s} (hsr : s ≫ r = 𝟙 W) (hrs : r ≫ s = e.hom)

/-- The retraction `r` of a splitting of a bimodule endomorphism, as a morphism of bimodules. -/
def ofSplittingπ : B ⟶ B.ofSplitting e r s hsr hrs where
  hom := r
  left_act_hom := by
    dsimp only [ofSplitting_actLeft]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hrs,
      ← Hom.left_act_hom_assoc, hom_comp_of_splitting hsr hrs]
  right_act_hom := by
    dsimp only [ofSplitting_actRight]
    rw [← comp_whiskerRight_assoc, hrs, ← Hom.right_act_hom_assoc,
      hom_comp_of_splitting hsr hrs]

/-- The underlying morphism of `Bimod.ofSplittingπ` is the retraction `r`. -/
@[simp]
theorem ofSplittingπ_hom : (ofSplittingπ hsr hrs).hom = r := (rfl)

/-- The section `s` of a splitting of a bimodule endomorphism, as a morphism of bimodules. -/
def ofSplittingι : B.ofSplitting e r s hsr hrs ⟶ B where
  hom := s
  left_act_hom := by
    dsimp only [ofSplitting_actLeft]
    rw [Category.assoc, Category.assoc, hrs, Hom.left_act_hom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, comp_hom_of_splitting hsr hrs]
  right_act_hom := by
    dsimp only [ofSplitting_actRight]
    rw [Category.assoc, Category.assoc, hrs, Hom.right_act_hom,
      ← comp_whiskerRight_assoc, comp_hom_of_splitting hsr hrs]

/-- The underlying morphism of `Bimod.ofSplittingι` is the section `s`. -/
@[simp]
theorem ofSplittingι_hom : (ofSplittingι hsr hrs).hom = s := (rfl)

/-- The section followed by the retraction of a splitting is the identity. -/
@[reassoc (attr := simp)]
theorem ofSplittingι_comp_ofSplittingπ : ofSplittingι hsr hrs ≫ ofSplittingπ hsr hrs = 𝟙 _ :=
  Bimod.hom_ext _ _ hsr

/-- The retraction followed by the section of a splitting of `e` is `e`. -/
@[reassoc (attr := simp)]
theorem ofSplittingπ_comp_ofSplittingι : ofSplittingπ hsr hrs ≫ ofSplittingι hsr hrs = e :=
  Bimod.hom_ext _ _ hrs

/-- The retraction of a splitting of `e` absorbs `e`. -/
@[reassoc (attr := simp)]
theorem comp_ofSplittingπ : e ≫ ofSplittingπ hsr hrs = ofSplittingπ hsr hrs :=
  Bimod.hom_ext _ _ (hom_comp_of_splitting hsr hrs)

/-- The section of a splitting of `e` is fixed by `e`. -/
@[reassoc (attr := simp)]
theorem ofSplittingι_comp : ofSplittingι hsr hrs ≫ e = ofSplittingι hsr hrs :=
  Bimod.hom_ext _ _ (comp_hom_of_splitting hsr hrs)

/-- The retraction onto the bimodule on a splitting is a split epimorphism of bimodules, with
section `Bimod.ofSplittingι`. So morphisms out of the bimodule on a splitting are determined by
their composites with it. -/
instance : IsSplitEpi (ofSplittingπ hsr hrs) :=
  IsSplitEpi.mk' ⟨ofSplittingι hsr hrs, ofSplittingι_comp_ofSplittingπ hsr hrs⟩

/-- The section of the bimodule on a splitting is a split monomorphism of bimodules, with
retraction `Bimod.ofSplittingπ`. -/
instance : IsSplitMono (ofSplittingι hsr hrs) :=
  IsSplitMono.mk' ⟨ofSplittingπ hsr hrs, ofSplittingι_comp_ofSplittingπ hsr hrs⟩

section Iso

variable {M : Bimod P R} (f : B ⟶ M)

/-- The bimodule on a splitting `r ≫ s = e`, `s ≫ r = 𝟙 W` of `e : B ⟶ B` is isomorphic to `M` when
an isomorphism `i : W ≅ M` of underlying objects carries `r` to a morphism of bimodules
`f : B ⟶ M`. -/
def ofSplittingIsoOfHom (i : W ≅ M.X) (hi : r ≫ i.hom = f.hom) :
    B.ofSplitting e r s hsr hrs ≅ M :=
  have h : i.hom = (ofSplittingι hsr hrs ≫ f).hom := by
    rw [comp_hom', ofSplittingι_hom, ← hi, reassoc_of% hsr]
  isoOfIso i (by rw [h, Hom.left_act_hom]) (by rw [h, Hom.right_act_hom])

/-- The underlying morphism of `Bimod.ofSplittingIsoOfHom` is that of the given isomorphism. -/
@[simp]
theorem ofSplittingIsoOfHom_hom_hom (i : W ≅ M.X) (hi : r ≫ i.hom = f.hom) :
    (ofSplittingIsoOfHom hsr hrs f i hi).hom.hom = i.hom := (rfl)

/-- The underlying morphism of the inverse of `Bimod.ofSplittingIsoOfHom` is that of the inverse of
the given isomorphism. -/
@[simp]
theorem ofSplittingIsoOfHom_inv_hom (i : W ≅ M.X) (hi : r ≫ i.hom = f.hom) :
    (ofSplittingIsoOfHom hsr hrs f i hi).inv.hom = i.inv := (rfl)

/-- The isomorphism `Bimod.ofSplittingIsoOfHom` carries the retraction onto the bimodule on a
splitting to the given morphism of bimodules `f`. -/
@[reassoc (attr := simp)]
theorem ofSplittingπ_comp_ofSplittingIsoOfHom_hom (i : W ≅ M.X) (hi : r ≫ i.hom = f.hom) :
    ofSplittingπ hsr hrs ≫ (ofSplittingIsoOfHom hsr hrs f i hi).hom = f :=
  Bimod.hom_ext _ _ hi

/-- The bimodule on a splitting `r ≫ s = e`, `s ≫ r = 𝟙 W` of `e : B ⟶ B` is isomorphic to `M` when
a morphism of bimodules `f : B ⟶ M` also splits `e`, with a section `t` of underlying objects. -/
def ofSplittingIsoOfSection (t : M.X ⟶ B.X) (htf : t ≫ f.hom = 𝟙 M.X) (hft : f.hom ≫ t = e.hom) :
    B.ofSplitting e r s hsr hrs ≅ M :=
  ofSplittingIsoOfHom hsr hrs f
    { hom := s ≫ f.hom
      inv := t ≫ r
      hom_inv_id := by
        rw [Category.assoc, reassoc_of% hft, hom_comp_of_splitting hsr hrs, hsr]
      inv_hom_id := by
        rw [Category.assoc, reassoc_of% hrs, ← hft, Category.assoc, htf, Category.comp_id, htf] }
    (by rw [reassoc_of% hrs, ← hft, Category.assoc, htf, Category.comp_id])

/-- The underlying morphism of `Bimod.ofSplittingIsoOfSection` is `s ≫ f`. -/
@[simp]
theorem ofSplittingIsoOfSection_hom_hom (t : M.X ⟶ B.X) (htf : t ≫ f.hom = 𝟙 M.X)
    (hft : f.hom ≫ t = e.hom) :
    (ofSplittingIsoOfSection hsr hrs f t htf hft).hom.hom = s ≫ f.hom := (rfl)

/-- The underlying morphism of the inverse of `Bimod.ofSplittingIsoOfSection` is `t ≫ r`. -/
@[simp]
theorem ofSplittingIsoOfSection_inv_hom (t : M.X ⟶ B.X) (htf : t ≫ f.hom = 𝟙 M.X)
    (hft : f.hom ≫ t = e.hom) :
    (ofSplittingIsoOfSection hsr hrs f t htf hft).inv.hom = t ≫ r := (rfl)

/-- The isomorphism `Bimod.ofSplittingIsoOfSection` carries the retraction onto the bimodule on a
splitting to the given morphism of bimodules `f`. -/
@[reassoc (attr := simp)]
theorem ofSplittingπ_comp_ofSplittingIsoOfSection_hom (t : M.X ⟶ B.X) (htf : t ≫ f.hom = 𝟙 M.X)
    (hft : f.hom ≫ t = e.hom) :
    ofSplittingπ hsr hrs ≫ (ofSplittingIsoOfSection hsr hrs f t htf hft).hom = f :=
  ofSplittingπ_comp_ofSplittingIsoOfHom_hom _ _ _ _ _

variable {W' : C} {r' : B.X ⟶ W'} {s' : W' ⟶ B.X} (hsr' : s' ≫ r' = 𝟙 W') (hrs' : r' ≫ s' = e.hom)

/-- The bimodules on two splittings `r ≫ s = e` and `r' ≫ s' = e` of the same bimodule endomorphism
`e` are isomorphic, by `s ≫ r'` with inverse `s' ≫ r`. -/
def ofSplittingIso : B.ofSplitting e r s hsr hrs ≅ B.ofSplitting e r' s' hsr' hrs' :=
  ofSplittingIsoOfSection hsr hrs (ofSplittingπ hsr' hrs') s' hsr' hrs'

/-- The underlying morphism of `Bimod.ofSplittingIso` is `s ≫ r'`. -/
@[simp]
theorem ofSplittingIso_hom_hom : (ofSplittingIso hsr hrs hsr' hrs').hom.hom = s ≫ r' := (rfl)

/-- The underlying morphism of the inverse of `Bimod.ofSplittingIso` is `s' ≫ r`. -/
@[simp]
theorem ofSplittingIso_inv_hom : (ofSplittingIso hsr hrs hsr' hrs').inv.hom = s' ≫ r := (rfl)

/-- The isomorphism between the bimodules on two splittings of `e` carries one retraction to the
other. -/
@[reassoc (attr := simp)]
theorem ofSplittingπ_comp_ofSplittingIso_hom :
    ofSplittingπ hsr hrs ≫ (ofSplittingIso hsr hrs hsr' hrs').hom = ofSplittingπ hsr' hrs' :=
  ofSplittingπ_comp_ofSplittingIsoOfSection_hom _ _ _ _ _ _

end Iso

end Bimod
