/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment

/-!
# Finite biproducts of internal bimodules

Let `M j` be a finite family of `P`-`R`-bimodules in a preadditive monoidal category, and let `b` be
a biproduct of their underlying objects. The componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and
`∑ j, ι_j ρ_j (π_j ⊗ 1)` make the point of `b` a bimodule, and this bimodule is a biproduct of the
`M j`. So bimodules have finite biproducts when the ambient category does.

## Main declarations

* `Bimod.ofBicone`: the bimodule structure on the point of a biproduct of the underlying objects.
* `Bimod.bicone`, `Bimod.isBilimitBicone`: this bimodule is a biproduct of bimodules.
* `Bimod.hasFiniteBiproducts`: categories of bimodules have finite biproducts.
-/

public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {P R : Mon C}
variable {J : Type*} [Fintype J] (M : J → Bimod P R) (b : Bicone fun j => (M j).X)

variable {M b} in
/-- The componentwise left action, projected to a component. -/
private theorem sum_actLeft_comp_π (j : J) :
    (∑ k, P.X ◁ b.π k ≫ (M k).actLeft ≫ b.ι k) ≫ b.π j = P.X ◁ b.π j ≫ (M j).actLeft := by
  classical
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [bicone_ι_π_ne b hk]
  · simp

variable {M b} in
/-- The componentwise right action, projected to a component. -/
private theorem sum_actRight_comp_π (j : J) :
    (∑ k, b.π k ▷ R.X ≫ (M k).actRight ≫ b.ι k) ≫ b.π j = b.π j ▷ R.X ≫ (M j).actRight := by
  classical
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [bicone_ι_π_ne b hk]
  · simp

variable {b} (hb : b.IsBilimit)

/-- The bimodule structure on a biproduct of the underlying objects of a finite family of bimodules,
with componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and `∑ j, ι_j ρ_j (π_j ⊗ 1)`. -/
@[expose, implicit_reducible, simps X actLeft actRight]
def ofBicone : Bimod P R where
  X := b.pt
  actLeft := ∑ j, P.X ◁ b.π j ≫ (M j).actLeft ≫ b.ι j
  one_actLeft := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    rw [Category.assoc, sum_actLeft_comp_π, ← whisker_exchange_assoc, one_actLeft]
    exact leftUnitor_naturality _
  left_assoc := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    simp only [Category.assoc, sum_actLeft_comp_π]
    rw [← whisker_exchange_assoc, left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      sum_actLeft_comp_π]
    simp
  actRight := ∑ j, b.π j ▷ R.X ≫ (M j).actRight ≫ b.ι j
  actRight_one := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    rw [Category.assoc, sum_actRight_comp_π, whisker_exchange_assoc, actRight_one]
    exact rightUnitor_naturality _
  right_assoc := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    simp only [Category.assoc, sum_actRight_comp_π]
    rw [whisker_exchange_assoc, right_assoc, ← comp_whiskerRight_assoc, sum_actRight_comp_π]
    simp
  middle_assoc := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    simp only [Category.assoc, sum_actLeft_comp_π, sum_actRight_comp_π]
    rw [← comp_whiskerRight_assoc, sum_actLeft_comp_π,
      ← MonoidalCategory.whiskerLeft_comp_assoc, sum_actRight_comp_π]
    simp [middle_assoc]

/-- The projection of a biproduct of bimodules onto a component. -/
def ofBiconeπ (j : J) : ofBicone M hb ⟶ M j where
  hom := b.π j
  left_act_hom := sum_actLeft_comp_π j
  right_act_hom := sum_actRight_comp_π j

/-- The underlying morphism of `Bimod.ofBiconeπ` is the projection of the bicone. -/
@[simp]
theorem ofBiconeπ_hom (j : J) : (ofBiconeπ M hb j).hom = b.π j := (rfl)

section

variable [(tensorLeft P.X).PreservesZeroMorphisms] [(tensorRight R.X).PreservesZeroMorphisms]

/-- The inclusion of a component into a biproduct of bimodules. -/
def ofBiconeι (j : J) : M j ⟶ ofBicone M hb where
  hom := b.ι j
  left_act_hom := hb.isLimit.hom_ext fun ⟨k⟩ => by
    dsimp only [Bicone.toCone_π_app, ofBicone_actLeft]
    rw [Category.assoc, Category.assoc, sum_actLeft_comp_π,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    obtain rfl | h := eq_or_ne j k
    · simp
    · have h0 : P.X ◁ (0 : (M j).X ⟶ (M k).X) = 0 := (tensorLeft P.X).map_zero _ _
      simp [bicone_ι_π_ne b h, h0]
  right_act_hom := hb.isLimit.hom_ext fun ⟨k⟩ => by
    dsimp only [Bicone.toCone_π_app, ofBicone_actRight]
    rw [Category.assoc, Category.assoc, sum_actRight_comp_π, ← comp_whiskerRight_assoc]
    obtain rfl | h := eq_or_ne j k
    · simp
    · have h0 : (0 : (M j).X ⟶ (M k).X) ▷ R.X = 0 := (tensorRight R.X).map_zero _ _
      simp [bicone_ι_π_ne b h, h0]

/-- The underlying morphism of `Bimod.ofBiconeι` is the inclusion of the bicone. -/
@[simp]
theorem ofBiconeι_hom (j : J) : (ofBiconeι M hb j).hom = b.ι j := (rfl)

end

variable [(tensorLeft P.X).Additive] [(tensorRight R.X).Additive]

/-- The bicone of bimodules on a biproduct of their underlying objects. -/
@[expose, simps pt π ι]
def bicone : Bicone M where
  pt := ofBicone M hb
  π := ofBiconeπ M hb
  ι := ofBiconeι M hb
  ι_π i j := by
    ext
    split_ifs with h
    · subst h
      simp
    · simp [bicone_ι_π_ne b h]

/-- The bimodule `Bimod.ofBicone` is a biproduct of bimodules. -/
def isBilimitBicone : (bicone M hb).IsBilimit :=
  isBilimitOfTotal _ (hom_ext _ _ ((sum_hom _ _).trans (IsBilimit.total hb)))

/-- Bimodules have finite biproducts when the ambient category does. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (Bimod P R) :=
  ⟨fun _ => ⟨fun M => .mk ⟨bicone M (biproduct.isBilimit fun j => (M j).X),
    isBilimitBicone M _⟩⟩⟩

end Bimod
