/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FiniteSupport
import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Bimodule
import TauCeti.CategoryTheory.Monoidal.Mod.OneSided

/-!
# Finite biproducts of internal bimodules

Let `M j` be a finite family of `P`-`R`-bimodules in a preadditive monoidal category, and let `b` be
a biproduct of their underlying objects. The componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and
`∑ j, ι_j ρ_j (π_j ⊗ 1)` make the point of `b` a bimodule, and the projections of `b` are morphisms
of bimodules. If tensoring with `P` and with `R` preserves zero morphisms, so are the inclusions. If
it is additive, bimodules form a preadditive category, and this bimodule is a biproduct of the
`M j`. So bimodules have finite biproducts when the ambient category does and tensoring with `P` and
with `R` is additive.

## Main declarations

* `Bimod.ofBicone`: the bimodule structure on the point of a biproduct of the underlying objects.
* `Bimod.ofBiconeπ`, `Bimod.ofBiconeι`: the projections and inclusions of `b`, as morphisms of
  bimodules.
* `Bimod.bicone`, `Bimod.isBilimitBicone`: this bimodule is a biproduct of bimodules, if tensoring
  with `P` and with `R` is additive.
* `Bimod.hasFiniteBiproducts`: categories of bimodules have finite biproducts, if the ambient
  category does and tensoring with `P` and with `R` is additive.
-/

public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {P R : Mon C}
variable {J : Type*} [Fintype J] (M : J → Bimod P R) (b : Bicone fun j => (M j).X)

variable {b} (hb : b.IsBilimit)

/-! The axioms for each of the two componentwise actions are those of the action induced along the
jointly monic family of projections, `TauCeti.CategoryTheory.ModObj.ofJointlyMono`, for the right
action in the monoidal opposite. -/

private theorem sum_actLeft_comp_π (j : J) :
    (∑ k, P.X ◁ b.π k ≫ (M k).actLeft ≫ b.ι k) ≫ b.π j = P.X ◁ b.π j ≫ (M j).actLeft := by
  simpa using b.sum_comp_ι_comp_π (Finset.mem_univ j) (fun k => P.X ◁ b.π k ≫ (M k).actLeft)

private theorem sum_actRight_comp_π (j : J) :
    (∑ k, b.π k ▷ R.X ≫ (M k).actRight ≫ b.ι k) ≫ b.π j = b.π j ▷ R.X ≫ (M j).actRight := by
  simpa using b.sum_comp_ι_comp_π (Finset.mem_univ j) (fun k => b.π k ▷ R.X ≫ (M k).actRight)

/-- The left action on `b.pt` induced along the projections. -/
@[instance_reducible]
private def leftAction : ModObj P.X b.pt :=
  let (j : J) : ModObj P.X (M j).X := ((Bimod.toLeftMod P R).obj (M j)).mod
  TauCeti.CategoryTheory.ModObj.ofJointlyMono b.π (fun h => hb.isLimit.hom_ext fun ⟨j⟩ => h j) _
    (sum_actLeft_comp_π M)

private theorem leftAction_smul :
    (leftAction M hb).smul = ∑ k, P.X ◁ b.π k ≫ (M k).actLeft ≫ b.ι k :=
  let (j : J) : ModObj P.X (M j).X := ((Bimod.toLeftMod P R).obj (M j)).mod
  TauCeti.CategoryTheory.ModObj.ofJointlyMono_smul b.π
    (fun h => hb.isLimit.hom_ext fun ⟨j⟩ => h j) _ (sum_actLeft_comp_π M)

/-- The right action on `b.pt` induced along the projections, in the monoidal opposite. -/
@[instance_reducible]
private def rightAction : ModObj (mop R.X) (mop b.pt) :=
  let (j : J) : ModObj (mop R.X) (mop (M j).X) := ((Bimod.toRightMod P R).obj (M j)).mod
  TauCeti.CategoryTheory.ModObj.ofJointlyMono (fun j => (b.π j).mop)
    (fun h => Quiver.Hom.unmop_inj <|
      hb.isLimit.hom_ext fun ⟨j⟩ => congrArg Quiver.Hom.unmop (h j)) _
    fun j => congrArg Quiver.Hom.mop (sum_actRight_comp_π M (b := b) j)

private theorem rightAction_smul :
    (rightAction M hb).smul = (∑ k, b.π k ▷ R.X ≫ (M k).actRight ≫ b.ι k).mop :=
  let (j : J) : ModObj (mop R.X) (mop (M j).X) := ((Bimod.toRightMod P R).obj (M j)).mod
  TauCeti.CategoryTheory.ModObj.ofJointlyMono_smul (fun j => (b.π j).mop)
    (fun h => Quiver.Hom.unmop_inj <|
      hb.isLimit.hom_ext fun ⟨j⟩ => congrArg Quiver.Hom.unmop (h j)) _
    fun j => congrArg Quiver.Hom.mop (sum_actRight_comp_π M (b := b) j)

/-- The bimodule structure on a biproduct of the underlying objects of a finite family of bimodules,
with componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and `∑ j, ι_j ρ_j (π_j ⊗ 1)`. -/
@[expose, implicit_reducible, simps X actLeft actRight]
def ofBicone : Bimod P R where
  X := b.pt
  actLeft := ∑ j, P.X ◁ b.π j ≫ (M j).actLeft ≫ b.ι j
  one_actLeft := by
    have h := (leftAction M hb).one_smul
    rw [leftAction_smul] at h
    exact h
  left_assoc := by
    have h := (leftAction M hb).mul_smul
    rw [leftAction_smul] at h
    exact h
  actRight := ∑ j, b.π j ▷ R.X ≫ (M j).actRight ≫ b.ι j
  actRight_one := by
    have h := (rightAction M hb).one_smul
    rw [rightAction_smul] at h
    exact Quiver.Hom.mop_inj h
  right_assoc := by
    have h := (rightAction M hb).mul_smul
    rw [rightAction_smul] at h
    exact Quiver.Hom.mop_inj h
  middle_assoc := hb.isLimit.hom_ext fun ⟨j⟩ => by
    dsimp only [Bicone.toCone_π_app]
    simp only [Category.assoc, sum_actLeft_comp_π, sum_actRight_comp_π]
    rw [← comp_whiskerRight_assoc, sum_actLeft_comp_π,
      ← MonoidalCategory.whiskerLeft_comp_assoc, sum_actRight_comp_π]
    simp [middle_assoc]

/-- The projection of `b` onto a component, as a morphism of bimodules. -/
def ofBiconeπ (j : J) : ofBicone M hb ⟶ M j where
  hom := b.π j
  left_act_hom := sum_actLeft_comp_π M j
  right_act_hom := sum_actRight_comp_π M j

/-- The underlying morphism of `Bimod.ofBiconeπ` is the projection of the bicone. -/
@[simp]
theorem ofBiconeπ_hom (j : J) : (ofBiconeπ M hb j).hom = b.π j := (rfl)

section

variable [(tensorLeft P.X).PreservesZeroMorphisms] [(tensorRight R.X).PreservesZeroMorphisms]

/-- The inclusion of a component into the point of `b`, as a morphism of bimodules, if tensoring
with `P` and with `R` preserves zero morphisms. -/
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

/-- The inclusion of a component followed by its projection is the identity. -/
@[reassoc (attr := simp)]
theorem ofBiconeι_comp_ofBiconeπ_self (j : J) :
    ofBiconeι M hb j ≫ ofBiconeπ M hb j = 𝟙 (M j) := by
  ext
  simp

end

variable [(tensorLeft P.X).Additive] [(tensorRight R.X).Additive]

/-- The inclusion of a component followed by the projection onto another one is zero. -/
@[reassoc (attr := simp)]
theorem ofBiconeι_comp_ofBiconeπ_of_ne {i j : J} (h : i ≠ j) :
    ofBiconeι M hb i ≫ ofBiconeπ M hb j = 0 := by
  ext
  simp [bicone_ι_π_ne b h]

/-- The bicone of bimodules on a biproduct of their underlying objects. -/
@[expose, simps pt π ι]
def bicone : Bicone M where
  pt := ofBicone M hb
  π := ofBiconeπ M hb
  ι := ofBiconeι M hb
  ι_π i j := by
    split_ifs with h
    · subst h
      simp
    · exact ofBiconeι_comp_ofBiconeπ_of_ne M hb h

/-- The bimodule `Bimod.ofBicone` is a biproduct of bimodules. -/
def isBilimitBicone : (bicone M hb).IsBilimit :=
  isBilimitOfTotal _ (hom_ext _ _ ((sum_hom _ _).trans (IsBilimit.total hb)))

/-- Bimodules have finite biproducts when the ambient category does and tensoring with the two
monoid objects is additive. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (Bimod P R) :=
  ⟨fun _ => ⟨fun M => .mk ⟨bicone M (biproduct.isBilimit fun j => (M j).X),
    isBilimitBicone M _⟩⟩⟩

end Bimod
