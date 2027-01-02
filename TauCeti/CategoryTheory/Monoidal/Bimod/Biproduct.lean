/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import TauCeti.CategoryTheory.Monoidal.Bimod.JointlyMono
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.FiniteSupport

/-!
# Finite biproducts of internal bimodules

Let `M j` be a finite family of `P`-`R`-bimodules in a preadditive monoidal category, and let `b` be
a biproduct of their underlying objects. The componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and
`∑ j, ι_j ρ_j (π_j ⊗ 1)` make the point of `b` a bimodule, and the projections of `b` are morphisms
of bimodules; this is the bimodule induced along the projections (`Bimod.ofJointlyMono`). If
tensoring with `P` and with `R` preserves zero morphisms, so are the inclusions. If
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

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {P R : Mon C}
variable {J : Type*} [Fintype J] (M : J → Bimod P R) (b : Bicone fun j => (M j).X)

variable {b} (hb : b.IsBilimit)

private theorem sum_actLeft_comp_π (j : J) :
    (∑ k, P.X ◁ b.π k ≫ (M k).actLeft ≫ b.ι k) ≫ b.π j = P.X ◁ b.π j ≫ (M j).actLeft := by
  simpa using b.sum_comp_ι_comp_π (Finset.mem_univ j) (fun k => P.X ◁ b.π k ≫ (M k).actLeft)

private theorem sum_actRight_comp_π (j : J) :
    (∑ k, b.π k ▷ R.X ≫ (M k).actRight ≫ b.ι k) ≫ b.π j = b.π j ▷ R.X ≫ (M j).actRight := by
  simpa using b.sum_comp_ι_comp_π (Finset.mem_univ j) (fun k => b.π k ▷ R.X ≫ (M k).actRight)

/-- The bimodule structure on a biproduct of the underlying objects of a finite family of bimodules,
with componentwise actions `∑ j, ι_j λ_j (1 ⊗ π_j)` and `∑ j, ι_j ρ_j (π_j ⊗ 1)`. It is induced
along the jointly monic family of the projections. -/
@[expose, implicit_reducible]
def ofBicone : Bimod P R :=
  ofJointlyMono b.π (fun h => hb.isLimit.hom_ext fun ⟨j⟩ => h j)
    (∑ j, P.X ◁ b.π j ≫ (M j).actLeft ≫ b.ι j) (∑ j, b.π j ▷ R.X ≫ (M j).actRight ≫ b.ι j)
    (by exact sum_actLeft_comp_π M) (by exact sum_actRight_comp_π M)

@[simp]
theorem ofBicone_X : (ofBicone M hb).X = b.pt := rfl

@[simp]
theorem ofBicone_actLeft :
    (ofBicone M hb).actLeft = ∑ j, P.X ◁ b.π j ≫ (M j).actLeft ≫ b.ι j := rfl

@[simp]
theorem ofBicone_actRight :
    (ofBicone M hb).actRight = ∑ j, b.π j ▷ R.X ≫ (M j).actRight ≫ b.ι j := rfl

/-- The projection of `b` onto a component, as a morphism of bimodules. -/
def ofBiconeπ (j : J) : ofBicone M hb ⟶ M j :=
  ofJointlyMonoπ b.π (fun h => hb.isLimit.hom_ext fun ⟨j⟩ => h j) _ _ (sum_actLeft_comp_π M)
    (sum_actRight_comp_π M) j

/-- The underlying morphism of `Bimod.ofBiconeπ` is the projection of the bicone. -/
@[simp]
theorem ofBiconeπ_hom (j : J) : (ofBiconeπ M hb j).hom = b.π j :=
  ofJointlyMonoπ_hom b.π (fun h => hb.isLimit.hom_ext fun ⟨j⟩ => h j) _ _ (sum_actLeft_comp_π M)
    (sum_actRight_comp_π M) j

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
  have h : ∑ j, ofBiconeπ M hb j ≫ ofBiconeι M hb j = 𝟙 (ofBicone M hb) := hom_ext _ _ <| by
    rw [sum_hom, id_hom']
    simp only [comp_hom', ofBiconeπ_hom, ofBiconeι_hom]
    -- The object underlying `ofBicone M hb` is `b.pt` (`Bimod.ofBicone_X`).
    exact IsBilimit.total hb
  isBilimitOfTotal _ h

/-- Bimodules have finite biproducts when the ambient category does and tensoring with the two
monoid objects is additive. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (Bimod P R) :=
  ⟨fun _ => ⟨fun M => .mk ⟨bicone M (biproduct.isBilimit fun j => (M j).X),
    isBilimitBicone M _⟩⟩⟩

end Bimod
