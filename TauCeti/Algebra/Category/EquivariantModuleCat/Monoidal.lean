/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor

/-!
# The monoidal category of equivariant modules

Let a monoid `Γ` act on a commutative ring `A` by ring endomorphisms.
For equivariant modules in the universe of `A`, `instMonoidalCategoryStruct` and
`instMonoidalCategory` give the diagonal tensor product with unit `A`.
The comparisons in `inducingFunctorData` make `forget A Γ` monoidal
(`instForgetMonoidal`). They identify the diagonal tensor with the ordinary tensor.
The lemmas `tensor_ext` and `tensor_ext_threefold` reduce equality of morphisms from
binary and left-associated triple tensor products to equality on pure tensors.
The morphism `tensorLift` extends an equivariant bilinear map. Its value on pure tensors
determines it uniquely by `tensorLift_unique`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), §4.2, for semilinear tensor products.
* Mathlib's `CategoryTheory.Monoidal.induced` and `ModuleCat.monoidalCategory`.
* `TauCeti.GradedModuleCat.inducingFunctorData` for the forgetful functor construction.
-/

public section

noncomputable section

open CategoryTheory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory TensorProduct

namespace TauCeti.EquivariantModuleCat

open SemilinearTensor

universe u w

variable {A : Type u} {Γ : Type w} [CommRing A] [Monoid Γ] [MulSemiringAction Γ A]

/-- Diagonal tensor products, equivariant tensor maps and the ring as tensor unit. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (EquivariantModuleCat.{u} A Γ) where
  tensorObj X Y := of A Γ (SemilinearTensor A X Y)
  tensorHom f g := homMk (SemilinearTensor.map A f.hom g.hom)
    (SemilinearTensor.map_smul A f.comm g.comm)
  whiskerLeft _ _ _ g := homMk (SemilinearTensor.map A LinearMap.id g.hom)
    (SemilinearTensor.map_smul A (fun _ _ ↦ rfl) g.comm)
  whiskerRight f _ := homMk (SemilinearTensor.map A f.hom LinearMap.id)
    (SemilinearTensor.map_smul A f.comm (fun _ _ ↦ rfl))
  tensorUnit := of A Γ A
  associator X Y Z := isoMk (SemilinearTensor.assoc A X Y Z) (assoc_smul (L := A))
  leftUnitor X := isoMk (lid A X) (lid_smul (L := A))
  rightUnitor X := isoMk (rid A X) (rid_smul (L := A))

variable {X X' Y Y' : EquivariantModuleCat.{u} A Γ}

-- Keep the bundled objects in normal form for the monoidal notation.
theorem tensorObj_def (X Y : EquivariantModuleCat.{u} A Γ) :
    X ⊗ Y = of A Γ (SemilinearTensor A X Y) := (rfl)

theorem tensorUnit_def : 𝟙_ (EquivariantModuleCat.{u} A Γ) = of A Γ A := (rfl)

@[simp] theorem tensorHom_hom (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).hom = SemilinearTensor.map A f.hom g.hom := (rfl)

@[simp] theorem whiskerLeft_hom (X : EquivariantModuleCat.{u} A Γ) (g : Y ⟶ Y') :
    (X ◁ g).hom = SemilinearTensor.map A (LinearMap.id : X →ₗ[A] X) g.hom := (rfl)

@[simp] theorem whiskerRight_hom (f : X ⟶ X') (Y : EquivariantModuleCat.{u} A Γ) :
    (f ▷ Y).hom = SemilinearTensor.map A f.hom (LinearMap.id : Y →ₗ[A] Y) := (rfl)

-- Evaluate on pure tensors before projections expose the bundled carrier.
-- Otherwise `map_tmul` cannot match the domain at instance transparency.
@[simp↓]
theorem tensorHom_tmul (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    (f ⊗ₘ g).hom (tmul A x y) = tmul A (f.hom x) (g.hom y) :=
  (LinearMap.congr_fun (tensorHom_hom f g) _).trans (map_tmul A f.hom g.hom x y)

@[simp↓]
theorem whiskerLeft_tmul (X : EquivariantModuleCat.{u} A Γ) (g : Y ⟶ Y') (x : X) (y : Y) :
    (X ◁ g).hom (tmul A x y) = tmul A x (g.hom y) :=
  (LinearMap.congr_fun (whiskerLeft_hom X g) _).trans (map_tmul A LinearMap.id g.hom x y)

@[simp↓]
theorem whiskerRight_tmul (f : X ⟶ X') (Y : EquivariantModuleCat.{u} A Γ) (x : X) (y : Y) :
    (f ▷ Y).hom (tmul A x y) = tmul A (f.hom x) y :=
  (LinearMap.congr_fun (whiskerRight_hom f Y) _).trans (map_tmul A f.hom LinearMap.id x y)

/-- Equivariant morphisms out of a tensor product agree if they agree on pure tensors. -/
theorem tensor_ext {Z : EquivariantModuleCat.{u} A Γ} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X) (y : Y), f.hom (tmul A x y) = g.hom (tmul A x y)) : f = g :=
  hom_ext (SemilinearTensor.ext A (D := X) (D' := Y) h)

/-- Equivariant morphisms out of a left-associated triple tensor product are determined
by their values on pure tensors. -/
theorem tensor_ext_threefold {Z T : EquivariantModuleCat.{u} A Γ}
    {f g : (X ⊗ Y) ⊗ Z ⟶ T}
    (h : ∀ (x : X) (y : Y) (z : Z),
      f.hom (tmul A (tmul A x y) z) = g.hom (tmul A (tmul A x y) z)) : f = g :=
  hom_ext (SemilinearTensor.ext_threefold A (D := X) (D' := Y) (D'' := Z) h)

section TensorLift

variable {Z : EquivariantModuleCat.{u} A Γ} (b : X →ₗ[A] Y →ₗ[A] Z)
    (he : ∀ (γ : Γ) (x : X) (y : Y), b (γ • x) (γ • y) = γ • b x y)

/-- An equivariant bilinear map induces a morphism out of the diagonal tensor product. -/
def tensorLift : X ⊗ Y ⟶ Z := by
  let l := (TensorProduct.lift b).comp (equiv A X Y A).toLinearMap
  have hl (γ : Γ) (z : SemilinearTensor A X Y) : l (γ • z) = γ • l z := by
    induction z using SemilinearTensor.induction_on with
    | tmul x y => simp [l, he]
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
  exact homMk l hl

/-- The induced morphism evaluates the bilinear map on pure tensors. -/
@[simp] theorem tensorLift_tmul (x : X) (y : Y) :
    (tensorLift b he).hom (tmul A x y) = b x y :=
  (congrArg (TensorProduct.lift b) (equiv_tmul A (R := A) x y)).trans
    (TensorProduct.lift.tmul (f' := b) x y)

/-- The pure-tensor formula determines the equivariant lift. -/
theorem tensorLift_unique (g : X ⊗ Y ⟶ Z)
    (h : ∀ (x : X) (y : Y), g.hom (tmul A x y) = b x y) : g = tensorLift b he :=
  tensor_ext fun x y ↦ (h x y).trans (tensorLift_tmul b he x y).symm

end TensorLift

variable (X Y Z : EquivariantModuleCat.{u} A Γ)

@[simp] theorem associator_hom_hom :
    (α_ X Y Z).hom.hom = (SemilinearTensor.assoc A X Y Z).toLinearMap :=
  isoMk_hom_hom _ _

@[simp] theorem associator_inv_hom :
    (α_ X Y Z).inv.hom = (SemilinearTensor.assoc A X Y Z).symm.toLinearMap :=
  isoMk_inv_hom _ _

@[simp] theorem leftUnitor_hom_hom : (λ_ X).hom.hom = (lid A X).toLinearMap :=
  isoMk_hom_hom _ _

@[simp] theorem leftUnitor_inv_hom : (λ_ X).inv.hom = (lid A X).symm.toLinearMap :=
  isoMk_inv_hom _ _

@[simp] theorem rightUnitor_hom_hom : (ρ_ X).hom.hom = (rid A X).toLinearMap :=
  isoMk_hom_hom _ _

@[simp] theorem rightUnitor_inv_hom : (ρ_ X).inv.hom = (rid A X).symm.toLinearMap :=
  isoMk_inv_hom _ _

@[simp↓]
theorem associator_hom_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom (tmul A (tmul A x y) z) = tmul A x (tmul A y z) :=
  (LinearMap.congr_fun (associator_hom_hom X Y Z) _).trans (assoc_tmul (L := A) x y z)

@[simp↓]
theorem associator_inv_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv.hom (tmul A x (tmul A y z)) = tmul A (tmul A x y) z :=
  (LinearMap.congr_fun (associator_inv_hom X Y Z) _).trans (assoc_symm_tmul (L := A) x y z)

@[simp↓]
theorem leftUnitor_hom_tmul (a : A) (x : X) :
    (λ_ X).hom.hom (tmul A a x) = a • x :=
  (LinearMap.congr_fun (leftUnitor_hom_hom X) _).trans (lid_tmul a x)

@[simp↓]
theorem rightUnitor_hom_tmul (x : X) (a : A) :
    (ρ_ X).hom.hom (tmul A x a) = a • x :=
  (LinearMap.congr_fun (rightUnitor_hom_hom X) _).trans (rid_tmul x a)

@[simp↓]
theorem leftUnitor_inv_apply (x : X) : (λ_ X).inv.hom x = tmul A (1 : A) x :=
  (LinearMap.congr_fun (leftUnitor_inv_hom X) x).trans (lid_symm_apply x)

@[simp↓]
theorem rightUnitor_inv_apply (x : X) : (ρ_ X).inv.hom x = tmul A x (1 : A) :=
  (LinearMap.congr_fun (rightUnitor_inv_hom X) x).trans (rid_symm_apply x)

variable (A Γ)

/-- The tensor comparison identifies the two underlying modules. The unit comparison is
the identity on the coefficient ring. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget.{u} A Γ) where
  μIso X Y := (equiv A X Y A).symm.toModuleIso
  εIso := Iso.refl _
  -- The projections of `toModuleIso` are the two linear maps of `equiv`.
  -- Whiskering gives `lTensor` or `rTensor`, defined by tensoring with the identity.
  whiskerLeft_eq X _ _ g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerLeft, LinearMap.comp_assoc]
    exact (whiskerLeft_hom X g).trans (SemilinearTensor.map_def A _ _)
  whiskerRight_eq f Y := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_whiskerRight, LinearMap.comp_assoc]
    exact (whiskerRight_hom f Y).trans (SemilinearTensor.map_def A _ _)
  tensorHom_eq f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_tensorHom, LinearMap.comp_assoc]
    exact (tensorHom_hom f g).trans (SemilinearTensor.map_def A _ _)
  -- The bundled targets prevent rewriting the inner module isomorphisms by
  -- `Iso.trans_hom`. The transport equations compare the underlying linear maps directly.
  associator_eq X Y Z := ModuleCat.hom_ext <|
    (associator_hom_hom X Y Z).trans (SemilinearTensor.assoc_def A X Y Z)
  leftUnitor_eq X := ModuleCat.hom_ext <|
    (leftUnitor_hom_hom X).trans <| (SemilinearTensor.lid_def A X).trans <|
      congrArg (fun m : A ⊗[A] X →ₗ[A] A ⊗[A] X ↦
        (TensorProduct.lid A X).toLinearMap.comp (m.comp (equiv A A X A).toLinearMap))
        TensorProduct.map_id.symm
  rightUnitor_eq X := ModuleCat.hom_ext <|
    (rightUnitor_hom_hom X).trans <| (SemilinearTensor.rid_def A X).trans <|
      congrArg (fun m : X ⊗[A] A →ₗ[A] X ⊗[A] A ↦
        (TensorProduct.rid A X).toLinearMap.comp (m.comp (equiv A X A A).toLinearMap))
        TensorProduct.map_id.symm

/-- Equivariant modules in the universe of the ring form a monoidal category under the
diagonal tensor product with the ring as unit. -/
instance instMonoidalCategory : MonoidalCategory (EquivariantModuleCat.{u} A Γ) :=
  Monoidal.induced _ (inducingFunctorData A Γ)

/-- Forgetting the semilinear action is monoidal. -/
instance instForgetMonoidal : (forget.{u} A Γ).Monoidal :=
  Monoidal.fromInducedMonoidal _ (inducingFunctorData A Γ)

@[simp] theorem forget_ε : ε (forget.{u} A Γ) = 𝟙 (ModuleCat.of A A) := (rfl)

@[simp] theorem forget_η : η (forget.{u} A Γ) = 𝟙 (ModuleCat.of A A) := (rfl)

variable {A Γ}

@[simp] theorem forget_μ_tmul (x : X) (y : Y) :
    (μ (forget A Γ) X Y).hom (x ⊗ₜ[A] y) = tmul A x y :=
  equiv_symm_tmul A x y

@[simp] theorem forget_δ_tmul (x : X) (y : Y) :
    (δ (forget A Γ) X Y).hom (tmul A x y) = x ⊗ₜ[A] y :=
  equiv_tmul A x y

end TauCeti.EquivariantModuleCat
