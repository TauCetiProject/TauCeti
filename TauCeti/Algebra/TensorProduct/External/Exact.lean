/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Hom
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Basic

/-!
# Short exact sequences of external tensor products

The tensor product of module maps is linear over the tensor product algebra `A ⊗[k] B`, acting
externally. Its underlying linear map is the image of the pure tensor of the two maps under
`TensorProduct.externalHomMap`.

Tensoring a short complex in either variable preserves short exactness when the fixed
factor is flat over the commutative ground ring. Over a field this condition is automatic,
independently of finite dimensionality, commutativity of the acting algebras, or semisimplicity.

This supplies separate exactness in the finite algebra model of the ordinary Deligne product:
Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (AMS, 2015), Definitions 1.8.5–6
and Proposition 1.11.2(iii)–(iv). The universal property is a separate result.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory

universe uk uA uB v w

namespace TauCeti.Algebra.TensorProduct.External

variable {k : Type uk} {A : Type uA} {B : Type uB}
  [CommSemiring k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The tensor product of left modules, with the external tensor product algebra action. -/
abbrev moduleCat (X : Type v) (Y : Type w)
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y] :
    ModuleCat.{max v w} (A ⊗[k] B) :=
  letI := leftAction k A B X Y
  ModuleCat.of (A ⊗[k] B) (X ⊗[k] Y)

end TauCeti.Algebra.TensorProduct.External

namespace LinearMap

open TauCeti.Algebra.TensorProduct.External

section CommSemiring

variable {k : Type uk} {A : Type uA} {B : Type uB}
  [CommSemiring k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {X X' X'' : Type v} {Y Y' Y'' : Type w}
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  [AddCommGroup X'] [Module k X'] [Module A X'] [IsScalarTower k A X']
  [AddCommGroup X''] [Module k X''] [Module A X''] [IsScalarTower k A X'']
  [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y]
  [AddCommGroup Y'] [Module k Y'] [Module B Y'] [IsScalarTower k B Y']
  [AddCommGroup Y''] [Module k Y''] [Module B Y''] [IsScalarTower k B Y'']

/-- Tensoring module maps gives a morphism for the external tensor product algebra actions. -/
def externalTensor (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    moduleCat (k := k) (A := A) (B := B) X Y ⟶ moduleCat (k := k) X' Y' :=
  letI := leftAction k A B X Y
  letI := leftAction k A B X' Y'
  ModuleCat.ofHom
    { toFun := TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
      map_add' := _root_.map_add _
      map_smul' := TauCeti.BialgebraModule.tensorPairAction_natural k f g }

/-- Over the ground ring, the external tensor of module maps is their tensor product map. -/
theorem externalTensor_hom_restrictScalars (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    (externalTensor (k := k) f g).hom.restrictScalars k =
      TensorProduct.map (f.restrictScalars k) (g.restrictScalars k) :=
  (rfl)

/-- The underlying linear map of the external tensor of two morphisms is the
image of their pure tensor under the Hom comparison map. -/
theorem externalTensor_hom (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    (externalTensor (k := k) f g).hom =
      TensorProduct.externalHomMap k A B X Y X' Y' (f ⊗ₜ[k] g) := by
  apply LinearMap.restrictScalars_injective k
  rw [externalTensor_hom_restrictScalars]
  exact TensorProduct.ext' fun x y ↦ by
    simp only [TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
      TensorProduct.externalHomMap_tmul_apply]

/-- The external tensor map applies each map to its own pure tensor factor.

The coercion is taken at the underlying tensor products, to which `simp` reduces the carriers of
`moduleCat`, so that the lemma applies to `(externalTensor f g).hom (x ⊗ₜ y)` downstream. -/
@[simp] theorem externalTensor_tmul (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') (x : X) (y : Y) :
    DFunLike.coe (F := X ⊗[k] Y →ₗ[A ⊗[k] B] X' ⊗[k] Y') (externalTensor (k := k) f g).hom
      (x ⊗ₜ[k] y) = f x ⊗ₜ[k] g y :=
  TensorProduct.map_tmul (f.restrictScalars k) (g.restrictScalars k) x y

/-- External tensoring of maps respects composition. -/
theorem externalTensor_comp (f : X →ₗ[A] X') (f' : X' →ₗ[A] X'')
    (g : Y →ₗ[B] Y') (g' : Y' →ₗ[B] Y'') :
    externalTensor (k := k) f g ≫ externalTensor (k := k) f' g' =
      externalTensor (k := k) (f'.comp f) (g'.comp g) := by
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective k
  exact (TensorProduct.map_comp _ _ _ _).symm

variable (k A B X Y) in
/-- The external tensor of two identity maps is the identity morphism. -/
@[simp] theorem externalTensor_id :
    externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) (LinearMap.id : Y →ₗ[B] Y) =
      𝟙 (moduleCat (k := k) X Y) := by
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective k
  exact TensorProduct.map_id

/-- The external tensor with a zero map in the first variable is zero. -/
@[simp] theorem externalTensor_zero_left (g : Y →ₗ[B] Y') :
    externalTensor (k := k) (0 : X →ₗ[A] X') g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective k
  exact TensorProduct.map_zero_left _

/-- The external tensor with a zero map in the second variable is zero. -/
@[simp] theorem externalTensor_zero_right (f : X →ₗ[A] X') :
    externalTensor (k := k) f (0 : Y →ₗ[B] Y') = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective k
  exact TensorProduct.map_zero_right _

/-- Tensor a short complex in its first variable with a fixed second module. -/
def externalTensorShortComplexRight (f : X →ₗ[A] X') (g : X' →ₗ[A] X'')
    (h : g.comp f = 0)
    (Y : Type w) [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y] :
    ShortComplex (ModuleCat.{max v w} (A ⊗[k] B)) :=
  ShortComplex.mk (externalTensor (k := k) f (LinearMap.id : Y →ₗ[B] Y))
    (externalTensor (k := k) g (LinearMap.id : Y →ₗ[B] Y)) (by
      rw [externalTensor_comp, h, externalTensor_zero_left])

section Projections

variable (f : X →ₗ[A] X') (g : X' →ₗ[A] X'') (h : g.comp f = 0)
  (Y : Type w) [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y]

/-- The first object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexRight_X₁ :
    (externalTensorShortComplexRight (k := k) (B := B) f g h Y).X₁ = moduleCat (k := k) X Y :=
  (rfl)

/-- The middle object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexRight_X₂ :
    (externalTensorShortComplexRight (k := k) (B := B) f g h Y).X₂ = moduleCat (k := k) X' Y :=
  (rfl)

/-- The last object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexRight_X₃ :
    (externalTensorShortComplexRight (k := k) (B := B) f g h Y).X₃ = moduleCat (k := k) X'' Y :=
  (rfl)

/-- The first arrow is the external tensor map, up to the identifications of the objects. -/
@[simp] theorem externalTensorShortComplexRight_f :
    (externalTensorShortComplexRight (k := k) (B := B) f g h Y).f =
      eqToHom (externalTensorShortComplexRight_X₁ f g h Y) ≫
        externalTensor (k := k) f (LinearMap.id : Y →ₗ[B] Y) ≫
          eqToHom (externalTensorShortComplexRight_X₂ f g h Y).symm :=
  (rfl)

/-- The second arrow is the external tensor map, up to the identifications of the objects. -/
@[simp] theorem externalTensorShortComplexRight_g :
    (externalTensorShortComplexRight (k := k) (B := B) f g h Y).g =
      eqToHom (externalTensorShortComplexRight_X₂ f g h Y) ≫
        externalTensor (k := k) g (LinearMap.id : Y →ₗ[B] Y) ≫
          eqToHom (externalTensorShortComplexRight_X₃ f g h Y).symm :=
  (rfl)

/-- The short complex is the one formed by the two external tensor maps. -/
theorem externalTensorShortComplexRight_eq_mk :
    externalTensorShortComplexRight (k := k) (B := B) f g h Y =
      ShortComplex.mk (externalTensor (k := k) f (LinearMap.id : Y →ₗ[B] Y))
        (externalTensor (k := k) g (LinearMap.id : Y →ₗ[B] Y)) (by
          rw [externalTensor_comp, h, externalTensor_zero_left]) :=
  (rfl)

end Projections

/-- Tensor a fixed first module with a short complex in its second variable. -/
def externalTensorShortComplexLeft (X : Type v)
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    (f : Y →ₗ[B] Y') (g : Y' →ₗ[B] Y'') (h : g.comp f = 0) :
    ShortComplex (ModuleCat.{max v w} (A ⊗[k] B)) :=
  ShortComplex.mk (externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) f)
    (externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) g) (by
      rw [externalTensor_comp, h, externalTensor_zero_right])

section Projections

variable (X : Type v) [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  (f : Y →ₗ[B] Y') (g : Y' →ₗ[B] Y'') (h : g.comp f = 0)

/-- The first object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexLeft_X₁ :
    (externalTensorShortComplexLeft (k := k) (A := A) X f g h).X₁ = moduleCat (k := k) X Y :=
  (rfl)

/-- The middle object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexLeft_X₂ :
    (externalTensorShortComplexLeft (k := k) (A := A) X f g h).X₂ = moduleCat (k := k) X Y' :=
  (rfl)

/-- The last object is the external tensor product of the corresponding modules. -/
@[simp] theorem externalTensorShortComplexLeft_X₃ :
    (externalTensorShortComplexLeft (k := k) (A := A) X f g h).X₃ = moduleCat (k := k) X Y'' :=
  (rfl)

/-- The first arrow is the external tensor map, up to the identifications of the objects. -/
@[simp] theorem externalTensorShortComplexLeft_f :
    (externalTensorShortComplexLeft (k := k) (A := A) X f g h).f =
      eqToHom (externalTensorShortComplexLeft_X₁ X f g h) ≫
        externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) f ≫
          eqToHom (externalTensorShortComplexLeft_X₂ X f g h).symm :=
  (rfl)

/-- The second arrow is the external tensor map, up to the identifications of the objects. -/
@[simp] theorem externalTensorShortComplexLeft_g :
    (externalTensorShortComplexLeft (k := k) (A := A) X f g h).g =
      eqToHom (externalTensorShortComplexLeft_X₂ X f g h) ≫
        externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) g ≫
          eqToHom (externalTensorShortComplexLeft_X₃ X f g h).symm :=
  (rfl)

/-- The short complex is the one formed by the two external tensor maps. -/
theorem externalTensorShortComplexLeft_eq_mk :
    externalTensorShortComplexLeft (k := k) (A := A) X f g h =
      ShortComplex.mk (externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) f)
        (externalTensor (k := k) (LinearMap.id : X →ₗ[A] X) g) (by
          rw [externalTensor_comp, h, externalTensor_zero_right]) :=
  (rfl)

end Projections

end CommSemiring

section CommRing

variable {k : Type uk} {A : Type uA} {B : Type uB}
  [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {X X' X'' : Type v} {Y Y' Y'' : Type w}
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  [AddCommGroup X'] [Module k X'] [Module A X'] [IsScalarTower k A X']
  [AddCommGroup X''] [Module k X''] [Module A X''] [IsScalarTower k A X'']
  [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y]
  [AddCommGroup Y'] [Module k Y'] [Module B Y'] [IsScalarTower k B Y']
  [AddCommGroup Y''] [Module k Y''] [Module B Y''] [IsScalarTower k B Y'']

/-- A ground-flat second factor preserves short exact sequences of first-factor modules. -/
theorem externalTensorShortComplexRight_shortExact [Module.Flat k Y]
    (f : X →ₗ[A] X') (g : X' →ₗ[A] X'')
    (inj : Function.Injective f) (ex : Function.Exact f g) (surj : Function.Surjective g) :
    ShortComplex.ShortExact
      (externalTensorShortComplexRight (k := k) (B := B) f g ex.linearMap_comp_eq_zero Y) := by
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.rTensor_exact Y (f := f.restrictScalars k) (g := g.restrictScalars k) ex
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := Y) (f.restrictScalars k) inj
  · exact LinearMap.rTensor_surjective Y (g := g.restrictScalars k) surj

/-- A ground-flat first factor preserves short exact sequences of second-factor modules. -/
theorem externalTensorShortComplexLeft_shortExact [Module.Flat k X]
    (f : Y →ₗ[B] Y') (g : Y' →ₗ[B] Y'')
    (inj : Function.Injective f) (ex : Function.Exact f g) (surj : Function.Surjective g) :
    ShortComplex.ShortExact
      (externalTensorShortComplexLeft (k := k) (A := A) X f g ex.linearMap_comp_eq_zero) := by
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.lTensor_exact X (f := f.restrictScalars k) (g := g.restrictScalars k) ex
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := X) (f.restrictScalars k) inj
  · exact LinearMap.lTensor_surjective X (g := g.restrictScalars k) surj

end CommRing

end LinearMap
