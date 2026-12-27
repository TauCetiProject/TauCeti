/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.External.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Basic

/-!
# Short exact sequences of external tensor products

The external tensor of module maps is linear over the tensor algebra. Tensoring a short
complex in either variable preserves short exactness when the fixed factor is flat over the
commutative ground ring. Over a field this condition is automatic, independently of finite
dimensionality, commutativity of the acting algebras, or semisimplicity.

This supplies separate exactness in the finite algebra model of the ordinary Deligne product:
Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* (AMS, 2015), Definitions 1.8.5–6
and Proposition 1.11.2(iii)–(iv). The universal property and Hom comparison are separate results.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace TauCeti.Algebra.TensorProduct.External

universe u v

variable {k A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The tensor product of left modules, with its actual tensor-algebra action. -/
abbrev moduleCat (X Y : Type v)
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y] :
    ModuleCat.{v} (A ⊗[k] B) :=
  letI := leftAction k A B X Y
  ModuleCat.of (A ⊗[k] B) (X ⊗[k] Y)

variable {X X' X'' Y Y' Y'' : Type v}
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
  [AddCommGroup X'] [Module k X'] [Module A X'] [IsScalarTower k A X']
  [AddCommGroup X''] [Module k X''] [Module A X''] [IsScalarTower k A X'']
  [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y]
  [AddCommGroup Y'] [Module k Y'] [Module B Y'] [IsScalarTower k B Y']
  [AddCommGroup Y''] [Module k Y''] [Module B Y''] [IsScalarTower k B Y'']

/-- Tensoring module maps gives a morphism for the external tensor-algebra actions. -/
@[expose] def map (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') :
    moduleCat (k := k) (A := A) (B := B) X Y ⟶ moduleCat (k := k) X' Y' :=
  letI := leftAction k A B X Y
  letI := leftAction k A B X' Y'
  ModuleCat.ofHom
    { toFun := TensorProduct.map (f.restrictScalars k) (g.restrictScalars k)
      map_add' := map_add _
      map_smul' := BialgebraModule.tensorPairAction_natural k f g }

/-- The external tensor map applies each map to its own pure tensor factor. -/
@[simp] theorem map_tmul (f : X →ₗ[A] X') (g : Y →ₗ[B] Y') (x : X) (y : Y) :
    map (k := k) f g (x ⊗ₜ[k] y) = f x ⊗ₜ[k] g y := rfl

/-- External tensoring of maps respects composition. -/
theorem map_comp (f : X →ₗ[A] X') (f' : X' →ₗ[A] X'')
    (g : Y →ₗ[B] Y') (g' : Y' →ₗ[B] Y'') :
    map (k := k) f g ≫ map (k := k) f' g' = map (k := k) (f'.comp f) (g'.comp g) := by
  apply ModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective k
  exact (TensorProduct.map_comp _ _ _ _).symm

/-- Tensor a short complex in its first variable with a fixed second module. -/
@[expose] def shortComplexRight (f : X →ₗ[A] X') (g : X' →ₗ[A] X'') (h : g.comp f = 0)
    (Y : Type v) [AddCommGroup Y] [Module k Y] [Module B Y] [IsScalarTower k B Y] :
    ShortComplex (ModuleCat.{v} (A ⊗[k] B)) :=
  ShortComplex.mk (map (k := k) f (LinearMap.id : Y →ₗ[B] Y))
    (map (k := k) g (LinearMap.id : Y →ₗ[B] Y)) (by
      rw [map_comp, h]
      apply ModuleCat.hom_ext
      apply LinearMap.restrictScalars_injective k
      exact TensorProduct.map_zero_left _)

/-- Tensor a fixed first module with a short complex in its second variable. -/
@[expose] def shortComplexLeft (X : Type v)
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X]
    (f : Y →ₗ[B] Y') (g : Y' →ₗ[B] Y'') (h : g.comp f = 0) :
    ShortComplex (ModuleCat.{v} (A ⊗[k] B)) :=
  ShortComplex.mk (map (k := k) (LinearMap.id : X →ₗ[A] X) f)
    (map (k := k) (LinearMap.id : X →ₗ[A] X) g) (by
      rw [map_comp, h]
      apply ModuleCat.hom_ext
      apply LinearMap.restrictScalars_injective k
      exact TensorProduct.map_zero_right _)

/-- A ground-flat second factor preserves short exact sequences of first-factor modules. -/
theorem shortComplexRight_shortExact [Module.Flat k Y]
    (f : X →ₗ[A] X') (g : X' →ₗ[A] X'')
    (inj : Function.Injective f) (ex : Function.Exact f g) (surj : Function.Surjective g) :
    (shortComplexRight (k := k) (B := B) f g ex.linearMap_comp_eq_zero Y).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.rTensor_exact Y (f := f.restrictScalars k) (g := g.restrictScalars k) ex
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := Y) (f.restrictScalars k) inj
  · exact LinearMap.rTensor_surjective Y (g := g.restrictScalars k) surj

/-- A ground-flat first factor preserves short exact sequences of second-factor modules. -/
theorem shortComplexLeft_shortExact [Module.Flat k X]
    (f : Y →ₗ[B] Y') (g : Y' →ₗ[B] Y'')
    (inj : Function.Injective f) (ex : Function.Exact f g) (surj : Function.Surjective g) :
    (shortComplexLeft (k := k) (A := A) X f g ex.linearMap_comp_eq_zero).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact Module.Flat.lTensor_exact X (f := f.restrictScalars k) (g := g.restrictScalars k) ex
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := X) (f.restrictScalars k) inj
  · exact LinearMap.lTensor_surjective X (g := g.restrictScalars k) surj

end TauCeti.Algebra.TensorProduct.External
