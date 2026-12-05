/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# Finitely generated free modules

For a ring `R`, `TauCeti.isFreeModule R` is the object property of `ModuleCat R` of being a free
`R`-module, and `TauCeti.isFreeFiniteModule R` is its meet with Mathlib's `ModuleCat.isFG R`: the
finitely generated free `R`-modules. The objects of the full subcategory of
`TauCeti.isFreeFiniteModule R` carry `Module.Free R` and `Module.Finite R` instances. For `R = ℤ`
these are the lattices `ℤⁿ`.

## Main definitions

* `TauCeti.isFreeModule`: the free modules.
* `TauCeti.isFreeFiniteModule`: the finitely generated free modules.

## Main results

* `TauCeti.isFreeModule_iff`, `TauCeti.isFreeFiniteModule_iff`: membership.
* The finitely generated free modules are closed under finite products, so their full subcategory
  has finite biproducts.
* `TauCeti.not_isIdempotentComplete_isFreeFiniteModule_prod`: over a product `R × S` of two nonzero
  commutative rings, the finitely generated free modules are not idempotent complete.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable (R : Type u) [Ring R]

/-- Free modules, as a property of objects of `ModuleCat R`. -/
def isFreeModule : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Free R M

/-- Finitely generated free modules, as a property of objects of `ModuleCat R`. -/
def isFreeFiniteModule : ObjectProperty (ModuleCat.{v} R) :=
  isFreeModule R ⊓ ModuleCat.isFG R

variable {R}

theorem isFreeModule_iff {M : ModuleCat.{v} R} : isFreeModule R M ↔ Module.Free R M :=
  Iff.rfl

theorem isFreeFiniteModule_iff {M : ModuleCat.{v} R} :
    isFreeFiniteModule R M ↔ Module.Free R M ∧ Module.Finite R M :=
  Iff.rfl

instance (M : (isFreeFiniteModule.{v} R).FullSubcategory) : Module.Free R M.obj :=
  (isFreeFiniteModule_iff.1 M.property).1

instance (M : (isFreeFiniteModule.{v} R).FullSubcategory) : Module.Finite R M.obj :=
  (isFreeFiniteModule_iff.1 M.property).2

instance : (isFreeModule.{v} R).IsClosedUnderIsomorphisms where
  of_iso e h := by
    have := isFreeModule_iff.mp h
    exact isFreeModule_iff.mpr (Module.Free.of_equiv e.toLinearEquiv)

instance : (isFreeFiniteModule.{v} R).IsClosedUnderIsomorphisms := by
  unfold isFreeFiniteModule
  infer_instance

instance : (isFreeFiniteModule.{v} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    isFreeFiniteModule_iff.mpr ⟨inferInstance, inferInstance⟩⟩

instance : (isFreeFiniteModule.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    obtain ⟨_, _⟩ := isFreeFiniteModule_iff.mp hM
    obtain ⟨_, _⟩ := isFreeFiniteModule_iff.mp hN
    let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm
    exact isFreeFiniteModule_iff.mpr ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

/-- **Finitely generated free modules are closed under finite products**, so their full
subcategory has finite biproducts. -/
instance : (isFreeFiniteModule.{v} R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Finite free modules contain the tensor unit and are closed under tensor products. -/
instance (S : Type u) [CommRing S] : (isFreeFiniteModule S).IsMonoidal where
  prop_unit := isFreeFiniteModule_iff.mpr ⟨Module.Free.self S, (ModuleCat.isFG S).prop_unit⟩
  prop_tensor M N hM hN := by
    obtain ⟨hMfree, hMfin⟩ := isFreeFiniteModule_iff.mp hM
    obtain ⟨hNfree, hNfin⟩ := isFreeFiniteModule_iff.mp hN
    exact isFreeFiniteModule_iff.mpr
      ⟨Module.Free.tensor, ObjectProperty.prop_tensor (P₁ := ModuleCat.isFG S)
        (P₂ := ModuleCat.isFG S) (Q := ModuleCat.isFG S) (X₁ := M) (X₂ := N) hMfin hNfin⟩

/-- **The finitely generated free modules over a product of two nonzero rings are not idempotent
complete.** The idempotent `(1, 0)` of `R × S` would split through a free module killed
by `(0, 1)`, which is zero since a nonzero free module is faithful. -/
theorem not_isIdempotentComplete_isFreeFiniteModule_prod (R S : Type u) [Ring R]
    [Ring S] [Nontrivial R] [Nontrivial S] :
    ¬ IsIdempotentComplete (isFreeFiniteModule.{u} (R × S)).FullSubcategory := by
  intro h
  let X : (isFreeFiniteModule.{u} (R × S)).FullSubcategory :=
    ⟨ModuleCat.of (R × S) (R × S), isFreeFiniteModule_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  -- `(1, 0)` is central, so multiplication by it is `R × S`-linear.
  have hc (a : R × S) : ((1, 0) : R × S) * a = a * (1, 0) := by ext <;> simp
  let c : (R × S) →ₗ[R × S] (R × S) :=
    { toFun x := ((1, 0) : R × S) * x
      map_add' := mul_add _
      map_smul' a x := by
        rw [smul_eq_mul, smul_eq_mul, RingHom.id_apply, ← mul_assoc, ← mul_assoc, hc] }
  let e : X ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom c)
  obtain ⟨Y, i, p, hip, hpi⟩ := h.idempotents_split X e (by
    ext <;> simp [e, c, ObjectProperty.FullSubcategory.comp_hom])
  have hi (y : Y.obj) : p.hom.hom (i.hom.hom y) = y := by
    simpa using congrArg (fun f ↦ f.hom.hom y) hip
  have hpi' (x : R × S) : i.hom.hom (p.hom.hom x) = ((1, 0) : R × S) • x := by
    simpa [e, c] using congrArg (fun f ↦ f.hom.hom x) hpi
  -- `Y` is killed by `(0, 1)`, so it is zero.
  have hY : Subsingleton Y.obj := by
    by_contra hns
    have := not_subsingleton_iff_nontrivial.1 hns
    -- The idempotents `(0, 1)` and `(1, 0)` are orthogonal.
    have horth : ((0, 1) : R × S) * (1, 0) = 0 := by simp
    have h01 : ((0, 1) : R × S) = 0 := eq_of_smul_eq_smul fun y : Y.obj ↦ by
      have hiy : i.hom.hom y = ((1, 0) : R × S) • i.hom.hom y := by rw [← hpi', hi]
      calc ((0, 1) : R × S) • y = p.hom.hom (((0, 1) : R × S) • i.hom.hom y) := by
            rw [map_smul, hi]
        _ = p.hom.hom ((((0, 1) : R × S) * (1, 0)) • i.hom.hom y) := by rw [← smul_smul, ← hiy]
        _ = (0 : R × S) • y := by rw [horth, zero_smul, map_zero, zero_smul]
    simp [Prod.ext_iff] at h01
  have h1 := hpi' (1, 1)
  rw [Subsingleton.elim (p.hom.hom _) 0, map_zero] at h1
  simpa using congrArg Prod.fst h1

end TauCeti
