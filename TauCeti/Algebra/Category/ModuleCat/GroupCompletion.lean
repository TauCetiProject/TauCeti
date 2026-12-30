/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Category.SemimoduleCat.AddGroup

import TauCeti.RingTheory.TensorProduct.GroupCompletion

/-!
# Modules over the group completion of a semiring

Let `A` be a semiring. A module over its group completion `ℤ ⊗[ℕ] A` is the same as an `A`-module
whose underlying additive monoid is a group: the integers act on such a module in a unique way,
and every `A`-linear map commutes with this action. So the modules over the ring `ℤ ⊗[ℕ] A` form a
full subcategory of the `A`-modules. This subcategory is closed under limits and colimits of every
shape, by the instances for `SemimoduleCat.isAddGroup`.

## Main definitions

* `ModuleCat.restrictGroupCompletion A`: the functor from `ℤ ⊗[ℕ] A`-modules to `A`-modules that
  restricts scalars along `a ↦ 1 ⊗ a`. It is full and faithful.

## Main results

* `ModuleCat.essImage_restrictGroupCompletion`: the essential image of
  `ModuleCat.restrictGroupCompletion A` is `SemimoduleCat.isAddGroup A`.

## References

* B. Toën, M. Vaquié, *Au-dessous de Spec ℤ*, J. K-Theory 3 (2009), 437–500, proof of
  Proposition 3.3.
* J. Borger, J. Jun, *Facets of module theory over semirings*,
  [arXiv:2405.18645](https://arxiv.org/abs/2405.18645), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe v u

variable (A : Type u) [Semiring A]

namespace ModuleCat

/-- A module over the group completion `ℤ ⊗[ℕ] A` is a module over `A`, where `a` acts as
`1 ⊗ a`. -/
abbrev moduleOfGroupCompletion (N : ModuleCat.{v} (ℤ ⊗[ℕ] A)) : Module A N :=
  Module.compHom N (Algebra.TensorProduct.includeRight : A →ₐ[ℕ] ℤ ⊗[ℕ] A).toRingHom

attribute [local instance] moduleOfGroupCompletion

variable {A} in
/-- The action of `a : A` on a module over the group completion is the action of `1 ⊗ a`. -/
theorem moduleOfGroupCompletion_smul_def (N : ModuleCat.{v} (ℤ ⊗[ℕ] A)) (a : A) (x : N) :
    a • x = (1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • x :=
  rfl

/-- **Restriction of scalars from the group completion**: the functor from modules over the ring
`ℤ ⊗[ℕ] A` to modules over the semiring `A`, where `a` acts as `1 ⊗ a`. -/
@[expose, simps]
def restrictGroupCompletion : ModuleCat.{v} (ℤ ⊗[ℕ] A) ⥤ SemimoduleCat.{v} A where
  obj N := .of A N
  map f := SemimoduleCat.ofHom
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' a x := by simp only [moduleOfGroupCompletion_smul_def, map_smul, RingHom.id_apply] }

variable {A}

instance : (restrictGroupCompletion.{v} A).Faithful where
  map_injective h := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    congr(SemimoduleCat.Hom.hom $h x)

instance : (restrictGroupCompletion.{v} A).Full where
  map_surjective {N P} f :=
    let g : N →+ P := f.hom.toAddMonoidHom
    have hg (a : A) (x : N) :
        g ((1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • x) = (1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • g x := by
      rw [← moduleOfGroupCompletion_smul_def, ← moduleOfGroupCompletion_smul_def]
      exact f.hom.map_smul a x
    ⟨ofHom { g with map_smul' := Algebra.TensorProduct.int_map_smul g hg }, rfl⟩

/-- **The modules over the group completion are the modules whose underlying monoid is a group.** -/
theorem essImage_restrictGroupCompletion :
    (restrictGroupCompletion.{v} A).essImage = SemimoduleCat.isAddGroup A := by
  ext M
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    refine SemimoduleCat.isAddGroup_iff.mpr fun m ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x, e.hom.hom x = m := ⟨e.inv.hom m, by simp⟩
    exact (AddGroup.isAddUnit (α := N) x).map e.hom.hom
  · intro h
    choose neg hneg using fun m ↦ (SemimoduleCat.isAddGroup_iff.mp h m).exists_neg'
    let : Neg M := ⟨neg⟩
    let : AddCommGroup M :=
      { SemimoduleCat.isAddCommMonoid M with
        zsmul := zsmulRec
        neg_add_cancel := hneg }
    let : Module (ℤ ⊗[ℕ] A) M := TensorProduct.Algebra.module
    have hsmul (a : A) (m : M) : (1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • m = a • m := by
      rw [TensorProduct.Algebra.smul_def, one_zsmul]
    let e : (restrictGroupCompletion.{v} A).obj (of (ℤ ⊗[ℕ] A) M) ≃ₗ[A] M :=
      { AddEquiv.refl M with
        map_smul' a m :=
          (moduleOfGroupCompletion_smul_def (of (ℤ ⊗[ℕ] A) M) a m).trans (hsmul a m) }
    exact ⟨of (ℤ ⊗[ℕ] A) M, ⟨e.toModuleIsoₛ⟩⟩

end ModuleCat
