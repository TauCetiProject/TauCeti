/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# The abelian category of equivariant modules, and Schur's lemma

Let a monoid `Γ` act on a ring `A`. The category `EquivariantModuleCat A Γ` of `Γ`-equivariant
`A`-modules is abelian, because it is equivalent to the category of modules over the skew monoid
algebra. Its simple objects are the nonzero equivariant modules without proper `Γ`-stable
submodules. So Schur's lemma holds: a nonzero equivariant map between two such modules is bijective,
and by Mathlib's `CategoryTheory.isIso_iff_ne_zero` the endomorphism ring of a simple object is a
division ring. If `A` is a field, this is Schur's lemma for semilinear representations.

## Main results

* `TauCeti.EquivariantModuleCat.simple_iff`: simple objects in terms of stable submodules.
* `TauCeti.EquivariantModuleCat.bijective_of_ne_zero`: **Schur's lemma**.
* `TauCeti.EquivariantModuleCat.mono_iff_injective`,
  `TauCeti.EquivariantModuleCat.epi_iff_surjective` and
  `TauCeti.EquivariantModuleCat.isIso_iff_bijective`: categorical properties of an equivariant map
  in terms of elements.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview* (2005),
  Lemma 4.2.4.
-/

public noncomputable section

open CategoryTheory

universe v u w

namespace TauCeti.EquivariantModuleCat

variable {A : Type u} {Γ : Type w} [Ring A] [Monoid Γ] [MulSemiringAction Γ A]

/-! ### The additive structure -/

section Hom

variable {X Y : EquivariantModuleCat.{v} A Γ}

instance : Zero (X ⟶ Y) := ⟨homMk 0 fun g x ↦ by simp⟩

instance : Add (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom + g.hom) fun h x ↦ by simp⟩

instance : Neg (X ⟶ Y) := ⟨fun f ↦ homMk (-f.hom) fun h x ↦ by simp⟩

instance : Sub (X ⟶ Y) := ⟨fun f g ↦ homMk (f.hom - g.hom) fun h x ↦ by simp [smul_sub]⟩

instance : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun h x ↦ by
  simp [smul_comm h n]⟩

instance : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦ homMk (n • f.hom) fun h x ↦ by
  simp [smul_comm h n]⟩

@[simp]
theorem zero_hom : (0 : X ⟶ Y).hom = 0 := (rfl)

@[simp]
theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := (rfl)

@[simp]
theorem neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := (rfl)

@[simp]
theorem nsmul_hom (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

@[simp]
theorem zsmul_hom (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := (rfl)

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) zero_hom add_hom neg_hom sub_hom
    (fun f n ↦ nsmul_hom n f) (fun f n ↦ zsmul_hom n f)

end Hom

instance : Preadditive (EquivariantModuleCat.{v} A Γ) where
  add_comp _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp
  comp_add _ _ _ _ _ _ := hom_ext <| LinearMap.ext fun x ↦ by simp

instance : (forget.{v} A Γ).Additive where

instance : (toModuleSkewMonoidAlgebra.{v} A Γ).Additive where

/-- The category of equivariant modules is abelian. -/
instance : Abelian (EquivariantModuleCat.{v} A Γ) :=
  have : Limits.HasFiniteProducts (EquivariantModuleCat.{v} A Γ) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toModuleSkewMonoidAlgebra.{v} A Γ)⟩
  abelianOfEquivalence (toModuleSkewMonoidAlgebra.{v} A Γ)

/-! ### Injective and surjective maps -/

section Maps

variable {X Y : EquivariantModuleCat.{v} A Γ} (f : X ⟶ Y)

/-- A morphism of equivariant modules is a monomorphism exactly when it is injective. -/
theorem mono_iff_injective : Mono f ↔ Function.Injective f.hom :=
  ((toModuleSkewMonoidAlgebra A Γ).mono_map_iff_mono f).symm.trans
    (ModuleCat.mono_iff_injective _)

/-- A morphism of equivariant modules is an epimorphism exactly when it is surjective. -/
theorem epi_iff_surjective : Epi f ↔ Function.Surjective f.hom :=
  ((toModuleSkewMonoidAlgebra A Γ).epi_map_iff_epi f).symm.trans
    (ModuleCat.epi_iff_surjective _)

/-- A morphism of equivariant modules is an isomorphism exactly when it is bijective. -/
theorem isIso_iff_bijective : IsIso f ↔ Function.Bijective f.hom := by
  rw [isIso_iff_mono_and_epi, mono_iff_injective, epi_iff_surjective, Function.Bijective]

end Maps

/-! ### Simple objects -/

/-- An equivariant module is a simple object exactly when it is simple as a module over the skew
monoid algebra. -/
theorem simple_iff_isSimpleModule (X : EquivariantModuleCat.{v} A Γ) :
    Simple X ↔ IsSimpleModule (SkewMonoidAlgebra A Γ) X :=
  (simple_obj_iff (toModuleSkewMonoidAlgebra A Γ) X).symm.trans _root_.simple_iff_isSimpleModule

/-- An equivariant module is a simple object exactly when it is not zero and its only `Γ`-stable
submodules are `⊥` and `⊤`. -/
theorem simple_iff (X : EquivariantModuleCat.{v} A Γ) :
    Simple X ↔ Nontrivial X ∧
      ∀ N : Submodule A X, (∀ (g : Γ), ∀ x ∈ N, g • x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  rw [simple_iff_isSimpleModule]
  refine ⟨fun h ↦ ⟨IsSimpleModule.nontrivial (SkewMonoidAlgebra A Γ) X, fun N hN ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ { toIsSimpleOrder := { eq_bot_or_eq_top := fun N ↦ ?_ } }⟩
  · have h (g : Γ) (x : X) : SkewMonoidAlgebra.of A Γ g • x = g • x := by simp
    let N' := SkewMonoidAlgebra.submoduleOfSmulMem N fun g x hx ↦ (h g x).symm ▸ hN g x hx
    have hN' : N'.restrictScalars A = N := SetLike.coe_injective rfl
    rw [← hN']
    exact (eq_bot_or_eq_top N').imp (Submodule.restrictScalars_eq_bot_iff ..).2
      (Submodule.restrictScalars_eq_top_iff ..).2
  · refine (h (N.restrictScalars A) fun g x hx ↦ ?_).imp
      (Submodule.restrictScalars_eq_bot_iff ..).1 (Submodule.restrictScalars_eq_top_iff ..).1
    simpa using N.smul_mem (.single g 1) hx

/-- **Schur's lemma**: a nonzero equivariant map between simple equivariant modules is bijective. -/
theorem bijective_of_ne_zero {X Y : EquivariantModuleCat.{v} A Γ} [Simple X] [Simple Y] {f : X ⟶ Y}
    (hf : f ≠ 0) : Function.Bijective f.hom :=
  (isIso_iff_bijective f).1 (isIso_of_hom_simple hf)

end TauCeti.EquivariantModuleCat
