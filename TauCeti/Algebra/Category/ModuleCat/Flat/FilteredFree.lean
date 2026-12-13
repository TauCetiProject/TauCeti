/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Finite free modules over a module

For an `R`-module `M`, `FiniteFreeOver R M` is the small category of linear maps
`Rⁿ → M`, with commuting triangles as morphisms; transition maps need not be injective.
Its tautological diagram consists of finite free modules and has a cocone with vertex `M` and
the given maps as legs.

This is the indexing category of Lazard's theorem: `M` is flat exactly when
`FiniteFreeOver R M` is filtered, and then the tautological cocone is a colimit, so constructions
on finite free modules extend to flat modules by filtered colimits
(`TauCeti.Module.balancedFlat_lazard_tfae` and `TauCeti.Module.BalancedFlat.isDenseAt`, for
modules over a ring that need not be commutative).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti

section Ring

variable (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The category of standard finite free modules, with objects the natural-number ranks
and morphisms all linear maps between the corresponding free modules. -/
abbrev FiniteFreeModuleCat :=
  InducedCategory (ModuleCat.{u} R) (fun n : ℕ ↦ ModuleCat.of R (Fin n →₀ R))

/-- The functor sending a rank to its standard finite free module. -/
abbrev finiteFreeModuleInclusion : FiniteFreeModuleCat R ⥤ ModuleCat.{u} R :=
  inducedFunctor _

instance (n : FiniteFreeModuleCat R) : Module.Free R ((finiteFreeModuleInclusion R).obj n) := by
  dsimp [finiteFreeModuleInclusion, inducedFunctor]
  infer_instance

instance (n : FiniteFreeModuleCat R) : Module.Finite R ((finiteFreeModuleInclusion R).obj n) := by
  dsimp [finiteFreeModuleInclusion, inducedFunctor]
  infer_instance

instance (n : FiniteFreeModuleCat R) :
    Module.FinitePresentation R ((finiteFreeModuleInclusion R).obj n) := by
  dsimp [finiteFreeModuleInclusion, inducedFunctor]
  infer_instance

/-- The small category of finite free modules mapping to `M`, retaining all linear
maps that commute with the structure maps to `M`. -/
abbrev FiniteFreeOver :=
  CostructuredArrow (finiteFreeModuleInclusion R) (ModuleCat.of R M)

namespace FiniteFreeOver

/-- The object given by a linear map from the standard free module of rank `n`. -/
abbrev mk (n : ℕ) (f : (Fin n →₀ R) →ₗ[R] M) : FiniteFreeOver R M :=
  CostructuredArrow.mk (C := FiniteFreeModuleCat R) (S := finiteFreeModuleInclusion R)
    (Y := (n : FiniteFreeModuleCat R)) (ModuleCat.ofHom f)

@[simp]
theorem mk_left (n : ℕ) (f : (Fin n →₀ R) →ₗ[R] M) : (mk R M n f).left = n := rfl

@[simp]
theorem mk_hom (n : ℕ) (f : (Fin n →₀ R) →ₗ[R] M) :
    (mk R M n f).hom = ModuleCat.ofHom f := rfl

variable {R M}

/-- A linear map commuting with the structure maps defines a morphism over `M`. -/
def homMk {i j : FiniteFreeOver R M}
    (a : (Fin i.left →₀ R) →ₗ[R] (Fin j.left →₀ R))
    (h : j.hom.hom ∘ₗ a = i.hom.hom) : i ⟶ j :=
  CostructuredArrow.homMk (InducedCategory.homMk (ModuleCat.ofHom a))
    (ModuleCat.hom_ext h)

@[simp]
theorem homMk_left_hom_hom {i j : FiniteFreeOver R M}
    (a : (Fin i.left →₀ R) →ₗ[R] (Fin j.left →₀ R))
    (h : j.hom.hom ∘ₗ a = i.hom.hom) : (homMk a h).left.hom.hom = a := (rfl)

end FiniteFreeOver

instance : Nonempty (FiniteFreeOver R M) := ⟨FiniteFreeOver.mk R M 0 0⟩

end Ring

end TauCeti
