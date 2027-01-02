/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Basic
public import TauCeti.Algebra.Module.JointWeightSpace
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Category.ModuleCat.Colimits

/-!
# The category of locally nilpotent weight modules

Let `A` be a ring that is an algebra over a commutative semiring `R`, with a family `t : τ → A` of
elements, a family `χ : X → τ → R` of weights, and sequences `e j : ℕ → A`. This file considers the
class of `A`-modules that are locally nilpotent weight modules
(`TauCeti.IsLocallyNilpotentWeightModule`): they are the sum of their weight spaces, and every
vector is killed by `e j n` for all large `n`, for each `j`.

This class is closed under quotients and all colimits. If `R` is a ring and any two different
weights are separated by a unit, it is also closed under submodules, so it is a hereditary
pretorsion class (`CategoryTheory.ObjectProperty.IsHereditaryPretorsionClass`). Then it is an
abelian category with enough injectives, and every `A`-module has a largest submodule in the class.

## Main definitions

* `TauCeti.locallyNilpotentWeightModules t χ e`: the class of locally nilpotent weight modules.

## Main results

* `TauCeti.isHereditaryPretorsionClass_locallyNilpotentWeightModules`: it is a hereditary
  pretorsion class if any two different weights are separated by a unit.
-/

public section

open CategoryTheory

namespace TauCeti

universe v

/-- An `A`-module is an `R`-module by restriction of scalars. For a commutative ring `R` this is
`ModuleCat.moduleOfAlgebra`. -/
private local instance {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (M : ModuleCat.{v} A) :
    Module R M :=
  Module.restrictScalars R A M

private local instance {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (M : ModuleCat.{v} A) :
    IsScalarTower R A M :=
  IsScalarTower.restrictScalars R A M

section Semiring

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {τ X σ : Type*}

/-- The class of `A`-modules that are locally nilpotent weight modules for the elements `t a`, the
weights `χ μ` and the sequences `e j`. -/
def locallyNilpotentWeightModules (t : τ → A) (χ : X → τ → R) (e : σ → ℕ → A) :
    ObjectProperty (ModuleCat.{v} A) :=
  fun M => IsLocallyNilpotentWeightModule t χ e M

variable {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}

/-- The class can be tested with any action of `R` on `M` that is compatible with the action of
`A`. -/
theorem locallyNilpotentWeightModules_iff {M : ModuleCat.{v} A} [i : Module R M]
    [h : IsScalarTower R A M] :
    locallyNilpotentWeightModules t χ e M ↔ IsLocallyNilpotentWeightModule t χ e M := by
  obtain rfl : Module.restrictScalars R A M = i :=
    Module.ext_of_isScalarTower (S := A) _ _ (IsScalarTower.restrictScalars R A M) h
  exact Iff.rfl

/-- Locally nilpotent weight modules are closed under quotients. -/
instance : (locallyNilpotentWeightModules.{v} t χ e).IsClosedUnderQuotients where
  prop_of_epi f _ hM := locallyNilpotentWeightModules_iff.2
    ((locallyNilpotentWeightModules_iff.1 hM).of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).1 ‹_›))

/-- Locally nilpotent weight modules are closed under colimits of any shape. -/
instance (J : Type*) [Category* J] :
    (locallyNilpotentWeightModules.{v} t χ e).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro _ ⟨p⟩
    exact locallyNilpotentWeightModules_iff.2 (.of_iSup_range_eq_top
      (fun j => locallyNilpotentWeightModules_iff.1 (p.prop_diag_obj j)) (fun j => (p.ι.app j).hom)
      (ModuleCat.iSup_range_eq_top_of_isColimit p.isColimit))

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {τ X σ : Type*}
  {t : τ → A} {χ : X → τ → R} {e : σ → ℕ → A}

/-- **The locally nilpotent weight modules form a hereditary pretorsion class**, if any two
different weights are separated by a unit. The weights `χ μ` may repeat. -/
theorem isHereditaryPretorsionClass_locallyNilpotentWeightModules
    (hχ : ∀ μ ν, χ μ ≠ χ ν → ∃ a, IsUnit (χ μ a - χ ν a)) :
    (locallyNilpotentWeightModules.{v} t χ e).IsHereditaryPretorsionClass where
  prop_of_mono f _ hM := locallyNilpotentWeightModules_iff.2
    ((locallyNilpotentWeightModules_iff.1 hM).of_injective hχ f.hom
      ((ModuleCat.mono_iff_injective f).1 ‹_›))
  isClosedUnderCoproducts _ := inferInstance

end Ring

end TauCeti
