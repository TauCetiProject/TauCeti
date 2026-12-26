/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Monoidal
public import TauCeti.Algebra.Category.RelativeHopfModuleCat.Idempotents
public import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Finite projective relative Hopf modules

Let `A` be a comodule algebra over a bialgebra `H`. The relative Hopf modules over `A` whose
underlying `A`-module is finitely generated and projective form a full subcategory that is closed
under retracts, and hence idempotent complete. If `H` and `A` are commutative, this property is
monoidal, so the full subcategory is symmetric monoidal. These instances come from the full
subcategory of `TauCeti.RelativeHopfModuleCat.isFiniteProjective`.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, these are the `G`-equivariant
vector bundles on `X`.

## Main definitions

* `TauCeti.RelativeHopfModuleCat.isFiniteProjective`: the property that the underlying `A`-module is
  finitely generated and projective.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w u v t

namespace TauCeti.RelativeHopfModuleCat

section Retract

variable (R : Type u) (H : Type v) (A : Type t) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The property of a relative Hopf module that its underlying `A`-module is finitely generated and
projective. This is not projectivity as an object of the category of relative Hopf modules. -/
def isFiniteProjective : ObjectProperty (RelativeHopfModuleCat.{w} R H A) :=
  fun M ↦ Module.Finite A M ∧ Module.Projective A M

variable {R H A}

/-- A relative Hopf module has the property if and only if its underlying module has the two
properties. -/
@[simp]
theorem isFiniteProjective_iff (M : RelativeHopfModuleCat.{w} R H A) :
    isFiniteProjective R H A M ↔ Module.Finite A M ∧ Module.Projective A M :=
  Iff.rfl

/-- The underlying module of an object of the full subcategory is finitely generated. -/
instance finite_fullSubcategory_obj (M : (isFiniteProjective.{w} R H A).FullSubcategory) :
    Module.Finite A M.obj :=
  ((isFiniteProjective_iff _).mp M.property).1

/-- The underlying module of an object of the full subcategory is projective. -/
instance projective_fullSubcategory_obj (M : (isFiniteProjective.{w} R H A).FullSubcategory) :
    Module.Projective A M.obj :=
  ((isFiniteProjective_iff _).mp M.property).2

/-- A retract of a finite projective relative Hopf module is finite projective. -/
instance isStableUnderRetracts_isFiniteProjective :
    (isFiniteProjective.{w} R H A).IsStableUnderRetracts where
  of_retract {M N} r hN := by
    obtain ⟨_, _⟩ := (isFiniteProjective_iff N).mp hN
    let r' : Retract (ModuleCat.of A M) (ModuleCat.of A N) :=
      r.map (forget₂ (RelativeHopfModuleCat R H A) (ModuleCat A))
    exact (isFiniteProjective_iff M).mpr ⟨r'.moduleFinite, r'.moduleProjective⟩

end Retract

section Monoidal

variable (R : Type u) (H : Type v) (A : Type w) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The unit `A` is finite projective, and so is a tensor product over `A` of finite projective
relative Hopf modules. -/
instance isMonoidal_isFiniteProjective : (isFiniteProjective.{w} R H A).IsMonoidal where
  prop_unit := (isFiniteProjective_iff _).mpr
    ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  prop_tensor M N hM hN := by
    obtain ⟨_, _⟩ := (isFiniteProjective_iff M).mp hM
    obtain ⟨_, _⟩ := (isFiniteProjective_iff N).mp hN
    exact (isFiniteProjective_iff _).mpr ⟨inferInstanceAs (Module.Finite A (M ⊗[A] N)),
      inferInstanceAs (Module.Projective A (M ⊗[A] N))⟩

end Monoidal

end TauCeti.RelativeHopfModuleCat
