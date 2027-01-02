/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Joint faithfulness of extension of scalars

Let `fᵢ : R →+* Sᵢ` be a finite family of ring maps with `R → ∏ Sᵢ` faithfully flat, the algebraic
form of an fpqc covering. Two morphisms of `R`-modules are equal if their extensions of scalars to
all the `Sᵢ` are (`RingHom.FaithfullyFlat.jointlyFaithful_extendScalars`). The rings `Sᵢ` and the
modules may lie in any universes.
-/

public section

universe u v w

open CategoryTheory ModuleCat

/-- Extension of scalars along a finite family of ring maps `fᵢ : R →+* Sᵢ` with `R → ∏ Sᵢ`
faithfully flat is jointly faithful: morphisms of `R`-modules can be compared over the `Sᵢ`. -/
theorem RingHom.FaithfullyFlat.jointlyFaithful_extendScalars {ι : Type*} [_root_.Finite ι]
    {R : Type u} [CommRing R] {S : ι → Type v} [∀ i, CommRing (S i)] {f : ∀ i, R →+* S i}
    (hf : (RingHom.pi f).FaithfullyFlat) :
    JointlyFaithful fun i ↦ extendScalars.{u, v, w} (f i) := by
  have (i : ι) : (extendScalars.{u, v, w} (f i)).PreservesHomology :=
    (((TauCeti.faithfullyFlat_pi_iff f).1 hf).1 i).preservesHomology_extendScalars
  have (i : ι) : Limits.PreservesFiniteLimits (extendScalars.{u, v, w} (f i)) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  refine JointlyReflectIsomorphisms.jointlyFaithful ⟨fun {M N} g hg ↦ ?_⟩
  let (i : ι) : Algebra R (S i) := (f i).toAlgebra
  have := (TauCeti.faithfullyFlat_pi_iff_module f).1 hf
  rw [ConcreteCategory.isIso_iff_bijective]
  -- By definition of `ModuleCat.extendScalars`, the underlying map of `(extendScalars (f i)).map g`
  -- is `g.hom.lTensor (S i)`.
  exact LinearMap.bijective_of_lTensor_of_faithfullyFlat_pi (P := S) g.hom fun i ↦
    (ConcreteCategory.isIso_iff_bijective ((extendScalars.{u, v, w} (f i)).map g)).1 (hg i)
