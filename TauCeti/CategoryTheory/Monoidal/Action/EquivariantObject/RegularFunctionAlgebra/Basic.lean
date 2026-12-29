/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Trivial
import Mathlib.RingTheory.Ideal.Basic

/-!
# The regular function object

The finite-dimensional function space on a finite group carries its left translation action.
The only ideals stable under that action are zero and the unit ideal.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.EquivariantObject

universe u v w

/-- The trivial group action on finite-dimensional modules, leaving the tensor self-action
available for internal modules. -/
@[instance_reducible, expose]
def regularGroupTrivialAction (L : Type v) [Monoid L] (K : Type u) [Field K] :
    MonoidalLeftAction (Discrete L) (FGModuleCat.{w} K) :=
  TrivialAction.monoidalLeftAction _ _

attribute [scoped instance] regularGroupTrivialAction
attribute [local instance] regularGroupTrivialAction

variable {k : Type u} {G : Type v} [Group G]

/-- Left translation on the function space is pullback along multiplication by the inverse. -/
@[expose]
def regularTranslate [Semiring k] (g : G) : (G → k) →ₗ[k] (G → k) :=
  LinearMap.funLeft k k (fun h ↦ g⁻¹ * h)

/-- The characteristic function of a single group element. -/
@[expose]
def regularDelta [Zero k] [One k] [DecidableEq G] (g : G) : G → k :=
  fun h ↦ if h = g then 1 else 0

/-- Left translation permutes the characteristic functions. -/
theorem regularTranslate_delta [Semiring k] [DecidableEq G] (g a : G) :
    regularTranslate (k := k) g (regularDelta a) = regularDelta (g * a) := by
  funext h
  change (if g⁻¹ * h = a then (1 : k) else 0) = if h = g * a then 1 else 0
  simp [inv_mul_eq_iff_eq_mul]

variable [Field k]

omit [Group G] in
private theorem delta_mem_of_apply_ne_zero [DecidableEq G] (I : Ideal (G → k))
    {f : G → k} (hf : f ∈ I) {a : G} (ha : f a ≠ 0) : regularDelta a ∈ I := by
  have hh := I.mul_mem_left (fun g ↦ if g = a then (f a)⁻¹ else 0) hf
  convert hh using 1
  ext g
  by_cases hg : g = a
  · subst g
    simp [regularDelta, ha]
  · simp [regularDelta, hg]

variable [Finite G]

/-- A translation-stable ideal of regular functions is zero or the unit ideal. -/
theorem regularTranslate_ideal_eq_bot_or_top (I : Ideal (G → k))
    (hI : ∀ g f, f ∈ I → regularTranslate g f ∈ I) : I = ⊥ ∨ I = ⊤ := by
  classical
  let := Fintype.ofFinite G
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hf, a, ha⟩ : ∃ f ∈ I, ∃ a : G, f a ≠ 0 := by
    by_contra! h
    exact hbot (le_antisymm (fun f hf ↦ by
      have hz : f = 0 := funext (h f hf)
      simp [hz]) bot_le)
  have haI := delta_mem_of_apply_ne_zero I hf ha
  have hbI (b : G) : regularDelta b ∈ I := by
    simpa only [regularTranslate_delta, mul_assoc, inv_mul_cancel, mul_one] using
      hI (b * a⁻¹) (regularDelta a) haI
  apply (Ideal.eq_top_iff_one I).mpr
  convert I.sum_mem (fun b (_ : b ∈ (Finset.univ : Finset G)) ↦ hbI b) using 1
  ext g
  simp [Finset.sum_apply, regularDelta]

/-- The regular action in the native category of finite-dimensional modules. -/
@[expose]
def regularFunctionAction : Action (FGModuleCat.{max u v} k) G := by
  letI := Fintype.ofFinite G
  exact
    { V := FGModuleCat.of k (G → k)
      ρ :=
        { toFun := fun g ↦ End.of (FGModuleCat.ofHom (regularTranslate g))
          map_one' := by
            apply End.ext
            ext f h
            simp [regularTranslate]
          map_mul' g g' := by
            apply End.ext
            ext f h
            simp [regularTranslate, mul_assoc] } }

/-- The regular function object for the trivial categorical action. -/
@[expose]
def regularFunctions : EquivariantObject G (FGModuleCat.{max u v} k) :=
  (equivAction (FGModuleCat.{max u v} k) G).inverse.obj (regularFunctionAction (k := k))

/-- The structure map of the regular function object is left translation. -/
theorem regularFunctions_iso_hom_apply (g h : G) (f : G → k) :
    ((regularFunctions (k := k) (G := G)).iso ⟨g⟩).hom.hom.hom f h = f (g⁻¹ * h) := by
  let V := regularFunctionAction (k := k) (G := G)
  exact congrArg (fun a ↦ a.hom.hom f h) (Action.ofAction_obj_iso_hom V g)


end TauCeti.EquivariantObject
