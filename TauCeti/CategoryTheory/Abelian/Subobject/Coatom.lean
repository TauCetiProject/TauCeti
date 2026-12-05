/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Maximal subobjects in an abelian category

In an abelian category, the quotient of an object by a maximal subobject is simple: the cokernel
of a monomorphism `i : X ⟶ Y` whose subobject `Subobject.mk i` is a coatom of the subobject
lattice of `Y` is a simple object. This is how maximal subobjects produce simple quotients, for
instance when a projective cover of a finitely generated object is assembled from projective
covers of its simple quotients.

## Main results

* `TauCeti.simple_cokernel_of_isCoatom`: the cokernel of a maximal subobject is simple.

## Implementation notes

The proof uses the cosimple criterion `CategoryTheory.simple_of_cosimple`: a nonzero epimorphism
`f` out of `cokernel i` is a monomorphism, because the kernel of `cokernel.π i ≫ f` lies between
`Subobject.mk i` and `⊤` without being `⊤`, so it is `Subobject.mk i`, the kernel of
`cokernel.π i`.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C]

/-- **The quotient by a maximal subobject is simple.** If the subobject `Subobject.mk i` of a
monomorphism `i : X ⟶ Y` is a coatom of the subobject lattice of `Y`, then `cokernel i` is a simple
object. -/
theorem simple_cokernel_of_isCoatom {X Y : C} (i : X ⟶ Y) [Mono i]
    (h : IsCoatom (Subobject.mk i)) : Simple (cokernel i) := by
  refine simple_of_cosimple _ fun {Z} f _ ↦ ⟨fun _ hf ↦ ?_, fun hf ↦ ?_⟩
  · -- A zero isomorphism out of the cokernel makes `i` an epimorphism, so `mk i = ⊤`.
    subst hf
    have : Epi i := Abelian.epi_of_cokernel_π_eq_zero _
      ((IsZero.of_mono_eq_zero (0 : cokernel i ⟶ Z) rfl).eq_of_tgt _ _)
    have : IsIso i := isIso_of_mono_of_epi i
    exact h.1 (Subobject.mk_eq_top_of_isIso i)
  · -- The kernel of `cokernel.π i ≫ f` lies between `mk i` and `⊤`, and is proper.
    have hle : kernelSubobject (cokernel.π i) ≤ kernelSubobject (cokernel.π i ≫ f) :=
      kernelSubobject_comp_le _ _
    rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory] at hle
    have hne : kernelSubobject (cokernel.π i ≫ f) ≠ ⊤ := by
      rw [Ne, kernelSubobject_eq_top_iff]
      exact fun hq ↦ hf ((cancel_epi (cokernel.π i)).1 (by simpa using hq))
    have heq : kernelSubobject (cokernel.π i ≫ f) = kernelSubobject (cokernel.π i) := by
      rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory]
      exact (eq_of_le_of_not_lt hle fun hlt ↦ hne (h.2 _ hlt)).symm
    -- An element killed by `f` lifts to `Y` along the cokernel projection, where it is killed by
    -- `cokernel.π i ≫ f`, hence by `cokernel.π i`.
    have : Mono f := Preadditive.mono_of_cancel_zero _ fun {W} g hg ↦ by
      have hq : pullback.snd g (cokernel.π i) ≫ cokernel.π i ≫ f = 0 := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc, hg, comp_zero]
      have hπ : pullback.snd g (cokernel.π i) ≫ cokernel.π i = 0 := by
        rw [← kernelSubobject_factors_iff, ← heq, kernelSubobject_factors_iff]
        exact hq
      rw [← cancel_epi (pullback.fst g (cokernel.π i)), pullback.condition, hπ, comp_zero]
    exact isIso_of_mono_of_epi f

end TauCeti
