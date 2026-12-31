/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Maximal subobjects in an abelian category

In an abelian category, the quotient of an object by a maximal subobject is simple: the cokernel
of a monomorphism `i : X ⟶ Y` whose subobject `Subobject.mk i` is a coatom of the subobject
lattice of `Y` is a simple object. This is how maximal subobjects produce simple quotients,
for instance when a projective cover of a finitely generated object is assembled from projective
covers of its simple quotients. Conversely, the kernel of an epimorphism onto a simple object is a
maximal subobject, so an object with a simple quotient has a maximal subobject.

Relative to a subobject `B`, the same holds for a subobject `A ≤ B`: `A` is maximal below `B`,
that is `A ⋖ B`, exactly when the quotient `B / A` is simple. This identifies the composition
series of the subobject lattice, whose steps are coverings, with the chains of subobjects whose
successive quotients are simple.

## Main results

* `TauCeti.simple_cokernel_of_isCoatom`: the cokernel of a maximal subobject is simple.
* `TauCeti.isCoatom_kernelSubobject`: the kernel of an epimorphism onto a simple object is a
  maximal subobject.
* `CategoryTheory.Subobject.covBy_iff_simple_cokernel`: for subobjects `A ≤ B`, `A ⋖ B` holds
  exactly when the cokernel of the inclusion `A ⟶ B` is simple.

## Implementation notes

The proof uses the cosimple criterion `CategoryTheory.simple_of_cosimple`: a nonzero epimorphism
`f` out of `cokernel i` is a monomorphism, because the kernel of `cokernel.π i ≫ f` lies between
`Subobject.mk i` and `⊤` without being `⊤`, so it is `Subobject.mk i`, the kernel of
`cokernel.π i`. For the converse, a subobject `L` strictly above the kernel of an epimorphism
`p` onto a simple object has `L.arrow ≫ p ≠ 0`, so `L.arrow ≫ p` is epic, and then `L` together
with the kernel of `p` is everything
(`CategoryTheory.epi_comp_iff_kernelSubobject_sup_imageSubobject_eq_top`). The relative statement
reduces to these two inside `B`: Mathlib's `CategoryTheory.Subobject.subobjectOrderIso` identifies
the subobjects of `B` with the subobjects of `X` below `B`, and `A` with `mk (ofLE A B h)`.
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

/-- **The kernel of an epimorphism onto a simple object is a maximal subobject.** -/
theorem isCoatom_kernelSubobject {X Y : C} (p : X ⟶ Y) [Epi p] [Simple Y] :
    IsCoatom (kernelSubobject p) := by
  refine ⟨fun h ↦ Simple.not_isZero Y
    (IsZero.of_epi_eq_zero p ((kernelSubobject_eq_top_iff p).1 h)), fun L hL ↦ ?_⟩
  -- `L.arrow ≫ p` is nonzero, as `L` is not below the kernel, hence epic onto the simple `Y`.
  have hne : L.arrow ≫ p ≠ 0 := fun h ↦
    hL.not_ge (Subobject.le_of_factors (kernelSubobject_factors p L.arrow h))
  have := (epi_comp_iff_kernelSubobject_sup_imageSubobject_eq_top L.arrow p).1
    (epi_of_ne_zero_to_simple hne)
  rwa [imageSubobject_mono, Subobject.mk_arrow, sup_eq_right.2 hL.le] at this

end TauCeti

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- **A subobject is covered by another exactly when their quotient is simple.** For subobjects
`A ≤ B` of an object of an abelian category, `A ⋖ B` holds exactly when the cokernel of the
inclusion `A ⟶ B` is a simple object. -/
theorem covBy_iff_simple_cokernel {A B : Subobject X} (h : A ≤ B) :
    A ⋖ B ↔ Simple (cokernel (ofLE A B h)) := by
  -- Among the subobjects of `B`, the subobject `A` is `mk (ofLE A B h)`.
  have hA : subobjectOrderIso B (mk (ofLE A B h)) = ⟨A, h⟩ := Subtype.ext <|
    mk_eq_of_comm _ (underlyingIso _) (by
      rw [← underlyingIso_hom_comp_eq_mk, Category.assoc, ofLE_arrow])
  rw [covBy_iff_coatom_Iic h, ← hA, OrderIso.isCoatom_iff]
  refine ⟨TauCeti.simple_cokernel_of_isCoatom _, fun _ ↦ ?_⟩
  rw [← kernelSubobject_cokernel_π_of_isNormalMonoCategory]
  exact TauCeti.isCoatom_kernelSubobject _

end CategoryTheory.Subobject
