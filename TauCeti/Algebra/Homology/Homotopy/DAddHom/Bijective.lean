/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.Homotopy.DAddHom.Basic
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.LinearAlgebra.Pi.Idempotent
import TauCeti.RingTheory.Idempotents.Triangular

/-!
# Bijectivity of the differential plus a contraction

For an integer-indexed chain complex of modules over a ring, take a contraction `h` and
finite sets of degrees `s` and `t`. If `t` contains every nonzero neighbor of a degree
in `s`, the composite of `d + h` from `s` to `t` and back is bijective. If the reverse
coverage also holds, `d + h` itself is bijective.

The degree argument follows The Tau Ceti contributors and Richard Eager,
*Resultants and determinantal complexes* (unpublished), “The theorem targets”, Part D.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace Homotopy

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
  (h : Homotopy (𝟙 C) 0) (s t : Finset ℤ)

/-- For a contracted integer-indexed chain complex of modules over a ring, if `t` contains
every nonzero neighbor of a degree in `s`, then applying `d + h` from `s` to `t` and back
is bijective on the product over `s`. -/
theorem dAddHom_comp_dAddHom_bijective
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    Function.Bijective (h.dAddHom t s ∘ₗ h.dAddHom s t) := by
  have ht : TauCeti.IsStrictlyTriangular
      (fun i : s => LinearMap.single R (fun j : s => C.X j) i ∘ₗ LinearMap.proj i)
      (h.dAddHom t s ∘ₗ h.dAddHom s t - 1) := by
    rw [TauCeti.isStrictlyTriangular_iff]
    intro i k hik
    rw [LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, LinearMap.zero_apply, sub_eq_zero]
    rcases (le_of_not_gt hik).eq_or_lt with heq | hlt
    · subst k
      rw [dAddHom_comp_dAddHom_single_same h h s t s i i.property x (hst _ i.property),
        Pi.single_eq_same]
      rw [h.hom_comp_d (i' := i - 1) (by simp) (by simp), id_f, zero_f, sub_zero,
        add_comm, sub_add_cancel, ModuleCat.id_apply]
    · rw [dAddHom_comp_dAddHom_single_eq_zero_of_lt h h s t s i k x hlt, Pi.single_eq_of_ne hlt.ne]
  have hu := ht.isUnit_one_add
    (LinearMap.completeOrthogonalIdempotents_single_comp_proj R (fun i : s => C.X i))
  rw [add_sub_cancel, Module.End.isUnit_iff] at hu
  exact hu

/-- For a contracted integer-indexed chain complex of modules over a ring, if `t` contains
every nonzero neighbor of a degree in `s` and conversely, then `d + h` from `s` to `t` is
bijective. -/
theorem dAddHom_bijective
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j))
    (hts : ∀ i ∈ t, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ s ∨ IsZero (C.X j)) :
    Function.Bijective (h.dAddHom s t) := by
  have hs := h.dAddHom_comp_dAddHom_bijective s t hst
  have ht := h.dAddHom_comp_dAddHom_bijective t s hts
  rw [LinearMap.coe_comp] at hs ht
  exact ⟨hs.1.of_comp, ht.2.of_comp⟩

end Homotopy
