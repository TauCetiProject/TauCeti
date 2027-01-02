/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# The automorphism group of a representation

Let `ρ` be a representation of a monoid on a module `V`. The linear automorphisms of `V` that
commute with every `ρ g` form a subgroup of `V ≃ₗ[A] V`, the automorphism group of `ρ`. An
equivalence of representations identifies the automorphism groups by conjugation.

The automorphisms that also preserve a bilinear form are treated in
`TauCeti.RepresentationTheory.FormAut`.

## Main definitions

* `Representation.commutingAut ρ`: the group of automorphisms of `ρ`.

## Main results

* `Representation.Equiv.map_commutingAut_autCongr`: conjugation by an equivalence from `ρ` to `σ`
  carries the automorphism group of `ρ` onto that of `σ`.
-/

public section

namespace Representation

variable {A G V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}

/-- The automorphism group of a representation: the linear automorphisms that commute with it, as a
subgroup of all linear automorphisms. -/
def commutingAut (ρ : Representation A G V) : Subgroup (V ≃ₗ[A] V) where
  carrier := {e | ∀ g v, e (ρ g v) = ρ g (e v)}
  one_mem' _ _ := rfl
  mul_mem' h h' g v := by simp [h _ _, h' _ _]
  inv_mem' {e} h g v := e.injective (by simp [h _ _])

@[simp]
theorem mem_commutingAut_iff {e : V ≃ₗ[A] V} :
    e ∈ commutingAut ρ ↔ ∀ g v, e (ρ g v) = ρ g (e v) :=
  Iff.rfl

/-- Conjugation by an equivalence of representations carries the one automorphism group onto the
other. -/
theorem Equiv.map_commutingAut_autCongr (e : ρ.Equiv σ) :
    (commutingAut ρ).map (LinearEquiv.autCongr e.toLinearEquiv : _ →* _) = commutingAut σ := by
  have he (g : G) (v : V) : e.toLinearEquiv (ρ g v) = σ g (e.toLinearEquiv v) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  refine Subgroup.map_equiv_eq_of_forall_mem_iff _ fun a ↦ ?_
  simp only [mem_commutingAut_iff, e.toLinearEquiv.surjective.forall,
    LinearEquiv.autCongr_apply_apply, LinearEquiv.symm_apply_apply, ← he,
    e.toLinearEquiv.injective.eq_iff]

end Representation
