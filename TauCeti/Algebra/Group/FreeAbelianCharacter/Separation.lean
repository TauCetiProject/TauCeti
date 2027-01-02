/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separation of free abelian groups by characters

Let `σ : U →* V` have image of unbounded exponent. For a projective lattice, homomorphisms
to `U` separate points even after applying `σ`. The identity case recovers the usual result.
For a free abelian group `X` of arbitrary rank and a group `G` of exponent zero,
`TauCeti.eval_injective_of_exponent_eq_zero` states that evaluation on all homomorphisms
from `Multiplicative X` to `G` distinguishes the elements of `X`.

## References

* `TauCeti.eq_one_of_forall_monoidHom_finsupp_eq_one_iff` in
  `TauCeti.Algebra.Group.FreeAbelianCharacter.Basic` gives the criterion in coordinates.
-/

public section

open Multiplicative

namespace TauCeti

/-- Characters of an abelian group projective over the integers separate points
even after postcomposition by a homomorphism with image of exponent zero. -/
theorem eq_one_of_forall_monoidHom_apply_map_eq_one {M U V : Type*}
    [CommGroup M] [Module.Projective ℤ (Additive M)] [Group U] [Group V]
    (σ : U →* V) (hσ : Monoid.exponent σ.range = 0) {α : M}
    (h : ∀ χ : M →* U, σ (χ α) = 1) : α = 1 := by
  apply Additive.ofMul.injective
  apply Module.eval_apply_injective ℤ
  refine LinearMap.ext fun f ↦ ?_
  have hd : (Monoid.exponent σ.range : ℤ) ∣ f (Additive.ofMul α) := by
    apply Group.exponent_dvd_iff_forall_zpow_eq_one.mpr
    rintro ⟨_, u, rfl⟩
    apply Subtype.ext
    have hu := h ((zpowersHom U u).comp f.toAddMonoidHom.toMultiplicativeRight)
    simpa using hu
  simpa [hσ] using hd

/-- If `G` has exponent zero, homomorphisms `Multiplicative X →* G` separate the
points of an abelian group `X` projective over the integers, without a finiteness assumption. -/
theorem eval_injective_of_exponent_eq_zero {X G : Type*} [AddCommGroup X]
    [Module.Projective ℤ X] [Group G] (hG : Monoid.exponent G = 0) :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* G ↦ d (ofAdd x)) := by
  intro x y h
  have : Module.Projective ℤ (Additive (Multiplicative X)) :=
    .of_equiv' (AddEquiv.additiveMultiplicative X).symm.toIntLinearEquiv
  have he : Monoid.exponent (MonoidHom.id G).range = 0 := by
    rw [MonoidHom.range_eq_top_of_surjective _ Function.surjective_id, Subgroup.exponent_top, hG]
  apply ofAdd.injective
  refine div_eq_one.mp
    (eq_one_of_forall_monoidHom_apply_map_eq_one (MonoidHom.id G) he fun χ ↦ ?_)
  rw [MonoidHom.id_apply, map_div, div_eq_one]
  exact congrFun h χ

end TauCeti
