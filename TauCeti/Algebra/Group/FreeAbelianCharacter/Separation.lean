/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.Exponent
public import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separation of free abelian groups by characters

Let `σ : U →* V` have image of unbounded exponent. For a projective lattice, homomorphisms
to `U` separate points even after applying `σ`. The identity case recovers the usual result.
For a free abelian group `X` of arbitrary rank and a group `G` of exponent zero,
`TauCeti.eval_injective_of_exponent_eq_zero` states that evaluation on all homomorphisms
from `Multiplicative X` to `G` distinguishes the elements of `X`.

The converse holds for every nontrivial projective lattice. In coordinates, the trivial
case is precisely the empty set of generators.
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

/-- Characters valued in `U` still separate points after applying `σ` exactly when the
source is trivial or no positive power kills the image of `σ`. -/
theorem eq_one_of_forall_monoidHom_apply_map_eq_one_iff (M : Type*) {U V : Type*}
    [CommGroup M] [Module.Projective ℤ (Additive M)] [Group U] [Group V]
    (σ : U →* V) :
    (∀ α : M, (∀ χ : M →* U, σ (χ α) = 1) → α = 1) ↔
      Subsingleton M ∨ Monoid.exponent σ.range = 0 := by
  constructor
  · intro h
    refine or_iff_not_imp_right.mpr fun he ↦ ?_
    have hall (x : M) : x = 1 := by
      have hx := h (x ^ Monoid.exponent σ.range) fun χ ↦ by
        rw [map_pow, map_pow]
        exact congrArg Subtype.val
          (Monoid.pow_exponent_eq_one (⟨_, χ x, rfl⟩ : σ.range))
      apply Additive.ofMul.injective
      apply Module.eval_apply_injective ℤ
      refine LinearMap.ext fun f ↦ ?_
      simpa [nsmul_eq_mul, he] using
        congrArg (fun y ↦ f (Additive.ofMul y)) hx
    exact ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
  · rintro (hM | hσ) α h
    · exact Subsingleton.elim _ _
    exact eq_one_of_forall_monoidHom_apply_map_eq_one σ hσ h

/-- Homomorphisms to a group `G` detect the trivial element of the free abelian group
`Multiplicative (σ →₀ ℤ)` exactly when `σ` is empty or no positive power kills all of `G`. -/
theorem eq_one_of_forall_monoidHom_finsupp_eq_one_iff {σ G : Type*} [Group G] :
    (∀ x : Multiplicative (σ →₀ ℤ), (∀ χ : Multiplicative (σ →₀ ℤ) →* G, χ x = 1) → x = 1) ↔
      IsEmpty σ ∨ Monoid.exponent G = 0 := by
  have : Module.Projective ℤ (Additive (Multiplicative (σ →₀ ℤ))) :=
    .of_equiv' (AddEquiv.additiveMultiplicative (σ →₀ ℤ)).symm.toIntLinearEquiv
  have h : Subsingleton (Multiplicative (σ →₀ ℤ)) ↔ IsEmpty σ := by
    refine ⟨fun _ ↦ ⟨fun i ↦ ?_⟩, fun _ ↦ inferInstance⟩
    simpa using Subsingleton.elim (ofAdd (Finsupp.single i (1 : ℤ))) 1
  have hG := eq_one_of_forall_monoidHom_apply_map_eq_one_iff (Multiplicative (σ →₀ ℤ))
    (MonoidHom.id G)
  rw [h, MonoidHom.range_eq_top_of_surjective _ Function.surjective_id, Subgroup.exponent_top] at hG
  simpa only [MonoidHom.id_apply] using hG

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
