/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Dimension.Localization
public import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv

/-!
# Finite submodules of finite free modules

If every finitely generated left ideal of a ring is projective, every finite module
that embeds in a finite power of the ring is projective. The proof splits off the ideal
obtained by projection to one coordinate, and proceeds by induction on the number of coordinates.

If every nonzero finitely generated ideal of a commutative ring is invertible in its total
fraction ring, every finite torsion-free module is projective. The ideal condition forces
a nontrivial ring to be a domain; the subsingleton ring is handled separately.
-/

public section

namespace TauCeti

universe u v

/-- A finite module embedded in a finite power of a ring is projective whenever all finitely
generated left ideals of the ring are projective. -/
theorem projective_of_injective_pi_of_projective_fg_ideals
    {R : Type u} [Ring R]
    (hR : ∀ I : Ideal R, I.FG → Module.Projective R I) (n : ℕ)
    {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]
    (f : M →ₗ[R] (Fin n → R)) (hf : Function.Injective f) : Module.Projective R M := by
  classical
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  induction n generalizing M with
  | zero =>
    have : Subsingleton M := Function.Injective.subsingleton hf
    infer_instance
  | succ n ih =>
    let q : M →ₗ[R] R := (LinearMap.proj 0).comp f
    let I : Ideal R := LinearMap.range q
    have : Module.Finite R I := Module.Finite.of_surjective q.rangeRestrict
      q.surjective_rangeRestrict
    have : Module.Projective R I := hR I (Module.Finite.iff_fg.mp inferInstance)
    let g : M →ₗ[R] I := q.rangeRestrict
    obtain ⟨t, ht⟩ := Module.projective_lifting_property g (LinearMap.id : I →ₗ[R] I)
      q.surjective_rangeRestrict
    let p : M →ₗ[R] LinearMap.ker g := (LinearMap.id - t.comp g).codRestrict
      (LinearMap.ker g) (fun x => by
        change g (x - t (g x)) = 0
        rw [map_sub, ← LinearMap.comp_apply, ht, LinearMap.id_apply, sub_self])
    have hp (x : LinearMap.ker g) : p x = x := by
      apply Subtype.ext
      change (x : M) - t (g x) = x
      rw [x.property, map_zero, sub_zero]
    have : Module.Finite R (LinearMap.ker g) := Module.Finite.of_surjective p
      (fun x => ⟨x, hp x⟩)
    let k : LinearMap.ker g →ₗ[R] (Fin n → R) :=
      LinearMap.pi fun i => (LinearMap.proj i.succ).comp (f.comp (LinearMap.ker g).subtype)
    have hk : Function.Injective k := by
      intro x y hxy
      apply Subtype.ext
      apply hf
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hx : f x 0 = 0 := congrArg Subtype.val x.property
        have hy : f y 0 = 0 := congrArg Subtype.val y.property
        exact hx.trans hy.symm
      · exact congrFun hxy j
    have : Module.Projective R (LinearMap.ker g) := ih k hk
    exact Module.Projective.of_split (p.prod g) ((LinearMap.ker g).subtype.coprod t) (by
      ext x
      change (x - t (g x)) + t (g x) = x
      exact sub_add_cancel x (t (g x)))

variable {R : Type u} [CommRing R]

open scoped nonZeroDivisors in
/-- Every finite torsion-free module is projective if each nonzero finitely generated ideal
is invertible in the total fraction ring. No domain or Noetherian hypothesis is required. -/
theorem projective_of_finite_isTorsionFree_of_isUnit_fg_ideals
    (hR : ∀ I : Ideal R, I.FG → I ≠ ⊥ →
      IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (M : Type v) [AddCommMonoid M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : Module.Projective R M := by
  classical
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  rcases subsingleton_or_nontrivial R with h | h
  · have : Subsingleton M := Module.subsingleton R M
    infer_instance
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hunit := hR (Ideal.span {a}) (Submodule.fg_span_singleton a)
      (fun hz => ha (Ideal.span_singleton_eq_bot.mp hz))
    have hprod : (Ideal.span {a} : Ideal R) * Ideal.span {b} = ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton, hab, Ideal.span_singleton_eq_bot.mpr rfl]
    have hzero : (Ideal.span {b} : FractionalIdeal R⁰ (FractionRing R)) = 0 := by
      apply hunit.mul_left_cancel
      rw [← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_bot, mul_zero]
    exact Ideal.span_singleton_eq_bot.mp
      ((FractionalIdeal.coeIdeal_eq_zero' le_rfl).mp hzero)⟩
  have : IsDomain R := { }
  have hI : ∀ I : Ideal R, I.FG → Module.Projective R I := by
    intro I hfg
    by_cases hzero : I = ⊥
    · subst I
      infer_instance
    · have : Module.Projective R (I : FractionalIdeal R⁰ (FractionRing R)) :=
        FractionalIdeal.projective_units (hR I hfg hzero).unit
      exact Module.Projective.of_equiv
        (FractionalIdeal.coeIdealEquiv (S := R⁰) (P := FractionRing R) I)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_injective_linearMap_pi_of_isTorsionFree R M
  exact projective_of_injective_pi_of_projective_fg_ideals hI n f hf

end TauCeti
