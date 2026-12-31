/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Finite submodules of projective modules

An element of a projective module is a finite combination of its coordinates in a free module of
which the projective module is a direct summand. On a finitely generated submodule, finitely many
coordinates suffice (`Module.Projective.exists_finset_sum_smul_eq`).

If every finitely generated left ideal of a ring is projective, every finite module
that embeds in a finite power of the ring is projective. The proof splits off the ideal
obtained by projection to one coordinate, and proceeds by induction on the number of coordinates.

## References

* H. Lombardi and C. Quitté, *Commutative algebra: constructive methods. Finite projective
  modules*, arXiv:1605.04832, Theorems XII-4.1 and XII-4.5.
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
        -- Kernel membership and the codomain restriction reduce to the splitting equation.
        change g (x - t (g x)) = 0
        rw [map_sub, ← LinearMap.comp_apply, ht, LinearMap.id_apply, sub_self])
    have hp (x : LinearMap.ker g) : p x = x := by
      apply Subtype.ext
      -- The subtype coercion of `p` is the difference of the identity and the split map.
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
      · -- `g` is the range restriction of the zeroth coordinate; coercing its kernel equation
        -- to `R` gives that this coordinate vanishes.
        have hx : f x 0 = 0 := congrArg Subtype.val x.property
        have hy : f y 0 = 0 := congrArg Subtype.val y.property
        exact hx.trans hy.symm
      · exact congrFun hxy j
    have : Module.Projective R (LinearMap.ker g) := ih k hk
    exact Module.Projective.of_split (p.prod g) ((LinearMap.ker g).subtype.coprod t) (by
      ext x
      -- Expanding the product/coproduct and the restricted projection gives this sum in `M`.
      change (x - t (g x)) + t (g x) = x
      exact sub_add_cancel x (t (g x)))

end TauCeti

/-- For a finitely generated submodule `N` of a projective module `P` there are finitely many
elements `p` of `P` and linear functionals `e p` on `P` such that `∑ p, e p x • p = x` for all `x`
in `N`. -/
theorem Module.Projective.exists_finset_sum_smul_eq {R P : Type*} [Semiring R] [AddCommMonoid P]
    [Module R P] [Module.Projective R P] {N : Submodule R P} (hN : N.FG) :
    ∃ (s : Finset P) (e : P → P →ₗ[R] R), ∀ x ∈ N, ∑ p ∈ s, e p x • p = x := by
  classical
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  obtain ⟨t, rfl⟩ := hN
  let s := t.biUnion fun x ↦ (σ x).support
  -- The coordinates of the elements of the span of `t` are supported in the finite set `s`.
  have hs : Submodule.span R (t : Set P) ≤ (Finsupp.supported R R (s : Set P)).comap σ :=
    Submodule.span_le.mpr fun x hx ↦ (Finsupp.mem_supported R _).mpr
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun x ↦ (σ x).support) hx))
  refine ⟨s, fun p ↦ FunLike.evalLinearMap R (P →₀ R) p ∘ₗ σ, fun x hx ↦ ?_⟩
  have h := DFunLike.congr_fun hσ x
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ ((Finsupp.mem_supported R _).mp (hs hx)) _ (by simp)] at h
  simpa using h
