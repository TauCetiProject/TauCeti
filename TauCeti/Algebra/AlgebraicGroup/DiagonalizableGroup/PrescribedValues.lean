/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Points of a diagonalizable group with prescribed values of characters

Let `M` be an abelian group, written additively, and let `D(M)` be the diagonalizable group with
character group `M`. If the unit group of an `R`-algebra `A` is divisible, then a family of
characters which is linearly independent over `ℤ` takes every family of units of `A` as values at
some `A`-point of `D(M)`: an `A`-point is a homomorphism from `M` to `Aˣ`, and a homomorphism into a
divisible group can be prescribed on linearly independent elements
(`LinearIndependent.exists_monoidHom_apply_eq`).

For a split torus the characters are the elements of the lattice `M = ℤʳ`. Divisibility cannot be
omitted: the character `2` of `𝔾ₘ` takes only squares as values.

Without divisibility, the points still separate the characters of a split torus over a domain with
infinitely many units (`TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one`).
-/

public section

open WithConv

namespace TauCeti.DiagonalizableGroup

/-- **A point of a diagonalizable group with prescribed values of characters.** Let the unit group
of `A` be divisible and let `v` be a family of characters which is linearly independent over `ℤ`.
For every family `c` of units of `A` there is an `A`-point at which each character `v i` has the
value `c i`. -/
theorem exists_charOfPoint_eq_of_linearIndependent {R A M ι : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [AddCommGroup M] [IsRootableBy Aˣ ℕ] {v : ι → M}
    (hv : LinearIndependent ℤ v) (c : ι → Aˣ) :
    ∃ t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] A),
      ∀ i, charOfPoint t.ofConv (Multiplicative.ofAdd (v i)) = c i := by
  obtain ⟨ψ, hψ⟩ := hv.exists_monoidHom_apply_eq c
  exact ⟨toConv (point ψ), fun i ↦ by rw [ofConv_toConv, charOfPoint_point, hψ]⟩

/-- If a family of units in a domain is the image of a group homomorphism with
infinite range, then points with values in this family separate torus characters. -/
theorem eq_one_of_forall_monoidHom_apply_map_eq_one {K M U : Type*}
    [CommRing K] [NoZeroDivisors K] [CommGroup M] [Module.Projective ℤ (Additive M)]
    [Group U] (σ : U →* Kˣ) (hσ : Set.Infinite (Set.range σ)) {α : M}
    (h : ∀ χ : M →* U, σ (χ α) = 1) : α = 1 := by
  have : Nontrivial K := by
    obtain ⟨a, _, b, _, hab⟩ := hσ.nontrivial
    exact ⟨a, b, Units.val_injective.ne hab⟩
  apply Additive.ofMul.injective
  apply Module.eval_apply_injective ℤ
  refine LinearMap.ext fun f ↦ ?_
  suffices (LaurentPolynomial.T (f (.ofMul α)) : LaurentPolynomial K) =
      LaurentPolynomial.T (f (.ofMul (1 : M))) from
    AddMonoidAlgebra.single_left_injective one_ne_zero this
  apply RingHom.laurent_eval₂_family_injective (RingHom.id K) Function.injective_id σ hσ
  refine funext fun u ↦ ?_
  have hu := h ((zpowersHom U u).comp f.toAddMonoidHom.toMultiplicativeRight)
  simpa [LaurentPolynomial.eval₂_T] using congrArg Units.val hu

/-- **The points of a split torus separate characters.** Let `K` be a domain with infinitely many
units, for instance an infinite field, and let `M` be projective over `ℤ`. A character `α` in `M`
which is trivial on all homomorphisms `M → Kˣ`, the `K`-points of `D(M)`, is trivial. -/
theorem eq_one_of_forall_monoidHom_units_apply_eq_one {K M : Type*} [CommRing K]
    [NoZeroDivisors K] [Infinite Kˣ] [CommGroup M] [Module.Projective ℤ (Additive M)]
    {α : M}
    (h : ∀ χ : M →* Kˣ, χ α = 1) : α = 1 :=
  eq_one_of_forall_monoidHom_apply_map_eq_one (MonoidHom.id Kˣ)
    (Set.infinite_range_of_injective Function.injective_id) h

end TauCeti.DiagonalizableGroup
