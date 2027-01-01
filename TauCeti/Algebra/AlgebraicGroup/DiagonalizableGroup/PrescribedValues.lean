/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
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

Without divisibility, the points still separate the characters of a split torus if the unit group has
exponent zero, for example over a domain with infinitely many units
(`TauCeti.DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one`).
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

/-- **The points of a split torus separate characters.** Let `K` be a commutative ring, or only a
commutative monoid, whose unit group has exponent zero, for instance a domain with infinitely many
units (`Units.exponent_eq_zero_iff_infinite`), and let `M` be a free abelian group. A character `α`
in `M` which is trivial on all homomorphisms `M → Kˣ`, the `K`-points of `D(M)`, is trivial. -/
theorem eq_one_of_forall_monoidHom_units_apply_eq_one {K M : Type*} [CommMonoid K]
    (hK : Monoid.exponent Kˣ = 0) [CommGroup M] [Module.Free ℤ (Additive M)] {α : M}
    (h : ∀ χ : M →* Kˣ, χ α = 1) : α = 1 := by
  let b := Module.Free.chooseBasis ℤ (Additive M)
  refine Additive.ofMul.injective (b.ext_elem fun i ↦ ?_)
  rw [ofMul_one, map_zero, _root_.zero_apply, ← Int.natAbs_eq_zero, ← Nat.zero_dvd, ← hK]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ pow_natAbs_eq_one.mpr ?_
  simpa using h ((zpowersHom Kˣ u).comp (b.coord i).toAddMonoidHom.toMultiplicativeRight)

end TauCeti.DiagonalizableGroup
