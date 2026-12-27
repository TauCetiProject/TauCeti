/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.GaloisOrbit
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Examples for the decomposition of a group algebra over Galois orbits of characters

Let `H` be a finite commutative group of order prime to `p`. Over `ℤ_p` the group algebra of `H` is
the product of the rings `ℤ_p[χ]`, for representatives `χ` of the Galois orbits of characters with
values in an algebraic closure of `ℚ_p`, and each factor is a discrete valuation ring with
uniformizer `p`.

Two further examples show what goes wrong for other coefficient maps.

* The residue map `ℤ_3 → 𝔽_3` is not injective, so evaluation at characters with values in `𝔽_3`
  does not determine an element of `ℤ_3[H]`, even for `H = 1`.
* If an extension `L` of `ℚ_2` contains a primitive cube root of unity `ζ` which is fixed by all
  automorphisms of `L` over `ℚ_2`, then `L / ℚ_2` is not Galois. For such an `L`, for instance
  `ℚ_2(ζ, α)` with `α ^ 3 = 2 ζ`, the two faithful characters of a group of order three have
  different orbits under the automorphisms, although they are conjugate over `ℚ_2`.
-/

public section

namespace TauCeti.GaloisOrbitExamples

open MonoidHom

section PadicInt

variable (p : ℕ) [Fact p.Prime] {H : Type*} [CommGroup H]

/-- The group algebra over `ℤ_p` of a finite commutative group of order prime to `p` is a product
over the Galois orbits of characters. -/
example (hH : IsUnit (Nat.card H : ℤ_[p])) :
    ∃ S : Set (H →* (AlgebraicClosure ℚ_[p])ˣ), IsGaloisTransversal ℚ_[p] S ∧
      Nonempty (MonoidAlgebra ℤ_[p] H ≃ₐ[ℤ_[p]] ((χ : S) → χ.val.valueSubalgebra ℤ_[p])) := by
  have : Finite H := Nat.finite_of_card_ne_zero fun h ↦ hH.ne_zero (by simp [h])
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨S, hS⟩ := exists_isGaloisTransversal ℚ_[p] (AlgebraicClosure ℚ_[p]) H
  exact ⟨S, hS, ⟨orbitEvalAlgEquiv hH hS⟩⟩

/-- Each factor of the group algebra over `ℤ_p` is a discrete valuation ring in which `p` is a
uniformizer. -/
example (hH : IsUnit (Nat.card H : ℤ_[p])) (χ : H →* (AlgebraicClosure ℚ_[p])ˣ) :
    IsDiscreteValuationRing (χ.valueSubalgebra ℤ_[p]) ∧
      Irreducible (algebraMap ℤ_[p] (χ.valueSubalgebra ℤ_[p]) p) :=
  have : FaithfulSMul ℤ_[p] (AlgebraicClosure ℚ_[p]) := .trans ℤ_[p] ℚ_[p] _
  ⟨χ.isDiscreteValuationRing_valueSubalgebra hH,
    χ.irreducible_algebraMap_valueSubalgebra hH PadicInt.irreducible_p⟩

end PadicInt

/-- No homomorphism from `ℤ_3` to `𝔽_3` is injective. -/
example (j : ℤ_[3] →+* ZMod 3) : ¬ Function.Injective j := fun h ↦ by
  have h3 : j 3 = j 0 := by
    rw [map_ofNat, map_zero]
    rfl
  exact absurd (h h3) (by norm_num)

/-- The polynomial `X² + X + 1` has no root in `ℤ_2`, since it has none in `𝔽_2`. -/
private theorem sq_add_self_add_one_ne_zero (z : ℤ_[2]) : z ^ 2 + z + 1 ≠ 0 := by
  intro hz
  have hmod := congrArg PadicInt.toZMod hz
  simp only [map_add, map_pow, map_one, map_zero] at hmod
  generalize PadicInt.toZMod z = a at hmod
  revert a
  decide

/-- There is no primitive cube root of unity in `ℚ_2`. -/
theorem not_isPrimitiveRoot_three_padic_two (ζ : ℚ_[2]) : ¬ IsPrimitiveRoot ζ 3 := by
  intro hζ
  have hsum : ζ ^ 2 + ζ + 1 = 0 := by
    have h := hζ.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
    linear_combination h
  have hnorm : ‖ζ‖ ≤ 1 := (norm_eq_one_of_pow_eq_one hζ.pow_eq_one three_ne_zero).le
  exact sq_add_self_add_one_ne_zero ⟨ζ, hnorm⟩ (PadicInt.ext hsum)

/-- An extension of `ℚ_2` with a primitive cube root of unity which is fixed by all automorphisms
is not Galois. -/
example (L : Type*) [Field L] [Algebra ℚ_[2] L] (ζ : L) (hζ : IsPrimitiveRoot ζ 3)
    (hfix : ∀ σ : L ≃ₐ[ℚ_[2]] L, σ ζ = ζ) : ¬ IsGalois ℚ_[2] L := by
  intro _
  obtain ⟨z, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ζ).mpr hfix
  exact not_isPrimitiveRoot_three_padic_two z
    (hζ.of_map_of_injective (algebraMap ℚ_[2] L).injective)

end TauCeti.GaloisOrbitExamples
