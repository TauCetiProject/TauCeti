/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KTheory.Gaussian

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Integers

/-!
# Checks for the computation of `K₂(ℚ(i))`

Let `K = ℚ(i)`, so that `𝓞 K = ℤ[i]`.

* Restriction `K₂(ℤ) → K₂(ℤ[i])` is trivial, although `{-1, -1}` generates `K₂(ℤ)`.
* `K₂(ℚ(i))` is not trivial, although its tame kernel is: there is a class with tame symbol `-1` at
  the prime `(3)`.
* A residue at one prime determines a class of `K₂(ℚ(i))` with trivial tame symbols elsewhere.
* The prime of norm `2` needs its own argument. The units `1` and `-1` are congruent modulo that
  prime, but their difference has norm `4 = 2²`, and Tate's criterion asks for less than `2²`. The
  difference of `i` and `1` has norm `2`.
-/

public section

open IsDedekindDomain NumberField

open scoped DirectSum

namespace TauCeti.Examples.GaussianK2

open AlgebraicK2

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

example (x : AlgebraicK2 ℤ) : map (algebraMap ℤ (𝓞 K)) x = 1 := by
  rw [← Subgroup.mem_bot, ← symbolSubgroup_ringOfIntegers_eq_bot_of_four K]
  exact map_symbolSubgroup_le _
    (Subgroup.mem_map_of_mem _ (symbolSubgroup_int_eq_top ▸ Subgroup.mem_top x))

example : Nontrivial (AlgebraicK2 K) := by
  have h3 : Prime ((3 : ℕ) : 𝓞 K) :=
    prime_natCast_of_mod_four_eq_three Nat.prime_three (by norm_num)
  let 𝔭 : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {((3 : ℕ) : 𝓞 K)}, (Ideal.span_singleton_prime h3.ne_zero).2 h3, by simp⟩
  have hmem : (3 : 𝓞 K) ∈ 𝔭.asIdeal := Ideal.mem_span_singleton_self _
  -- `2 ∉ (3)`, so `-1` is a nontrivial element of `(ℤ[i] ⧸ (3))ˣ`
  have h2 : (-1 : (𝓞 K ⧸ 𝔭.asIdeal)ˣ) ≠ 1 := fun h ↦ by
    have h' := congrArg Units.val h
    rw [Units.val_neg, Units.val_one, ← map_one (Ideal.Quotient.mk 𝔭.asIdeal), ← map_neg,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h'
    refine 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    convert add_mem hmem h' using 1
    norm_num
  obtain ⟨x, hx⟩ := 𝔭.algebraicK2TameHom_surjective (F := K) (-1)
  exact ⟨x, 1, fun h ↦ h2 (by rw [← hx, h, map_one])⟩

open Classical in
example (𝔭 : HeightOneSpectrum (𝓞 K)) (r : Additive (𝓞 K ⧸ 𝔭.asIdeal)ˣ) :
    ∃! x : Additive (AlgebraicK2 K), totalTameHom (𝓞 K) x =
      DirectSum.of (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ Additive (𝓞 K ⧸ 𝔭.asIdeal)ˣ) 𝔭 r :=
  (totalTameHom_bijective_of_four K).existsUnique _

example {ζ : K} (hζ : IsPrimitiveRoot ζ 4) :
    Algebra.norm ℤ (1 - (-1) : 𝓞 K) = 4 ∧ Algebra.norm ℤ (hζ.toInteger - 1) = 2 := by
  constructor
  · simpa [one_add_one_eq_two] using hζ.norm_intCast_add_intCast_mul_toInteger_of_four 2 0
  · simpa [sub_eq_neg_add] using hζ.norm_intCast_add_intCast_mul_toInteger_of_four (-1) 1

end TauCeti.Examples.GaussianK2
