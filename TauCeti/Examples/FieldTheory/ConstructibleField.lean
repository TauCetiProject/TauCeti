/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.ConstructibleField.SquareRootTower
public import TauCeti.Geometry.Euclidean.RulerAndCompass.GaussWantzel
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Checks: degrees of constructible numbers and constructible regular polygons

* A number of degree `3` over `ℚ` is not constructible. So a cube root of `2` is not constructible
  and the cube cannot be duplicated (Stewart, Theorem 7.13), and `cos (2π/9)`, of degree `3`, is
  not constructible, so the angle `2π/3` cannot be trisected (Stewart, Theorem 7.14).
* The vertex `e^{2πi/17}` of the regular `17`-gon is constructible, since `φ(17) = 16`, and the
  vertices of the regular heptagon and nonagon are not, since `φ(7) = φ(9) = 6`.
* The `n` in `[3, 40]` with `φ(n)` a power of two are `3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24,
  30, 32, 34, 40`, and for `n = 1, 2` the vertices `e^{2πi/n} = 1, -1` are constructible, with
  `n = 2 ^ 0` and `n = 2 ^ 1`.
* The regular `15`-gon is constructible, since `15 = 3 * 5` is a product of distinct Fermat primes.
* `n = 0` has to be excluded from the theorem of Gauss and Wantzel: `e^{2πi/0} = 1` is
  constructible, but `0` is not a power of two times a product of Fermat primes.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015: Theorems 7.13 and 7.14, p. 99.
-/

public section

open Polynomial TauCeti

namespace TauCeti.Examples.ConstructibleField

/-- A complex number whose minimal polynomial over `ℚ` has degree `3` is not constructible, since
`3` is not a power of two. -/
theorem notMem_constructibleField_of_natDegree_minpoly_eq_three {z : ℂ}
    (h : (minpoly ℚ z).natDegree = 3) : z ∉ constructibleField := fun hz ↦ by
  obtain ⟨-, k, hk⟩ := exists_natDegree_minpoly_eq_two_pow hz
  rw [h] at hk
  obtain _ | k := k <;> omega

/-- **Check.** The cube cannot be duplicated with ruler and compass: a cube root of `2` is not
constructible (Stewart, Theorem 7.13). -/
theorem not_isRulerCompassConstructible_of_pow_three_eq_two {z : ℂ} (hz : z ^ 3 = 2) :
    ¬ IsRulerCompassConstructible z := by
  rw [isRulerCompassConstructible_iff]
  refine notMem_constructibleField_of_natDegree_minpoly_eq_three ?_
  rw [minpoly_eq_X_pow_three_sub_two hz]
  compute_degree!

/-- `-2 cos (2π/9)` is a root of `X³ - 3X - 1`, by the triple-angle formula
`cos (3θ) = 4 cos³ θ - 3 cos θ` and `cos (2π/3) = -1/2`. -/
theorem neg_two_mul_cos_two_pi_div_nine_pow_three_sub_three_mul_sub_one_eq_zero :
    (-2 * Real.cos (2 * Real.pi / 9)) ^ 3 - 3 * (-2 * Real.cos (2 * Real.pi / 9)) - 1 = 0 := by
  have h : Real.cos (3 * (2 * Real.pi / 9)) = -1 / 2 := by
    rw [show 3 * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  rw [Real.cos_three_mul] at h
  linear_combination (-2) * h

/-- **Check.** The angle `2π/3` cannot be trisected with ruler and compass: `cos (2π/9)` has
degree `3` over `ℚ`, so it is not constructible (Stewart, Theorem 7.14). -/
theorem not_isRulerCompassConstructible_cos_two_pi_div_nine :
    ¬ IsRulerCompassConstructible (Real.cos (2 * Real.pi / 9) : ℂ) := by
  rw [isRulerCompassConstructible_iff]
  intro h
  have hw : minpoly ℚ (-2 * (Real.cos (2 * Real.pi / 9) : ℂ)) = X ^ 3 - 3 * X - 1 := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_three_mul_X_sub_one
      ?_ (by monicity!)).symm
    simp only [map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
    exact_mod_cast neg_two_mul_cos_two_pi_div_nine_pow_three_sub_three_mul_sub_one_eq_zero
  refine notMem_constructibleField_of_natDegree_minpoly_eq_three ?_
    (mul_mem (neg_mem (ofNat_mem _ 2)) h)
  rw [hw]
  compute_degree!

/-- **Check.** The regular `17`-gon is constructible with ruler and compass: `φ(17) = 2 ^ 4`. -/
theorem isRulerCompassConstructible_exp_seventeen :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (17 : ℕ))) := by
  rw [isRulerCompassConstructible_iff, exp_mem_constructibleField_iff_totient (by norm_num)]
  exact ⟨4, by decide⟩

/-- `φ(n) = 6` is not a power of two, so the regular `n`-gon is not constructible. -/
theorem not_isRulerCompassConstructible_exp_of_totient_eq_six {n : ℕ} (hn : n.totient = 6) :
    ¬ IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [isRulerCompassConstructible_iff, exp_mem_constructibleField_iff_totient hn0, hn]
  rintro ⟨_ | _ | k, hk⟩ <;> omega

/-- **Check.** The regular heptagon is not constructible with ruler and compass: `φ(7) = 6`. -/
theorem not_isRulerCompassConstructible_exp_seven :
    ¬ IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))) :=
  not_isRulerCompassConstructible_exp_of_totient_eq_six (by decide)

/-- **Check.** The regular nonagon is not constructible with ruler and compass: `φ(9) = 6`. -/
theorem not_isRulerCompassConstructible_exp_nine :
    ¬ IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) :=
  not_isRulerCompassConstructible_exp_of_totient_eq_six (by decide)

/-- **Check.** The `n` in `[3, 40]` with `φ(n)` a power of two; by `Nat.totient_eq_two_pow_iff`
they are exactly the `2ᵏ p₁ ⋯ p_r` in that range with distinct `pᵢ ∈ {3, 5, 17}`. -/
theorem exists_totient_eq_two_pow_iff_of_mem_Icc :
    ∀ n ∈ Finset.Icc 3 40, (∃ k, n.totient = 2 ^ k) ↔
      n ∈ ({3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24, 30, 32, 34, 40} : Finset ℕ) := by
  -- Being a power of two is decidable as dividing `2 ^ m`, since `m < 2 ^ m`.
  have h (m : ℕ) : (∃ k, m = 2 ^ k) ↔ m ∣ 2 ^ m := by
    rw [Nat.dvd_prime_pow Nat.prime_two]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ Nat.lt_two_pow_self.le, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  simp only [h]
  decide

/-- **Check.** For `n = 1` and `n = 2` the vertices `e^{2πi/n}`, which are `1` and `-1`, are
constructible, as `n = 2 ^ 0` and `n = 2 ^ 1`. -/
theorem isRulerCompassConstructible_exp_one_and_two :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (1 : ℕ))) ∧
      IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ))) :=
  ⟨(isRulerCompassConstructible_exp_iff one_ne_zero).2 ⟨0, ∅, by simp, rfl⟩,
    (isRulerCompassConstructible_exp_iff two_ne_zero).2 ⟨1, ∅, by simp, rfl⟩⟩

/-- **Check.** The regular `15`-gon is constructible with ruler and compass: `15 = 3 * 5` is a
product of the distinct Fermat primes `3 = 2 ^ 2 ^ 0 + 1` and `5 = 2 ^ 2 ^ 1 + 1`. -/
theorem isRulerCompassConstructible_exp_fifteen :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (15 : ℕ))) := by
  rw [isRulerCompassConstructible_exp_iff (by norm_num)]
  refine ⟨0, {3, 5}, ?_, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨⟨Nat.prime_three, 0, rfl⟩, Nat.prime_five, 1, rfl⟩

/-- **Check.** The hypothesis `n ≠ 0` of the theorem of Gauss and Wantzel is needed: the point
`e^{2πi/0} = 1` is constructible, but `0` is not a power of two times a product of Fermat
primes. -/
theorem isRulerCompassConstructible_exp_zero_and_not_exists_eq_two_pow_mul_prod :
    IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (0 : ℕ))) ∧
      ¬ ∃ (k : ℕ) (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ ∃ m : ℕ, p = Nat.fermatNumber m) ∧
        0 = 2 ^ k * ∏ p ∈ s, p := by
  refine ⟨by simpa using IsRulerCompassConstructible.one, ?_⟩
  rw [← Nat.totient_eq_two_pow_iff, Nat.totient_zero]
  rintro ⟨k, hk⟩
  exact pow_ne_zero k two_ne_zero hk.symm

end TauCeti.Examples.ConstructibleField
