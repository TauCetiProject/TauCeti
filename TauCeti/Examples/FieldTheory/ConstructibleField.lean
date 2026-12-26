/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.ConstructibleField.SquareRootTower
public import TauCeti.Geometry.Euclidean.RulerAndCompass
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Checks: degrees of constructible numbers and constructible regular polygons

* A number of degree `3` over `ℚ` is not constructible. So a cube root of `2` is not constructible
  and the cube cannot be duplicated (Stewart, Theorem 7.13), and `cos (2π/9)`, of degree `3`, is
  not constructible, so the angle `2π/3` cannot be trisected (Stewart, Theorem 7.14).
* The vertex `e^{2πi/17}` of the regular `17`-gon is constructible, since `φ(17) = 16`, and the
  vertices of the regular heptagon and nonagon are not, since `φ(7) = φ(9) = 6`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015: Theorems 7.13 and 7.14, p. 99.
-/

public section

open Polynomial TauCeti

namespace TauCeti.Examples.ConstructibleField

/-- A complex number whose minimal polynomial over `ℚ` has degree `3` is not constructible, since
`3` is not a power of two. -/
theorem not_mem_constructibleField_of_natDegree_minpoly_eq_three {z : ℂ}
    (h : (minpoly ℚ z).natDegree = 3) : z ∉ constructibleField := fun hz ↦ by
  obtain ⟨-, k, hk⟩ := exists_natDegree_minpoly_eq_two_pow hz
  rw [h] at hk
  obtain _ | _ | k := k
  · norm_num at hk
  · norm_num at hk
  · have := Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 k)
    omega

/-- **Check.** The cube cannot be duplicated with ruler and compass: a cube root of `2` is not
constructible (Stewart, Theorem 7.13). -/
theorem not_isRulerCompassConstructible_of_pow_three_eq_two {z : ℂ} (hz : z ^ 3 = 2) :
    ¬ IsRulerCompassConstructible z := by
  rw [isRulerCompassConstructible_iff]
  refine not_mem_constructibleField_of_natDegree_minpoly_eq_three ?_
  rw [minpoly_eq_X_pow_three_sub_two hz]
  compute_degree!

/-- `-2 cos (2π/9)` is a root of `X³ - 3X - 1`, by the triple-angle formula
`cos (3θ) = 4 cos³ θ - 3 cos θ` and `cos (2π/3) = -1/2`. -/
theorem neg_two_mul_cos_two_pi_div_nine_pow_three :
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
    exact_mod_cast neg_two_mul_cos_two_pi_div_nine_pow_three
  refine not_mem_constructibleField_of_natDegree_minpoly_eq_three ?_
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
  rintro ⟨_ | _ | _ | k, hk⟩
  all_goals norm_num [pow_succ] at hk
  omega

/-- **Check.** The regular heptagon is not constructible with ruler and compass: `φ(7) = 6`. -/
theorem not_isRulerCompassConstructible_exp_seven :
    ¬ IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))) :=
  not_isRulerCompassConstructible_exp_of_totient_eq_six (by decide)

/-- **Check.** The regular nonagon is not constructible with ruler and compass: `φ(9) = 6`. -/
theorem not_isRulerCompassConstructible_exp_nine :
    ¬ IsRulerCompassConstructible (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) :=
  not_isRulerCompassConstructible_exp_of_totient_eq_six (by decide)

end TauCeti.Examples.ConstructibleField
