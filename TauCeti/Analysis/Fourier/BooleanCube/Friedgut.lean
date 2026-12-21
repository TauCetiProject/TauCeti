/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Junta
import TauCeti.Analysis.Fourier.BooleanCube.Hypercontractivity
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Friedgut's junta theorem

Let `f` be a sign-valued function on the Boolean cube, `ε ≥ 0` and `k` a natural number.
The set `influentialSet ε k f` consists of the coordinates `i` for which
`ε ^ 2 ≤ 9 ^ k * totalInfluence f ^ 2 * influence i f`. At `ε = 0` this includes every coordinate.
For `ε > 0`, `TauCeti.card_influentialSet_mul_sq_le` bounds their number by
`9 ^ k * totalInfluence f ^ 3 / ε ^ 2`.

* `TauCeti.sum_sq_walshCoeff_le_of_not_subset_influentialSet` bounds the weight on sets of size
  at most `k` containing a coordinate outside the influential set by `ε`.
* `TauCeti.exists_junta_dens_ne_le` gives a sign-valued approximation depending only on the
  influential coordinates when `totalInfluence f ≤ ε * (k + 1)`. This bound implies `ε ≥ 0`.
  The disagreement density is at most `2 * ε`.

Each excluded set contains at least one coordinate outside the influential set. At noise
parameter `1/3`, the stability of the derivative in such a direction is at most the influence
of that coordinate times its square root. For positive total influence, the threshold bounds
this square root by `ε / (3 ^ k * totalInfluence f)`. If the total influence vanishes, every
coordinate has zero influence. The weight above degree `k` contributes at most
`totalInfluence f / (k + 1)` to the rounding error.

## References

* E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*,
  Combinatorica 18 (1998), 27–35.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), §9.6, Theorem 9.28 and Friedgut's Junta Theorem. The spectral argument
  here gives error `2 * ε`. The book gives the sharper bound `ε`.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For sign-valued `f`, the Walsh weight on sets of size at most `k` that contain a coordinate
outside `influentialSet ε k f` is at most `ε` for every `ε ≥ 0`. -/
theorem sum_sq_walshCoeff_le_of_not_subset_influentialSet {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (f : (ι → ZMod 2) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ S with #S ≤ k ∧ ¬S ⊆ influentialSet ε k f, walshCoeff f S ^ 2 ≤ ε := by
  have h₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have h₁ : (1 : ℝ) / 3 ≤ 1 := by norm_num
  apply (mul_le_mul_iff_right₀ (pow_pos h₀ (k - 1))).mp
  refine (pow_mul_sum_sq_walshCoeff_le_sum_noiseStability_cubeDeriv h₀.le h₁ k _ f).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h₀.le h₁ (Nat.sub_le k 1)) hε)
  have hstab := sum_pow_mul_sq_walshCoeff_le_influence_rpow h₀.le h₁ hf
  simp only [← noiseStability_cubeDeriv, show (2 : ℝ) / (1 + 1 / 3) = 3 / 2 by norm_num,
    Real.rpow_three_div_two_eq_mul_sqrt] at hstab
  refine (sum_le_sum fun i _ ↦ hstab i).trans ?_
  rcases (totalInfluence_nonneg f).eq_or_lt with hI | hI
  · simp [(totalInfluence_eq_zero_iff f).1 hI.symm, hε]
  -- Clear the damping factor and the total influence before comparing summands.
  rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity), ← mul_le_mul_iff_left₀ hI,
    mul_sum, sum_mul]
  calc
    _ ≤ ∑ i ∈ (influentialSet ε k f)ᶜ, ε * influence i f := by
      refine sum_le_sum fun i hi ↦ ?_
      have hbound := (notMem_influentialSet_iff hε).mp (mem_compl.mp hi)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hbound.le (influence_nonneg i f))
      exact le_of_eq (by ring)
    _ ≤ ε * totalInfluence f := by
      rw [totalInfluence_def, mul_sum]
      exact sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg hε (influence_nonneg i f)

/-- **Friedgut's junta theorem.** If the total influence of a sign-valued function is at most
`ε * (k + 1)`, it agrees with a sign-valued function of its influential coordinates
outside a fraction at most `2 * ε` of the cube. -/
theorem exists_junta_dens_ne_le {ε : ℝ} (k : ℕ) (f : (ι → ZMod 2) → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hk : totalInfluence f ≤ ε * (k + 1)) :
    ∃ h : (ι → ZMod 2) → ℝ, (∀ x, h x = 1 ∨ h x = -1) ∧
      DependsOn h (influentialSet ε k f : Set ι) ∧
      (({x | f x ≠ h x} : Finset (ι → ZMod 2)).dens : ℝ) ≤ 2 * ε := by
  have hpos : 0 < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  have hε := nonneg_of_mul_nonneg_left ((totalInfluence_nonneg f).trans hk) hpos
  obtain ⟨h, hh, hJ, hle⟩ :=
    exists_dependsOn_dens_ne_le_sum_sq_walshCoeff_add hf (influentialSet ε k f) k
  refine ⟨h, hh, hJ, hle.trans ?_⟩
  rw [two_mul]
  exact add_le_add (sum_sq_walshCoeff_le_of_not_subset_influentialSet hε k f hf)
    ((div_le_iff₀ hpos).2 hk)

end TauCeti
