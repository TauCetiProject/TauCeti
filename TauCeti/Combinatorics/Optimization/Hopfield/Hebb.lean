/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.Hopfield.Energy
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Overlap
import Mathlib.Data.Finset.CastCard

/-!
# Hebbian weights and the alignment margin

The Hebbian weights `TauCeti.hebb ξ` of a finite family of patterns `ξ μ : ι → Bool` are the sum
of the outer products `σ^μ σ^μᵀ` of the spin vectors `σ^μ = spin (ξ μ)`, minus `p` times the
identity, where `p` is the number of patterns. They form a symmetric matrix
(`TauCeti.isSymm_hebb`) with zero diagonal (`TauCeti.hebb_apply_self`), and with zero thresholds
the local field of a configuration `x` with spins `s` is
`h_i(x) = Σ_μ ⟪σ^μ, s⟫ σ^μ_i - p s_i` (`TauCeti.localField_hebb`), while on `n` units its Hopfield
energy is `p n / 2 - (∑ μ, (∑ i, σ^μ_i s_i) ^ 2) / 2` (`TauCeti.hopfieldEnergy_hebb_zero`).

The patterns are pairwise orthogonal when `⟪σ^μ, σ^ν⟫ = 0` for `μ ≠ ν`. For such patterns, and
more generally whenever every other pattern is orthogonal to a pattern `ξ ν`, the field at every
unit is aligned with `ξ ν`, up to an error controlled by the Hamming distance `d` from `x` to
`ξ ν`: on `n` units,
`n - p (2d + 1) ≤ σ^ν_i h_i(x)` (`TauCeti.le_spin_mul_localField_hebb`). Indeed
`⟪σ^ν, s⟫ = n - 2d`, while each other pattern has `|⟪σ^μ, s⟫| ≤ 2d` since `⟪σ^μ, σ^ν⟫ = 0`.
When `p (2d + 1) ≤ n` the margin is nonnegative, so at every unit the field vanishes or has the
sign of the pattern's spin; this is the estimate behind the retrieval of a pattern from the
configurations in its Hamming ball.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University
  Press, 2003, eq. (42.5), p. 507, for the Hebbian weights as a sum of outer products.
* For `d = 0`, compare `patterns_pairwise_orthogonal` (the Hebbian weights send the spins of
  each of `p` orthogonal patterns to `n - p` times themselves) in M. Cipollina, M. Karatarakis and
  F. Wiedijk, *Formalized Hopfield Networks and Boltzmann Machines* (2026), whose Hebbian weights
  also have zero diagonal.
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- The Hebbian weights of the patterns `ξ μ`: the sum over the patterns of the outer product of
the spin vector of `ξ μ` with itself, minus the number of patterns times the identity, so that
the diagonal is zero. -/
def hebb (ξ : κ → ι → Bool) : Matrix ι ι ℝ :=
  ∑ μ, vecMulVec (spin (ξ μ)) (spin (ξ μ)) - (Fintype.card κ : ℝ) • 1

variable (ξ : κ → ι → Bool)

theorem hebb_def :
    hebb ξ = ∑ μ, vecMulVec (spin (ξ μ)) (spin (ξ μ)) - (Fintype.card κ : ℝ) • 1 :=
  (rfl)

theorem hebb_apply (i j : ι) :
    hebb ξ i j = ∑ μ, spin (ξ μ) i * spin (ξ μ) j - if i = j then (Fintype.card κ : ℝ) else 0 := by
  simp [hebb_def, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply]

/-- The Hebbian weights have zero diagonal. -/
@[simp]
theorem hebb_apply_self (i : ι) : hebb ξ i i = 0 := by
  simp [hebb_apply, spin_mul_spin]

/-- The Hebbian weights are symmetric. -/
@[simp]
theorem isSymm_hebb : (hebb ξ).IsSymm :=
  IsSymm.ext fun i j ↦ by simp only [hebb_apply, mul_comm, eq_comm]

variable [Fintype ι]

/-- Applying the Hebbian weights to `v` gives the patterns' spin vectors weighted by their dot
products with `v`, minus `v` times the number of patterns. -/
theorem hebb_mulVec (v : ι → ℝ) :
    hebb ξ *ᵥ v = ∑ μ, (spin (ξ μ) ⬝ᵥ v) • spin (ξ μ) - (Fintype.card κ : ℝ) • v := by
  simp [hebb_def, sub_mulVec, sum_mulVec, vecMulVec_mulVec, smul_mulVec]

/-- With zero thresholds, the field of the Hebbian weights at unit `i` is
`Σ_μ ⟪σ^μ, s⟫ σ^μ_i - p s_i`, where `σ^μ` and `s` are the spins of the patterns and of `x`. -/
theorem localField_hebb (x : ι → Bool) (i : ι) :
    (hebb ξ).localField 0 x i =
      ∑ μ, spin (ξ μ) ⬝ᵥ spin x * spin (ξ μ) i - Fintype.card κ * spin x i := by
  simp [localField_def, hebb_mulVec, Finset.sum_apply]

/-- With zero thresholds, the Hopfield energy of the zero-diagonal Hebbian weights equals
`p n / 2 - (∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2) / 2`, where `p = Fintype.card κ` is the
number of patterns and `n = Fintype.card ι` is the number of units. -/
theorem hopfieldEnergy_hebb_zero (x : ι → Bool) :
    (hebb ξ).hopfieldEnergy 0 x =
      (Fintype.card κ * Fintype.card ι : ℝ) / 2 -
        (∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2) / 2 := by
  have hself : spin x ⬝ᵥ spin x = Fintype.card ι := by
    simp [dotProduct]
  have hdot :
      spin x ⬝ᵥ (hebb ξ *ᵥ spin x) =
        ∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2 - Fintype.card κ * Fintype.card ι := by
    rw [hebb_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, hself]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (spin x), ← sq, dotProduct]
  rw [Matrix.hopfieldEnergy_def, neg_zero, ising_zero_eq_dotProduct_mulVec, smul_mulVec,
    dotProduct_smul, smul_eq_mul, hdot]
  ring

/-- **Alignment margin of the Hebbian weights.** If every other pattern is orthogonal to the
pattern `ξ ν` (for instance, if the patterns are pairwise orthogonal), then with zero
thresholds the field at every unit `i` of a configuration `x` agrees in sign with the pattern
`ξ ν` up to a margin: `n - p (2d + 1) ≤ σ^ν_i h_i(x)`, where `n` is the number of units, `p` the
number of patterns and `d` the Hamming distance from `x` to `ξ ν`. -/
theorem le_spin_mul_localField_hebb
    (ν : κ) (hξ : ∀ ⦃μ⦄, μ ≠ ν → spin (ξ μ) ⬝ᵥ spin (ξ ν) = 0) (x : ι → Bool) (i : ι) :
    (Fintype.card ι : ℝ) - Fintype.card κ * (2 * hammingDist x (ξ ν) + 1) ≤
      spin (ξ ν) i * (hebb ξ).localField 0 x i := by
  classical
  set d : ℝ := (hammingDist x (ξ ν) : ℝ)
  -- The term of the pattern `ν` itself is `⟪σ^ν, s⟫ = n - 2d`.
  have hν : spin (ξ ν) i * (spin (ξ ν) ⬝ᵥ spin x * spin (ξ ν) i) = Fintype.card ι - 2 * d := by
    rw [mul_comm, mul_assoc, spin_mul_spin, mul_one, spin_dotProduct_spin, hammingDist_comm]
  -- Every other pattern contributes at least `-2d`, by orthogonality.
  have hμ : ∀ μ ∈ univ.erase ν,
      -(2 * d) ≤ spin (ξ ν) i * (spin (ξ μ) ⬝ᵥ spin x * spin (ξ μ) i) := by
    intro μ hμ
    have h := abs_spin_dotProduct_sub_spin_dotProduct_le (ξ μ) x (ξ ν)
    rw [hξ (ne_of_mem_erase hμ), sub_zero] at h
    have hs : |spin (ξ ν) i * (spin (ξ μ) ⬝ᵥ spin x * spin (ξ μ) i)| =
        |spin (ξ μ) ⬝ᵥ spin x| := by
      rw [abs_mul, abs_mul, abs_spin, abs_spin, one_mul, mul_one]
    exact (neg_le_neg h).trans (hs ▸ neg_abs_le _)
  have hsum : -(2 * d) * (Fintype.card κ - 1) ≤
      ∑ μ ∈ univ.erase ν, spin (ξ ν) i * (spin (ξ μ) ⬝ᵥ spin x * spin (ξ μ) i) := by
    have := Finset.card_nsmul_le_sum _ _ _ hμ
    rwa [nsmul_eq_mul, cast_card_erase_of_mem (mem_univ ν), card_univ, mul_comm] at this
  -- The self-coupling term `-p σ^ν_i s_i` is at least `-p`.
  have hself : spin (ξ ν) i * spin x i ≤ 1 := by
    have := le_abs_self (spin (ξ ν) i * spin x i)
    rwa [abs_mul, abs_spin, abs_spin, one_mul] at this
  rw [localField_hebb, mul_sub, mul_sum, ← add_sum_erase _ _ (mem_univ ν), hν]
  have hp := mul_le_mul_of_nonneg_left hself (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  linarith

end TauCeti
