/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Multiplication
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.SingleBlock
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Modulation by plane waves on the Besov spaces `B^s_{∞,q}`

Multiplication by a smooth function `g` whose derivatives of order at most `N > |s|` are bounded by
`G` is bounded on every Besov space `B^s_{p,q}`, with operator norm at most `C G` for a constant `C`
depending on the Littlewood–Paley partition, `s` and `N`
(`TauCeti.BesovSpace.exists_norm_smulLeftCLM_le`). For `s > 0` the derivatives of `g` cannot be
dropped from this bound: on `B^s_{∞,q}`, for bump functions with `φ.rOut ≤ 2 φ.rIn` in positive
dimension, no constant `C` bounds the operator norm by `C sup |g|`.

The plane wave `e_ξ(x) = 𝐞 ⟪x, ξ⟫` has modulus `1`, and multiplying the constant function `1` by it
gives `e_ξ` (`TemperedDistribution.smulLeftCLM_fourierChar_inner_fourierInv_delta`). If
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, the plane wave is its own Littlewood–Paley block of index
`j + 1`, so in the Besov space `B^s_{∞,q}` (the Hölder–Zygmund space for `q = ∞`) it has norm
`2^{(j+1)s}`, while `1` has norm `1`.
Hence multiplication by `e_ξ` has operator norm at least `2^{(j+1)s}` on `B^s_{∞,q}`
(`TauCeti.BesovSpace.two_rpow_le_norm_smulLeftCLM_fourierChar_inner`), although `sup |e_ξ| = 1`.
When every dyadic window contains a frequency, which is the case when `φ.rOut ≤ 2 φ.rIn` in positive
dimension, and `s > 0`, this rules out any bound of the operator norm by `C sup |g|`
(`TauCeti.BesovSpace.not_exists_norm_smulLeftCLM_le_mul_of_norm_le`). The derivatives of `e_ξ`, of
size `2π ‖ξ‖`, are what enter the constant.

## Main results

* `TauCeti.BesovSpace.toDistr_smulLeftCLM_fourierChar_inner_one`: `e_ξ · 1 = e_ξ`.
* `TauCeti.BesovSpace.two_rpow_le_norm_smulLeftCLM_fourierChar_inner`: multiplication by a plane
  wave of dyadic frequency has operator norm at least `2^{(j+1)s}` on `B^s_{∞,q}`.
* `TauCeti.BesovSpace.not_exists_norm_smulLeftCLM_le_mul_of_norm_le`: for `s > 0` no bound of the
  operator norm of a multiplication by `C sup |g|` holds on `B^s_{∞,q}`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.8.2 (smooth functions as pointwise
  multipliers of Besov spaces).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real
open scoped ENNReal SchwartzMap RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **A plane wave times `1`.** Multiplying `1 ∈ B^s_{∞,q}` by the plane wave
`x ↦ 𝐞 ⟪x, ξ⟫` gives the plane wave `𝓕⁻ δ_ξ`. -/
theorem toDistr_smulLeftCLM_fourierChar_inner_one (ξ : E)
    (hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) x‖ ≤ C) :
    (smulLeftCLM ℂ φ s ∞ q (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) hbd 1).toDistr = 𝓕⁻ (delta ξ) := by
  rw [toDistr_smulLeftCLM, toDistr_one, ← fourierInv_delta_zero,
    smulLeftCLM_fourierChar_inner_fourierInv_delta, add_zero]

/-- **Multiplication by a plane wave of dyadic frequency is large on `B^s_{∞,q}`.** If
`2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn`, multiplication by the plane wave `x ↦ 𝐞 ⟪x, ξ⟫`, a function of
modulus `1`, has operator norm at least `2^{(j+1)s}` on `B^s_{∞,q}`: it sends `1`, of norm `1`, to
the plane wave, of norm `2^{(j+1)s}`. -/
theorem two_rpow_le_norm_smulLeftCLM_fourierChar_inner {ξ : E} {j : ℕ}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn)
    (hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) x‖ ≤ C) :
    2 ^ (s * (j + 1 : ℕ)) ≤ ‖smulLeftCLM ℂ φ s ∞ q (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) hbd‖ := by
  set T := smulLeftCLM ℂ φ s ∞ q (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) hbd
  calc 2 ^ (s * (j + 1 : ℕ)) = ‖T 1‖ :=
        (norm_eq_of_toDistr_eq_fourierInv_delta
          (toDistr_smulLeftCLM_fourierChar_inner_one ξ hbd) h₁ h₂).symm
    _ ≤ ‖T‖ * ‖(1 : BesovSpace ℂ φ s ∞ q)‖ := T.le_opNorm 1
    _ = ‖T‖ := by rw [norm_one, mul_one]

/-- **Multiplication on `B^s_{∞,q}`, `s > 0`, is not controlled by the supremum.** If every dyadic
window `2^j φ.rOut ≤ ‖ξ‖ ≤ 2^{j+1} φ.rIn` is nonempty, as when `φ.rOut ≤ 2 φ.rIn` in positive
dimension, and `s > 0`, then no constant `C` satisfies `‖g u‖ ≤ C M ‖u‖` on `B^s_{∞,q}` for every
`g` whose derivatives of order at most `⌊|s|⌋₊ + 1` are bounded and with `|g| ≤ M`: plane waves of
large frequency violate it. -/
theorem not_exists_norm_smulLeftCLM_le_mul_of_norm_le [Nontrivial E] (hφ : φ.rOut ≤ 2 * φ.rIn)
    (hs : 0 < s) :
    ¬ ∃ C : ℝ, ∀ (g : E → ℂ) (hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
      (M : ℝ), (∀ x, ‖g x‖ ≤ M) → ‖smulLeftCLM ℂ φ s ∞ q g hbd‖ ≤ C * M := by
  rintro ⟨C, hC⟩
  -- The norms `2^{(j+1)s} = (2^s)^{j+1}` are unbounded.
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (one_lt_rpow one_lt_two hs)
  obtain ⟨ξ, hξ⟩ := exists_norm_eq E (mul_nonneg (by positivity) φ.rOut_pos.le :
    (0 : ℝ) ≤ 2 ^ j * φ.rOut)
  have h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn := by
    rw [hξ, pow_succ, mul_assoc]
    gcongr
  have hbd : ∀ n ≤ ⌊|s|⌋₊ + 1, ∃ C, ∀ x,
      ‖iteratedFDeriv ℝ n (fun x : E ↦ (𝐞 ⟪x, ξ⟫ : ℂ)) x‖ ≤ C :=
    fun n _ ↦ ⟨_, norm_iteratedFDeriv_fourierChar_inner_le ξ n⟩
  have hle := (two_rpow_le_norm_smulLeftCLM_fourierChar_inner (q := q) hξ.ge h₂ hbd).trans
    (hC _ hbd 1 fun x ↦ by simp)
  have hpow : (2 : ℝ) ^ (s * (j + 1 : ℕ)) = (2 ^ s) ^ (j + 1) := by
    rw [rpow_mul zero_le_two, rpow_natCast]
  have hmono : ((2 : ℝ) ^ s) ^ j ≤ (2 ^ s) ^ (j + 1) :=
    pow_le_pow_right₀ (one_le_rpow one_le_two hs.le) j.le_succ
  rw [hpow, mul_one] at hle
  linarith

end TauCeti.BesovSpace
