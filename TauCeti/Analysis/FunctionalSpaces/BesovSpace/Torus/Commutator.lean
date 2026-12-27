/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
import TauCeti.Analysis.Fourier.Torus.Commutator
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# The commutator of a periodic Littlewood–Paley block with a Lipschitz function

Let `Δⱼ` be the periodic Littlewood–Paley blocks on the torus `𝕋ᵈ = UnitAddTorus d`
(`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp`), and let `a : 𝕋ᵈ → ℂ` be a function whose lift to
`ℝᵈ` is `K`-Lipschitz. This file proves that the commutator of `Δⱼ` with multiplication by `a`
gains one derivative: for `1 ≤ p ≤ ∞`,

`‖Δⱼ (a g) - a Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p`

(`TauCeti.UnitAddTorus.exists_eLpNorm_littlewoodPaleyBlockLp_mul_sub_mul_le`). This is the periodic
form of `TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le` on `ℝᵈ`.

The block `Δⱼ` averages the translates of a function on the torus against the kernel `𝓕⁻ ψⱼ` on
`ℝᵈ`, so the general commutator estimate
`TauCeti.UnitAddTorus.eLpNorm_sub_smul_le_of_mFourierCoeff_eq` bounds the commutator by `K` times
the first moment of `𝓕⁻ ψⱼ`, which is `O(2^{-j})`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97.
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic Besov spaces).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Littlewood–Paley blocks live on `Lᵖ` for the product of the Haar probability
-- measures on the circle factors, given by this scope; use it here so that the blocks are those of
-- the periodic Besov spaces.
open scoped TauCeti.UnitAddTorus.Haar

/-- **The commutator of a periodic Littlewood–Paley block with a Lipschitz function gains one
derivative.** There is `C`, depending only on `φ`, with the following property. Let `1 ≤ p ≤ ∞`,
let `a : 𝕋ᵈ → ℂ` have a `K`-Lipschitz lift to `ℝᵈ`, and let `g` be integrable on the torus. Then

`‖Δⱼ (a g) - a Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p`.

Compared with the uniform bound `‖Δⱼ g‖_p ≤ C ‖g‖_p`, the commutator gains the factor `2^{-j}`,
one derivative at the frequency scale `2^j` of the block. The bound involves only the Lipschitz
constant of `a`, not its size. -/
theorem exists_eLpNorm_littlewoodPaleyBlockLp_mul_sub_mul_le
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {a : UnitAddTorus d → ℂ} {K : ℝ≥0},
      LipschitzWith K (fun x ↦ a (proj x)) → ∀ {g : UnitAddTorus d → ℂ}, Integrable g →
        eLpNorm (fun x ↦ littlewoodPaleyBlockLp φ p j (mFourierCoeff fun y ↦ a y * g y) x -
            a x * littlewoodPaleyBlockLp φ p j (mFourierCoeff g) x) p volume ≤
          C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 1
  simp only [pow_one] at hC
  refine ⟨C, fun {p} hp j a K ha g hg ↦ ?_⟩
  -- The kernel `κ = 𝓕⁻ ψⱼ` of `Δⱼ` is a Schwartz function on `ℝᵈ` with `𝓕 κ = ψⱼ`.
  set κ : 𝓢(EuclideanSpace ℝ d, ℂ) := 𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)
  have hκ : (κ : EuclideanSpace ℝ d → ℂ) =
      𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) := by
    rw [SchwartzMap.fourierInv_coe, φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  have hκ' (ξ : EuclideanSpace ℝ d) :
      𝓕 (κ : EuclideanSpace ℝ d → ℂ) ξ = φ.inhomogeneousLittlewoodPaley j ξ := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq,
      φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  have hblock (c : (d → ℤ) → ℂ) : Integrable (littlewoodPaleyBlockLp φ p j c) :=
    (Lp.memLp _).integrable hp.out
  -- The general estimate is stated for the global volume on the torus, which is this one.
  have h := eLpNorm_sub_smul_le_of_mFourierCoeff_eq (F := ℂ) (p := p) ha κ.integrable
    (g := g) (u := littlewoodPaleyBlockLp φ p j (mFourierCoeff g))
    (w := littlewoodPaleyBlockLp φ p j (mFourierCoeff fun y ↦ a y * g y))
    (by rwa [volume_eq_pi_haarAddCircle]) (by rw [volume_eq_pi_haarAddCircle]; exact hblock _)
    (by rw [volume_eq_pi_haarAddCircle]; exact hblock _) (fun n ↦ by simp [hκ'])
    (fun n ↦ by simp [hκ']) hp.out
  rw [volume_eq_pi_haarAddCircle] at h
  refine h.trans ?_
  -- The first moment of the kernel of `Δⱼ` is at most `2^{-j} C`.
  have hmoment : ∫⁻ y, ‖y‖ₑ * ‖κ y‖ₑ ≤ ENNReal.ofReal ((2 ^ j)⁻¹ * C) := by
    have hint : Integrable (fun y ↦ ‖y‖ * ‖κ y‖) volume := by
      simpa only [pow_one] using κ.integrable_pow_mul volume 1
    refine Eq.trans_le ?_ (ENNReal.ofReal_le_ofReal (hC j))
    rw [← hκ, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ by positivity)]
    simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  calc K * (∫⁻ y, ‖y‖ₑ * ‖κ y‖ₑ) * eLpNorm g p volume
      ≤ K * ENNReal.ofReal ((2 ^ j)⁻¹ * C) * eLpNorm g p volume := by gcongr
    _ = C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
        ring

end TauCeti.UnitAddTorus
