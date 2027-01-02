/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus

/-!
# The commutator of a periodic Littlewood–Paley block with a Lipschitz function

Let `Δⱼ` be the periodic Littlewood–Paley blocks on the torus `𝕋ᵈ = UnitAddTorus d`
(`TauCeti.UnitAddTorus.littlewoodPaleyBlockLp`), and let `a : 𝕋ᵈ → ℂ` be a function whose lift to
`ℝᵈ` is `K`-Lipschitz. This file proves that the commutator of `Δⱼ` with multiplication by `a`
gains one derivative: for `1 ≤ p ≤ ∞`,

`‖Δⱼ (a g) - a Δⱼ g‖_p ≤ C 2^{-j} K ‖g‖_p`

(`TauCeti.UnitAddTorus.exists_eLpNorm_littlewoodPaleyBlockLp_mul_sub_mul_le`). This is the periodic
form of `TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le` on `ℝᵈ`.

It is the case of the partition built from `φ` in the estimate
`TauCeti.UnitAddTorus.exists_eLpNorm_dyadicBlockLp_mul_sub_mul_le` for the blocks of an arbitrary
smooth dyadic family.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97.
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic Besov spaces).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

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
  simpa only [dyadicBlockLp_inhomogeneousLittlewoodPaley] using
    exists_eLpNorm_dyadicBlockLp_mul_sub_mul_le
      φ.isDyadicPartition_inhomogeneousLittlewoodPaley.toIsDyadicFamily

end TauCeti.UnitAddTorus
