/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Joint convexity of the relative entropy

The relative entropy `D(ρ ‖ σ)` of positive semidefinite complex matrices is jointly subadditive
and jointly convex in the pair `(ρ, σ)`. The statements hold in `EReal` and include pairs that
violate the support condition, for which `D(ρ ‖ σ) = ⊤`.

The partial trace over `ι` of the block-diagonal matrices `blockDiagonal ρ` and `blockDiagonal σ`
on `n × ι` are `∑ᵢ ρᵢ` and `∑ᵢ σᵢ`, and the relative entropy of the pair of block-diagonal matrices
is `∑ᵢ D(ρᵢ ‖ σᵢ)`. So joint subadditivity is a case of the monotonicity of the relative entropy
under the partial trace. With the homogeneity `D(c • ρ ‖ c • σ) = c D(ρ ‖ σ)` for `c ≥ 0` it gives
joint convexity.

## Main results

* `Matrix.relativeEntropy_sum_le`: joint subadditivity, `D(∑ᵢ ρᵢ ‖ ∑ᵢ σᵢ) ≤ ∑ᵢ D(ρᵢ ‖ σᵢ)`.
* `Matrix.PosSemidef.relativeEntropy_smul_add_smul_le`:
  `D(a ρ₁ + b ρ₂ ‖ a σ₁ + b σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)` for `a, b ≥ 0`.
* `Matrix.PosSemidef.relativeEntropy_jointly_convex`: joint convexity with weights
  `1 - t` and `t`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorem 5.32 and Corollary 5.33 (p. 279).
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Joint subadditivity of the relative entropy.** For positive semidefinite complex matrices
`ρᵢ` and `σᵢ`, `D(∑ᵢ ρᵢ ‖ ∑ᵢ σᵢ) ≤ ∑ᵢ D(ρᵢ ‖ σᵢ)`. Either side may be `⊤`. -/
theorem relativeEntropy_sum_le {ι : Type*} [Fintype ι] {ρ σ : ι → Matrix n n ℂ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hσ : ∀ i, (σ i).PosSemidef) :
    relativeEntropy (∑ i, ρ i) (∑ i, σ i) ≤ ∑ i, relativeEntropy (ρ i) (σ i) := by
  classical
  rw [← relativeEntropy_blockDiagonal (fun i ↦ (hρ i).1) fun i ↦ (hσ i).1,
    ← partialTraceRight_blockDiagonal ρ, ← partialTraceRight_blockDiagonal σ]
  exact (posSemidef_blockDiagonal_iff.2 hρ).relativeEntropy_partialTraceRight_le
    (posSemidef_blockDiagonal_iff.2 hσ)

/-- For positive semidefinite complex matrices `ρ₁`, `ρ₂`, `σ₁`, `σ₂` and `a, b ≥ 0`,
`D(a • ρ₁ + b • ρ₂ ‖ a • σ₁ + b • σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)`, with `0 · ⊤ = 0`. The weights
need not sum to `1`. -/
theorem PosSemidef.relativeEntropy_smul_add_smul_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      a * relativeEntropy ρ₁ σ₁ + b * relativeEntropy ρ₂ σ₂ := by
  simpa [Fin.sum_univ_two, hρ₁.1.relativeEntropy_smul_smul hσ₁.1 ha,
    hρ₂.1.relativeEntropy_smul_smul hσ₂.1 hb] using
    relativeEntropy_sum_le (ρ := ![a • ρ₁, b • ρ₂]) (σ := ![a • σ₁, b • σ₂])
      (Fin.forall_fin_two.2 ⟨hρ₁.smul ha, hρ₂.smul hb⟩)
      (Fin.forall_fin_two.2 ⟨hσ₁.smul ha, hσ₂.smul hb⟩)

/-- **Joint convexity of the relative entropy** on pairs of positive semidefinite complex matrices,
in `EReal`, with `0 · ⊤ = 0`. -/
theorem PosSemidef.relativeEntropy_jointly_convex {ρ₀ ρ₁ σ₀ σ₁ : Matrix n n ℂ} (hρ₀ : ρ₀.PosSemidef)
    (hρ₁ : ρ₁.PosSemidef) (hσ₀ : σ₀.PosSemidef) (hσ₁ : σ₁.PosSemidef) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    relativeEntropy ((1 - t) • ρ₀ + t • ρ₁) ((1 - t) • σ₀ + t • σ₁) ≤
      ((1 - t : ℝ) : EReal) * relativeEntropy ρ₀ σ₀ + (t : EReal) * relativeEntropy ρ₁ σ₁ :=
  hρ₀.relativeEntropy_smul_add_smul_le hρ₁ hσ₀ hσ₁ (sub_nonneg.2 ht.2) ht.1

end Matrix
