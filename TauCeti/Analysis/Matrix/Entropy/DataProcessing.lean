/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.Isometry
import TauCeti.Analysis.Matrix.Entropy.Regularization
import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.LinearAlgebra.Matrix.Trace.Stinespring
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Instances.Matrix

/-!
# The data processing inequality for the relative entropy

The relative entropy of positive semidefinite matrices does not increase under a quantum channel.
A channel is given here by finitely many Kraus matrices `K j`, possibly rectangular, with
`∑ j, (K j)ᴴ * K j = 1`; it acts as `X ↦ ∑ j, K j * X * (K j)ᴴ`. All statements hold in `EReal`
and include pairs that violate the support condition.

The partial trace over the second factor is treated first: monotonicity for positive definite
matrices extends to positive semidefinite ones by regularizing both arguments. The general case
follows by writing the channel as an isometric conjugation followed by a partial trace
(`Matrix.partialTraceRight_rowStack_mul_mul_conjTranspose`).

The channel is written as an explicit sum; `Matrix.krausTraceDual_apply` identifies this sum with
the linear map `Matrix.krausTraceDual K`.

## Main results

* `Matrix.PosSemidef.relativeEntropy_partialTraceRight_le`: monotonicity of the relative entropy
  under the partial trace.
* `Matrix.PosSemidef.relativeEntropy_sum_mul_mul_conjTranspose_le`: the data processing inequality
  for channels in Kraus form.
* `Matrix.PosSemidef.relativeEntropy_diagonal_diag_le`: passing to the diagonals of `ρ` and `σ`, the
  measurement in the standard basis, does not increase the relative entropy.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorem 5.35 (p. 280).
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Monotonicity of the relative entropy under the partial trace for a positive semidefinite `ρ` and
a positive definite `σ`. -/
private theorem PosSemidef.relativeEntropy_partialTraceRight_le_of_posDef
    {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim ρ σ, relativeEntropy_self, relativeEntropy_self]
  have hpd {t : ℝ} (ht : 0 < t) : (ρ + t • 1).PosDef :=
    PosDef.posSemidef_add hρ (PosDef.one.smul ht)
  -- Both sides are continuous in `ρ`, so regularize `ρ`.
  have hlim : Tendsto (fun t : ℝ ↦ ρ + t • 1) (𝓝[>] 0)
      (𝓝[{A : Matrix (m × n) (m × n) ℂ | A.IsHermitian}] ρ) := by
    exact tendsto_nhdsWithin_iff.2
      ⟨TauCeti.tendsto_add_smul_nhdsWithin_zero (Set.Ioi (0 : ℝ)) ρ 1,
        eventually_mem_nhdsWithin.mono fun t ht ↦ (hpd ht).1⟩
  have htr : Tendsto (fun A : Matrix (m × n) (m × n) ℂ ↦ A.partialTraceRight)
      (𝓝[{A | A.IsHermitian}] ρ) (𝓝[{A | A.IsHermitian}] ρ.partialTraceRight) :=
    continuous_id.matrix_partialTraceRight.continuousWithinAt.tendsto_nhdsWithin fun A hA ↦
      (partialTraceRight_conjTranspose A).symm.trans (congrArg Matrix.partialTraceRight hA)
  exact le_of_tendsto_of_tendsto
    ((hσ.partialTraceRight.continuousOn_relativeEntropy_left _
      hρ.partialTraceRight.1).tendsto.comp (htr.comp hlim))
    ((hσ.continuousOn_relativeEntropy_left _ hρ.1).tendsto.comp hlim)
    (eventually_mem_nhdsWithin.mono fun t ht ↦ (hpd ht).relativeEntropy_partialTraceRight_le hσ)

/-- **Monotonicity of the relative entropy under the partial trace.** For positive semidefinite
complex matrices `ρ` and `σ` on a bipartite system indexed by `m × n`, tracing out the second
factor does not increase the relative entropy: `D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`, where either side
may be `⊤`. -/
theorem PosSemidef.relativeEntropy_partialTraceRight_le {ρ σ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ.partialTraceRight σ.partialTraceRight ≤ relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim ρ σ, relativeEntropy_self, relativeEntropy_self]
  -- The partial trace of the regularized reference is again a regularization.
  have hreg (t : ℝ) : (σ + t • 1).partialTraceRight =
      σ.partialTraceRight + (t * Fintype.card n) • 1 := by
    rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_one, mul_smul,
      Nat.cast_smul_eq_nsmul ℂ, Nat.cast_smul_eq_nsmul ℝ]
  have hcard : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hscale : Tendsto (fun t : ℝ ↦ t * Fintype.card n) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using Filter.TendstoNhdsWithinIoi.mul_const hcard (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  refine le_of_tendsto ((hρ.partialTraceRight.tendsto_relativeEntropy_add_smul_one
    hσ.partialTraceRight).comp hscale) (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  rw [Function.comp_apply, ← hreg]
  exact (hρ.relativeEntropy_partialTraceRight_le_of_posDef
    (PosDef.posSemidef_add hσ (PosDef.one.smul (Set.mem_Ioi.1 ht)))).trans
      (hρ.relativeEntropy_add_smul_one_le hσ (le_of_lt ht))

/-- **The data processing inequality for the relative entropy.** For finitely many complex matrices
`K j` with `∑ j, (K j)ᴴ * K j = 1` and positive semidefinite `ρ` and `σ`, the channel
`X ↦ ∑ j, K j * X * (K j)ᴴ` does not increase the relative entropy. Either side may be `⊤`. -/
theorem PosSemidef.relativeEntropy_sum_mul_mul_conjTranspose_le {J : Type*} [Fintype J]
    {K : J → Matrix m n ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    relativeEntropy (∑ j, K j * ρ * (K j)ᴴ) (∑ j, K j * σ * (K j)ᴴ) ≤ relativeEntropy ρ σ := by
  classical
  rw [← partialTraceRight_rowStack_mul_mul_conjTranspose,
    ← partialTraceRight_rowStack_mul_mul_conjTranspose,
    ← relativeEntropy_mul_mul_conjTranspose
      ((conjTranspose_rowStack_mul_rowStack K K).trans hK) ρ σ]
  exact (hρ.mul_mul_conjTranspose_same _).relativeEntropy_partialTraceRight_le
    (hσ.mul_mul_conjTranspose_same _)

/-- **Measurement in the standard basis does not increase the relative entropy.** For positive
semidefinite complex matrices `ρ` and `σ`, the relative entropy of the diagonal parts of `ρ` and
`σ` is at most that of `ρ` and `σ`. Either side may be `⊤`. -/
theorem PosSemidef.relativeEntropy_diagonal_diag_le {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    relativeEntropy (diagonal ρ.diag) (diagonal σ.diag) ≤ relativeEntropy ρ σ := by
  have hdiag (τ : Matrix n n ℂ) :
      ∑ j, single j j 1 * τ * (single j j 1)ᴴ = diagonal τ.diag := by
    simp only [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
    exact sum_single_eq_diagonal τ.diag
  rw [← hdiag ρ, ← hdiag σ]
  exact hρ.relativeEntropy_sum_mul_mul_conjTranspose_le
    (by simp [conjTranspose_single, sum_single_one]) hσ

end Matrix
