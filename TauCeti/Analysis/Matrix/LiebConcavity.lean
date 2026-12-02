/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Joint convexity of the relative entropy and Lieb's concavity theorem

This file proves **Lieb's concavity theorem** in the exponential form used for matrix
concentration inequalities: for a Hermitian matrix `H`, the map
`A ↦ Tr exp (H + log A)` is concave on the positive definite complex matrices. Through Jensen's
inequality it bounds the expected trace exponential of a sum of independent random Hermitian
matrices by the trace exponential of the sum of their matrix cumulant generating functions,
which is the input of the matrix Bernstein and Chernoff inequalities.

We follow Tropp's derivation from the joint convexity of the relative entropy
`D(ρ ‖ σ) = Tr (ρ (log ρ - log σ))`.

* **Joint convexity.** The block-diagonal matrices `blockDiagonal ρ` and `blockDiagonal σ` on
  `m × ι` have relative entropy `∑ᵢ D(ρᵢ ‖ σᵢ)`, and their partial traces over `ι` are `∑ᵢ ρᵢ` and
  `∑ᵢ σᵢ`. Monotonicity of the relative entropy under the partial trace therefore gives joint
  subadditivity, `D(∑ᵢ ρᵢ ‖ ∑ᵢ σᵢ) ≤ ∑ᵢ D(ρᵢ ‖ σᵢ)`, and with the homogeneity
  `D(c • ρ ‖ c • σ) = c D(ρ ‖ σ)` joint convexity, for positive definite arguments.
* **The variational formula.** For Hermitian `L` and positive semidefinite `Y`, Klein's inequality
  `Tr Y - Tr Z ≤ D(Y ‖ Z)` at `Z = exp L`, whose logarithm is `L`, reads
  `Tr (Y L) + S(Y) + Tr Y ≤ Tr exp L`, with equality at `Y = exp L`; here
  `S(Y) = -Tr (Y log Y)` is the von Neumann entropy. So `Tr exp L` is the maximum of the
  left side over the positive semidefinite `Y`.
* **Lieb's theorem.** At `L = H + log A`, `Tr (Y L) + S(Y) = Tr (Y H) - D(Y ‖ A)`, so
  `Tr exp (H + log A) = max_Y (Tr (Y H) + Tr Y - D(Y ‖ A))`. The function maximized is jointly
  concave in `(Y, A)` by the joint convexity of `D`, and a partial maximum of a jointly concave
  function is concave.

## Main results

* `Matrix.PosDef.relativeEntropy_sum_le`: joint subadditivity
  `D(∑ᵢ ρᵢ ‖ ∑ᵢ σᵢ) ≤ ∑ᵢ D(ρᵢ ‖ σᵢ)` for positive definite `ρᵢ` and `σᵢ`.
* `Matrix.PosDef.relativeEntropy_smul_add_smul_le`: joint convexity
  `D(a ρ₁ + b ρ₂ ‖ a σ₁ + b σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)` for `a, b ≥ 0` and positive definite
  arguments.
* `Matrix.PosSemidef.re_trace_mul_add_vonNeumannEntropy_add_re_trace_le` and
  `Matrix.IsHermitian.isGreatest_re_trace_exp`: the variational formula
  `Tr exp L = max_{Y ≥ 0} (Tr (Y L) + S(Y) + Tr Y)`.
* `Matrix.IsHermitian.concaveOn_re_trace_exp_add_cfc_log`: **Lieb's concavity theorem**,
  `A ↦ Tr exp (H + log A)` is concave on the positive definite matrices.

## References

* E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*, Advances in
  Mathematics **11** (1973), 267–288, Theorem 6.
* J. A. Tropp, *From joint convexity of quantum relative entropy to a concavity theorem of Lieb*,
  Proceedings of the American Mathematical Society **140** (2012), 1757–1760.
* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Foundations of
  Computational Mathematics **12** (2012), 389–434, Theorem 3.2.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

section JointConvexity

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Joint subadditivity of the relative entropy.** For positive definite complex matrices `ρᵢ`
and `σᵢ`, `D(∑ᵢ ρᵢ ‖ ∑ᵢ σᵢ) ≤ ∑ᵢ D(ρᵢ ‖ σᵢ)`. -/
theorem PosDef.relativeEntropy_sum_le {ι : Type*} [Fintype ι] {ρ σ : ι → Matrix m m ℂ}
    (hρ : ∀ i, (ρ i).PosDef) (hσ : ∀ i, (σ i).PosDef) :
    relativeEntropy (∑ i, ρ i) (∑ i, σ i) ≤ ∑ i, relativeEntropy (ρ i) (σ i) := by
  classical
  rw [← relativeEntropy_blockDiagonal (fun i ↦ (hρ i).1) hσ, ← partialTraceRight_blockDiagonal ρ,
    ← partialTraceRight_blockDiagonal σ]
  exact (posDef_blockDiagonal_iff.2 hρ).relativeEntropy_partialTraceRight_le
    (posDef_blockDiagonal_iff.2 hσ)

/-- **Joint convexity of the relative entropy.** For positive definite complex matrices `ρ₁`,
`ρ₂`, `σ₁`, `σ₂` and `a, b ≥ 0`,
`D(a • ρ₁ + b • ρ₂ ‖ a • σ₁ + b • σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)`. -/
theorem PosDef.relativeEntropy_smul_add_smul_le {ρ₁ ρ₂ σ₁ σ₂ : Matrix m m ℂ} (hρ₁ : ρ₁.PosDef)
    (hρ₂ : ρ₂.PosDef) (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relativeEntropy (a • ρ₁ + b • ρ₂) (a • σ₁ + b • σ₂) ≤
      a * relativeEntropy ρ₁ σ₁ + b * relativeEntropy ρ₂ σ₂ := by
  rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
  · simp
  · simp [hρ₂.1.relativeEntropy_smul_smul hσ₂ hb]
  · simp [hρ₁.1.relativeEntropy_smul_smul hσ₁ ha]
  · simpa [Fin.sum_univ_two, hρ₁.1.relativeEntropy_smul_smul hσ₁ ha,
      hρ₂.1.relativeEntropy_smul_smul hσ₂ hb] using
      relativeEntropy_sum_le (ρ := ![a • ρ₁, b • ρ₂]) (σ := ![a • σ₁, b • σ₂])
        (Fin.forall_fin_two.2 ⟨hρ₁.smul ha, hρ₂.smul hb⟩)
        (Fin.forall_fin_two.2 ⟨hσ₁.smul ha, hσ₂.smul hb⟩)

end JointConvexity

section Variational

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The variational inequality for the trace exponential.** For a positive semidefinite `Y` and
a Hermitian `L`, `Tr (Y L) + S(Y) + Tr Y ≤ Tr exp L`, where `S` is the von Neumann entropy. -/
theorem PosSemidef.re_trace_mul_add_vonNeumannEntropy_add_re_trace_le {Y L : Matrix n n 𝕜}
    (hY : Y.PosSemidef) (hL : L.IsHermitian) :
    RCLike.re (Y * L).trace + Y.vonNeumannEntropy + RCLike.re Y.trace ≤
      RCLike.re (NormedSpace.exp L).trace := by
  have hZ := hL.posDef_exp
  have hK := hY.re_trace_sub_trace_le_relativeEntropy hZ.posSemidef
  rw [hY.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (by
    rw [LinearMap.ker_eq_bot.mpr hZ.mulVec_injective]; exact bot_le), hL.cfc_log_exp,
    EReal.coe_le_coe_iff, map_sub] at hK
  linarith

/-- **The variational formula for the trace exponential.** For a Hermitian `L`, `Tr exp L` is
the maximum of `Tr (Y L) + S(Y) + Tr Y` over the positive semidefinite `Y`, attained at
`Y = exp L`. -/
theorem IsHermitian.isGreatest_re_trace_exp {L : Matrix n n 𝕜} (hL : L.IsHermitian) :
    IsGreatest ((fun Y ↦ RCLike.re (Y * L).trace + Y.vonNeumannEntropy + RCLike.re Y.trace) ''
      {Y | Y.PosSemidef}) (RCLike.re (NormedSpace.exp L).trace) := by
  refine ⟨⟨NormedSpace.exp L, hL.posDef_exp.posSemidef, ?_⟩, ?_⟩
  · dsimp only
    rw [hL.posDef_exp.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, hL.cfc_log_exp]
    ring
  · rintro _ ⟨Y, hY, rfl⟩
    exact hY.re_trace_mul_add_vonNeumannEntropy_add_re_trace_le hL

end Variational

section Lieb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lieb's concavity theorem.** For a Hermitian complex matrix `H`, the map
`A ↦ Tr exp (H + log A)` is concave on the positive definite matrices. -/
theorem IsHermitian.concaveOn_re_trace_exp_add_cfc_log {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      fun A ↦ RCLike.re (NormedSpace.exp (H + cfc Real.log A)).trace := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hA : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hlog (A : Matrix n n ℂ) : (H + cfc Real.log A).IsHermitian :=
    hH.add (cfc_predicate Real.log A).isHermitian
  have hker {A : Matrix n n ℂ} (hA : A.PosDef) (Y : Matrix n n ℂ) :
      LinearMap.ker A.mulVecLin ≤ LinearMap.ker Y.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hA.mulVec_injective]
    exact bot_le
  -- The maximizers `Zᵢ = exp (H + log Aᵢ)` of the variational formula at `A₁` and `A₂`.
  dsimp only
  set Z₁ := NormedSpace.exp (H + cfc Real.log A₁)
  set Z₂ := NormedSpace.exp (H + cfc Real.log A₂)
  have hZ₁ : Z₁.PosDef := (hlog A₁).posDef_exp
  have hZ₂ : Z₂.PosDef := (hlog A₂).posDef_exp
  have hS₁ : Z₁.vonNeumannEntropy = -RCLike.re (Z₁ * (H + cfc Real.log A₁)).trace := by
    rw [hZ₁.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, (hlog A₁).cfc_log_exp]
  have hS₂ : Z₂.vonNeumannEntropy = -RCLike.re (Z₂ * (H + cfc Real.log A₂)).trace := by
    rw [hZ₂.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, (hlog A₂).cfc_log_exp]
  -- Joint convexity of `D` at `Y = a Z₁ + b Z₂` and `A = a A₁ + b A₂`, where
  -- `D(Zᵢ ‖ Aᵢ) = Tr (Zᵢ H)`.
  have hY : (a • Z₁ + b • Z₂).PosSemidef :=
    (hZ₁.posSemidef.smul ha).add (hZ₂.posSemidef.smul hb)
  have hJ := PosDef.relativeEntropy_smul_add_smul_le hZ₁ hZ₂ hA₁ hA₂ ha hb
  rw [hY.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker hA _),
    hZ₁.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker hA₁ _),
    hZ₂.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hker hA₂ _), ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, hS₁, hS₂] at hJ
  -- The variational inequality at `L = H + log A`, evaluated at `Y = a Z₁ + b Z₂`.
  have hV := hY.re_trace_mul_add_vonNeumannEntropy_add_re_trace_le (hlog (a • A₁ + b • A₂))
  simp only [mul_add, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add,
    RCLike.smul_re] at hV hJ
  simp only [smul_eq_mul]
  linarith

end Lieb

end Matrix
