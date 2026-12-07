/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# The Gibbs variational principle

For a Hermitian matrix `H` (a Hamiltonian, up to the sign convention `H ↦ -βH`) the *partition
function* is `Z = Tr e^H` and the *Gibbs state* is the density matrix `σ = e^H / Z`. Its logarithm
is `log σ = H - log Z`, so the relative entropy of a matrix `ρ` with respect to `σ` is affine in
`H`:
`D(ρ ‖ e^H / Z) = -S(ρ) - Tr (ρ H) + log Z · Tr ρ`.
Klein's inequality `0 ≤ D(ρ ‖ σ)` for density matrices then gives the **Gibbs variational
principle**: for every density matrix `ρ`,
`Tr (ρ H) + S(ρ) ≤ log Tr e^H`,
and at `ρ = σ` the relative entropy vanishes, so the Gibbs state attains the bound. In the language
of statistical mechanics, the Gibbs state minimises the free energy `Tr (ρ (-H)) - S(ρ)` and the
minimum is `-log Z`.

Evaluating the variational principle for `H + P` at the Gibbs state of `H` gives the
**Peierls–Bogoliubov inequality**
`Tr (e^H P) / Tr e^H ≤ log Tr e^(H + P) - log Tr e^H`,
a lower bound for the change of the free energy under a perturbation `P` by the expectation of `P`
in the unperturbed Gibbs state.

The exponential is the continuous functional calculus `cfc Real.exp`; on an empty index type every
trace is `0` and both inequalities read `0 ≤ 0`.

## Main results

* `Matrix.IsHermitian.relativeEntropy_smul_cfc_exp`: for `c > 0`,
  `D(ρ ‖ c • e^H) = -S(ρ) - Tr (ρ H) - log c · Tr ρ`.
* `Matrix.PosSemidef.re_trace_mul_add_vonNeumannEntropy_le`: the Gibbs variational principle
  `Tr (ρ H) + S(ρ) ≤ log Tr e^H` for a density matrix `ρ`.
* `Matrix.IsHermitian.re_trace_mul_add_vonNeumannEntropy_inv_smul_cfc_exp`: the Gibbs state
  attains the bound, `Tr (σ H) + S(σ) = log Tr e^H` for `σ = e^H / Tr e^H`.
* `Matrix.IsHermitian.peierls_bogoliubov`: the Peierls–Bogoliubov inequality.

## References

* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second
  edition, Springer (1997), Proposition 6.2.22 (pp. 268–269, the variational principle, with `H`
  there replaced by `-H`) and p. 278 (the Peierls–Bogoliubov inequality).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {H ρ : Matrix n n 𝕜}

/-- The relative entropy with respect to a positive multiple of the exponential of a Hermitian
matrix: `D(ρ ‖ c • e^H) = -S(ρ) - Tr (ρ H) - log c · Tr ρ` for Hermitian `ρ` and `c > 0`. -/
theorem IsHermitian.relativeEntropy_smul_cfc_exp (hρ : ρ.IsHermitian) (hH : H.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    relativeEntropy ρ (c • cfc Real.exp H) =
      ((-ρ.vonNeumannEntropy - RCLike.re (ρ * H).trace - Real.log c * RCLike.re ρ.trace : ℝ) :
        EReal) := by
  rw [hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub
    ((hH.posDef_cfc_exp.smul hc).ker_mulVecLin_le ρ), hH.posDef_cfc_exp.cfc_log_smul hc,
    hH.cfc_log_cfc_exp, mul_add, mul_smul_comm, mul_one, trace_add, trace_smul, map_add,
    RCLike.smul_re]
  congr 1
  ring

/-- **The Gibbs variational principle.** For a Hermitian `H` and a density matrix `ρ`,
`Tr (ρ H) + S(ρ) ≤ log Tr e^H`. -/
theorem PosSemidef.re_trace_mul_add_vonNeumannEntropy_le (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hH : H.IsHermitian) :
    RCLike.re (ρ * H).trace + ρ.vonNeumannEntropy ≤
      Real.log (RCLike.re (cfc Real.exp H).trace) := by
  have : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp [trace] at htr
  set Z := RCLike.re (cfc Real.exp H).trace
  have hZ : 0 < Z := (RCLike.pos_iff.1 hH.posDef_cfc_exp.trace_pos).1
  -- Klein's inequality against the Gibbs state `Z⁻¹ • e^H`, whose trace is `1`.
  have hklein := hρ.re_trace_sub_trace_le_relativeEntropy (hH.posDef_cfc_exp.smul
    (inv_pos.2 hZ)).posSemidef
  rw [hρ.1.relativeEntropy_smul_cfc_exp hH (inv_pos.2 hZ), EReal.coe_le_coe_iff, trace_smul,
    map_sub, RCLike.smul_re, htr, RCLike.one_re, inv_mul_cancel₀ hZ.ne', Real.log_inv] at hklein
  linarith

/-- **The Gibbs state attains the variational bound.** For a Hermitian `H` and the Gibbs state
`σ = e^H / Tr e^H`, `Tr (σ H) + S(σ) = log Tr e^H`. -/
theorem IsHermitian.re_trace_mul_add_vonNeumannEntropy_inv_smul_cfc_exp (hH : H.IsHermitian) :
    RCLike.re (((RCLike.re (cfc Real.exp H).trace)⁻¹ • cfc Real.exp H) * H).trace +
        ((RCLike.re (cfc Real.exp H).trace)⁻¹ • cfc Real.exp H).vonNeumannEntropy =
      Real.log (RCLike.re (cfc Real.exp H).trace) := by
  set Z := RCLike.re (cfc Real.exp H).trace
  cases isEmpty_or_nonempty n
  · simp [Z, trace]
  have hZ : 0 < Z := (RCLike.pos_iff.1 hH.posDef_cfc_exp.trace_pos).1
  -- The relative entropy of the Gibbs state with respect to itself vanishes.
  have h := (hH.posDef_cfc_exp.smul (inv_pos.2 hZ)).1.relativeEntropy_smul_cfc_exp hH
    (inv_pos.2 hZ)
  rw [relativeEntropy_self, ← EReal.coe_zero, EReal.coe_eq_coe_iff, trace_smul, RCLike.smul_re,
    inv_mul_cancel₀ hZ.ne', Real.log_inv] at h
  linarith

/-- **The Peierls–Bogoliubov inequality.** For Hermitian `H` and `P`,
`Tr (e^H P) / Tr e^H ≤ log Tr e^(H + P) - log Tr e^H`. -/
theorem IsHermitian.peierls_bogoliubov (hH : H.IsHermitian) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) :
    RCLike.re (cfc Real.exp H * P).trace / RCLike.re (cfc Real.exp H).trace ≤
      Real.log (RCLike.re (cfc Real.exp (H + P)).trace) -
        Real.log (RCLike.re (cfc Real.exp H).trace) := by
  have heq := hH.re_trace_mul_add_vonNeumannEntropy_inv_smul_cfc_exp
  set Z := RCLike.re (cfc Real.exp H).trace
  cases isEmpty_or_nonempty n
  · simp [Z, trace]
  have hZ : 0 < Z := (RCLike.pos_iff.1 hH.posDef_cfc_exp.trace_pos).1
  -- The variational principle for `H + P`, evaluated at the Gibbs state `σ` of `H`.
  have hσ : (Z⁻¹ • cfc Real.exp H).PosSemidef := (hH.posDef_cfc_exp.smul (inv_pos.2 hZ)).posSemidef
  have hσtr : (Z⁻¹ • cfc Real.exp H).trace = 1 := by
    have hZ' : (cfc Real.exp H).trace = (Z : 𝕜) := by simp [Z, hH.trace_cfc]
    rw [trace_smul, hZ', RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hZ.ne',
      RCLike.ofReal_one]
  have h := hσ.re_trace_mul_add_vonNeumannEntropy_le hσtr (hH.add hP)
  rw [mul_add, trace_add, map_add] at h
  simp only [smul_mul_assoc, trace_smul, RCLike.smul_re] at h heq
  rw [div_eq_inv_mul]
  linarith

end Matrix
