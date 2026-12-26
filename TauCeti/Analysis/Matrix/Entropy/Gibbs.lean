/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.LiebConcavity
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Gibbs variational principle

For a Hermitian matrix `H` (a Hamiltonian, up to the sign convention `H ↦ -βH`) the *partition
function* is `Z = Tr e^H` and the *Gibbs state* is the density matrix `σ = e^H / Z`. The
variational formula `Tr (Y H) + S(Y) + Tr Y ≤ Tr e^H` for positive semidefinite `Y`
(`Matrix.PosSemidef.re_trace_mul_add_vonNeumannEntropy_add_re_trace_le`, a consequence of Klein's
inequality), applied to `Y = Z ρ`, gives the **Gibbs variational principle**: for every density
matrix `ρ`,
`Tr (ρ H) + S(ρ) ≤ log Tr e^H`,
and since `S(e^H) = -Tr (e^H H)` the Gibbs state attains the bound; it is the only density matrix
that does. In the language of statistical mechanics, the Gibbs state is the unique minimiser of
the free energy `Tr (ρ (-H)) - S(ρ)` and the minimum is `-log Z`.

Evaluating the variational principle for `H + P` at the Gibbs state of `H` gives the
**Peierls–Bogoliubov inequality**
`Tr (e^H P) / Tr e^H ≤ log Tr e^(H + P) - log Tr e^H`,
a lower bound for the change of `log Tr e^H` (equivalently, an upper bound for the change of the
free energy `-log Z`) under a perturbation `P` by the expectation of `P` in the unperturbed Gibbs
state.

The exponential is the power series `NormedSpace.exp`; on an empty index type every trace is `0`
and both inequalities read `0 ≤ 0`.

## Main results

* `Matrix.IsHermitian.posSemidef_inv_smul_exp`, `Matrix.IsHermitian.trace_inv_smul_exp`: the
  Gibbs state `e^H / Tr e^H` is a density matrix.
* `Matrix.PosSemidef.re_trace_mul_add_vonNeumannEntropy_le`: the Gibbs variational principle
  `Tr (ρ H) + S(ρ) ≤ log Tr e^H` for a density matrix `ρ`.
* `Matrix.PosSemidef.re_trace_mul_add_vonNeumannEntropy_eq_iff`: equality holds only at the Gibbs
  state.
* `Matrix.IsHermitian.re_trace_mul_add_vonNeumannEntropy_inv_smul_exp`: the Gibbs state attains
  the bound, `Tr (σ H) + S(σ) = log Tr e^H` for `σ = e^H / Tr e^H`.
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

/-- The Gibbs state `e^H / Tr e^H` of a Hermitian matrix `H` is positive semidefinite. -/
theorem IsHermitian.posSemidef_inv_smul_exp (hH : H.IsHermitian) :
    ((RCLike.re (NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H).PosSemidef :=
  hH.posDef_exp.posSemidef.smul
    (inv_nonneg.2 (RCLike.nonneg_iff.1 hH.posDef_exp.posSemidef.trace_nonneg).1)

/-- The Gibbs state `e^H / Tr e^H` of a Hermitian matrix `H` has trace one. -/
theorem IsHermitian.trace_inv_smul_exp [Nonempty n] (hH : H.IsHermitian) :
    ((RCLike.re (NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H).trace = 1 := by
  obtain ⟨Z, hZ, hZtr⟩ := RCLike.pos_iff_exists_ofReal.1 hH.trace_exp_pos
  rw [trace_smul, ← hZtr, RCLike.ofReal_re, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hZ.ne', RCLike.ofReal_one]

/-- The variational functional of the trace exponential at a multiple `c • ρ` of a Hermitian
matrix of trace one, in terms of the functional of the Gibbs variational principle at `ρ`. -/
private theorem IsHermitian.re_trace_smul_mul_add_vonNeumannEntropy_add_re_trace
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) (c : ℝ) :
    RCLike.re (c • ρ * H).trace + (c • ρ).vonNeumannEntropy + RCLike.re (c • ρ).trace =
      c * (RCLike.re (ρ * H).trace + ρ.vonNeumannEntropy - Real.log c) + c := by
  rw [hρ.vonNeumannEntropy_smul, smul_mul_assoc, trace_smul, trace_smul, RCLike.smul_re,
    RCLike.smul_re, htr, RCLike.one_re, Real.negMulLog]
  ring

/-- **The Gibbs variational principle.** For a Hermitian `H` and a density matrix `ρ`,
`Tr (ρ H) + S(ρ) ≤ log Tr e^H`. -/
theorem PosSemidef.re_trace_mul_add_vonNeumannEntropy_le (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hH : H.IsHermitian) :
    RCLike.re (ρ * H).trace + ρ.vonNeumannEntropy ≤
      Real.log (RCLike.re (NormedSpace.exp H).trace) := by
  cases isEmpty_or_nonempty n
  · simp [trace] at htr
  have hZ : 0 < RCLike.re (NormedSpace.exp H).trace := (RCLike.pos_iff.1 hH.trace_exp_pos).1
  -- The variational formula for the trace exponential at `Y = Z • ρ`, where `Z = Tr e^H`.
  have h := (hρ.smul hZ.le).re_trace_mul_add_vonNeumannEntropy_add_re_trace_le hH
  rw [hρ.1.re_trace_smul_mul_add_vonNeumannEntropy_add_re_trace htr, add_le_iff_nonpos_left] at h
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h hZ)

/-- **The equality case of the Gibbs variational principle.** For a Hermitian `H`, the Gibbs state
`e^H / Tr e^H` is the only density matrix `ρ` with `Tr (ρ H) + S(ρ) = log Tr e^H`. -/
theorem PosSemidef.re_trace_mul_add_vonNeumannEntropy_eq_iff (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hH : H.IsHermitian) :
    RCLike.re (ρ * H).trace + ρ.vonNeumannEntropy =
        Real.log (RCLike.re (NormedSpace.exp H).trace) ↔
      ρ = (RCLike.re (NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H := by
  cases isEmpty_or_nonempty n
  · simp [trace] at htr
  have hZ : 0 < RCLike.re (NormedSpace.exp H).trace := (RCLike.pos_iff.1 hH.trace_exp_pos).1
  rw [eq_inv_smul_iff₀ hZ.ne',
    ← (hρ.smul hZ.le).re_trace_mul_add_vonNeumannEntropy_add_re_trace_eq_iff hH,
    hρ.1.re_trace_smul_mul_add_vonNeumannEntropy_add_re_trace htr, add_eq_right, mul_eq_zero,
    or_iff_right hZ.ne', sub_eq_zero]

/-- **The Gibbs state attains the variational bound.** For a Hermitian `H` and the Gibbs state
`σ = e^H / Tr e^H`, `Tr (σ H) + S(σ) = log Tr e^H`. -/
theorem IsHermitian.re_trace_mul_add_vonNeumannEntropy_inv_smul_exp (hH : H.IsHermitian) :
    RCLike.re (((RCLike.re (NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H) * H).trace +
        ((RCLike.re (NormedSpace.exp H).trace)⁻¹ • NormedSpace.exp H).vonNeumannEntropy =
      Real.log (RCLike.re (NormedSpace.exp H).trace) := by
  cases isEmpty_or_nonempty n
  · simp [trace]
  have hZ : 0 < RCLike.re (NormedSpace.exp H).trace := (RCLike.pos_iff.1 hH.trace_exp_pos).1
  rw [hH.posDef_exp.1.vonNeumannEntropy_smul, hH.vonNeumannEntropy_exp, smul_mul_assoc,
    trace_smul, RCLike.smul_re, Real.negMulLog, Real.log_inv]
  field_simp
  ring

/-- **The Peierls–Bogoliubov inequality.** For Hermitian `H` and `P`,
`Tr (e^H P) / Tr e^H ≤ log Tr e^(H + P) - log Tr e^H`. -/
theorem IsHermitian.peierls_bogoliubov (hH : H.IsHermitian) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) :
    RCLike.re (NormedSpace.exp H * P).trace / RCLike.re (NormedSpace.exp H).trace ≤
      Real.log (RCLike.re (NormedSpace.exp (H + P)).trace) -
        Real.log (RCLike.re (NormedSpace.exp H).trace) := by
  cases isEmpty_or_nonempty n
  · simp [trace]
  -- The variational principle for `H + P`, evaluated at the Gibbs state of `H`.
  have h := hH.posSemidef_inv_smul_exp.re_trace_mul_add_vonNeumannEntropy_le
    hH.trace_inv_smul_exp (hH.add hP)
  have heq := hH.re_trace_mul_add_vonNeumannEntropy_inv_smul_exp
  rw [mul_add, trace_add, map_add] at h
  simp only [smul_mul_assoc, trace_smul, RCLike.smul_re] at h heq
  rw [div_eq_inv_mul]
  linarith

end Matrix
