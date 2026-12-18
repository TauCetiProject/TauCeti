/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Hölder's inequality and its norming form for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finitely many scalars, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` is bounded by `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely the unit ball of `PiLp q` norms `PiLp p`: every `x` is
paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`). Both
statements include the endpoint exponents `1` and `∞`.

These are the finite forms of the isometric duality between sequence spaces. The proofs
transfer to `lp` along `lpPiLpₗᵢ`: the bound uses Mathlib's `lp.dualPairing`, and the norming
statement combines the Hahn–Banach theorem with the bound
`ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` on the coordinates of a functional
on `lp`.
-/

public section

noncomputable section

open scoped ENNReal

namespace PiLp

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]

/-- **Hölder's inequality** for finite sums of scalars, at Hölder conjugate exponents `p` and
`q`, including `p = 1` and `p = ∞`. -/
theorem norm_sum_mul_le (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    ‖∑ i, x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hmul : ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let P := lp.dualPairing (𝕜 := 𝕜) p q (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜)
    (fun _ ↦ hmul)
  have hP : ‖P‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using lp.norm_dualPairing (𝕜 := 𝕜) (p := p) (q := q)
      (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (fun _ ↦ hmul)
  have hsum : P (Equiv.lpPiLp.symm x) (Equiv.lpPiLp.symm y) = ∑ i, x i * y i := by
    simp [P, lp.dualPairing_apply, tsum_fintype, coe_equiv_lpPiLp_symm]
  have hx : ‖Equiv.lpPiLp.symm x‖ = ‖x‖ := by
    rw [← equiv_lpPiLp_norm, Equiv.apply_symm_apply]
  have hy : ‖Equiv.lpPiLp.symm y‖ = ‖y‖ := by
    rw [← equiv_lpPiLp_norm, Equiv.apply_symm_apply]
  rw [← hsum, ← hx, ← hy]
  calc ‖P (Equiv.lpPiLp.symm x) (Equiv.lpPiLp.symm y)‖
      ≤ ‖P‖ * ‖Equiv.lpPiLp.symm x‖ * ‖Equiv.lpPiLp.symm y‖ := P.le_opNorm₂ _ _
    _ ≤ 1 * ‖Equiv.lpPiLp.symm x‖ * ‖Equiv.lpPiLp.symm y‖ := by gcongr
    _ = _ := by rw [one_mul]

/-- The unit ball of `PiLp q` norms `PiLp p` for Hölder conjugate exponents `p` and `q`:
every `x` is paired to its norm by some `y` of norm at most one. -/
theorem exists_sum_mul_eq_norm (x : PiLp p fun _ : ι ↦ 𝕜) :
    ∃ y : PiLp q (fun _ : ι ↦ 𝕜), ‖y‖ ≤ 1 ∧ ∑ i, x i * y i = (‖x‖ : 𝕜) := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  let e := (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)).toLinearIsometry.toContinuousLinearMap
  let f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := g.comp e
  let y : PiLp q (fun _ : ι ↦ 𝕜) := WithLp.toLp q fun i ↦ g (single p i 1)
  refine ⟨y, ?_, ?_⟩
  · have hf : ‖f‖ ≤ 1 := by
      have he : ‖e‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
      calc ‖f‖ ≤ ‖g‖ * ‖e‖ := g.opNorm_comp_le e
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have hfy (i : ι) : (Equiv.lpPiLp.symm y) i = f (lp.single p i 1) := by
      have hsingle : e (lp.single p i 1) = single p i 1 := by
        rw [← lpPiLpₗᵢ_symm_single (𝕜 := 𝕜)]
        exact (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).apply_symm_apply _
      simp only [f, ContinuousLinearMap.comp_apply, hsingle, coe_equiv_lpPiLp_symm, y]
    have hy := equiv_lpPiLp_norm (Equiv.lpPiLp.symm y)
    rw [Equiv.apply_symm_apply] at hy
    rw [hy]
    exact (ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single f _ hfy).trans hf
  · rw [← hgx]
    conv_rhs => rw [← univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : single p i (x i) = x i • single (β := fun _ : ι ↦ 𝕜) p i 1 := by
      rw [← single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, smul_eq_mul, PiLp.toLp_apply]

end PiLp
