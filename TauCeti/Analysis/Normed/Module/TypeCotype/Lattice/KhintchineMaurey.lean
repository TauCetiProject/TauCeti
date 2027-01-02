/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Lattice.Complex
public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Khintchine
import TauCeti.Analysis.Normed.Order.Lattice.Basic

/-!
# Khintchine–Maurey estimates for complex Banach lattices

In a complex Banach lattice of cotype `q` with constant `C`, the mean norm of a real sign
sum is bounded by `5 √q C` times the norm of the lattice square sum of the moduli. Together
with `TauCeti.LatticeComplexification.norm_le_bestSignConstant_mul_rademacherMoment_one`,
this identifies the mean norm up to constants with a deterministic square function.

The upper bound holds for every positive moment up to `2q`. For an arbitrary moment
`r > q`, the more precise estimate retains the Lorentz embedding constant and the optimal
universal sign moment multiplier. The cotype constant may be taken for uniform phases
even though the sum uses real signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.2.15, pp. 87–88 (real case).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

/-- The numerical factors in the Khintchine–Maurey inequality at the moment `2q`, for `q ≥ 1`. The
factor `q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q)`, which multiplies the cotype `q` constant
in the `2q`-concavity bound of a Banach lattice, times the moment multiplier of real signs from `2`
to `2q` is at most `5 √q`. The cotype constant itself is not included. -/
theorem TauCeti.rpow_mul_lorentzEmbeddingConstant_mul_bestSignConstant_le {q : ℝ} (hq : 1 ≤ q) :
    q ^ (1 / q) * lorentzEmbeddingConstant q (2 * q) * bestSignConstant (2 * q) 2 ≤ 5 * √q := by
  have hk : (bestSignConstant (2 * q) 2 : ℝ) ≤ √(2 * q) := by
    refine (bestSignConstant_le_sqrt one_lt_two (by linarith : 2 ≤ 2 * q)).trans ?_
    apply Real.sqrt_le_sqrt
    norm_num
  have hnum : 3 * √(2 * q) ≤ 5 * √q := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
    gcongr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul (rpow_mul_lorentzEmbeddingConstant_le_three hq le_rfl) hk
    (by positivity) (by norm_num)).trans hnum

namespace TauCeti.LatticeComplexification

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [IsOrderedModule ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Fintype ι] [DecidableEq ι]
  (L : LatticeComplexification E Z) {x : ι → Z} {y : E}
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q r : ℝ} {C : ℝ≥0}

/-- For each `r > q`, the `r`-th Rademacher moment is bounded by the norm of the lattice
square sum times the product of the `r`-concavity bound from cotype and the universal
sign moment multiplier from two to `r`. -/
theorem rademacherMoment_le_mul_of_cot_le (hy : LatticePower 2 (fun i ↦ L.modulus (x i)) y)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hqr : q < r)
    (hC : TypeCotype.cot Z ν (.ofReal q) (.ofReal q) ≤ C) :
    rademacherMoment r x ≤ q ^ (1 / q) * C * lorentzEmbeddingConstant q r *
      (bestSignConstant r 2 : ℝ) * ‖y‖ := by
  have hr := hq.trans_lt hqr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  -- Normalize the sign sums so the counting norm in the concavity estimate is a moment.
  let c := (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r))
  have hc : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (by unfold c; positivity)
  let S (ε : ι → ℤˣ) := ∑ i, ε i • x i
  obtain ⟨z, hz, -⟩ := existsUnique_latticePower (.ofReal r)
    (fun ε ↦ L.modulus ((c : ℂ) • S ε))
  have h := L.norm_toLp_le_of_cot_le hz hν hq hqr hC
  rw [← Pi.smul_def, WithLp.toLp_smul, norm_smul, hc] at h
  simp only [L.modulus_smul, hc] at hz
  have hzy := (L.latticePower_khintchine hr.le hy hz).2
  have hnorm := norm_le_norm_of_le_of_nonneg hzy hz.nonneg
  rw [norm_smul_of_nonneg (by positivity)] at hnorm
  have hL := lorentzEmbeddingConstant_pos (zero_lt_one.trans_le hq) hqr hr
  rw [rademacherMoment_eq_mul_norm_toLp (zero_lt_one.trans hr), mul_assoc _ _ ‖y‖]
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

/-- **Upper Khintchine–Maurey inequality for complex Banach lattices.** For cotype `q`
with respect to any probability law on the closed unit disc, in particular uniform phases,
the real sign sum has mean norm at most `5 √q C` times the norm of the lattice square sum.
The same bound holds at every moment `0 < p ≤ 2q`. -/
theorem rademacherMoment_le_five_mul_sqrt_mul_of_cot_le
    (hy : LatticePower 2 (fun i ↦ L.modulus (x i)) y)
    (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (hq : 1 ≤ q) (hp : 0 < p) (hpq : p ≤ 2 * q)
    (hC : TypeCotype.cot Z ν (.ofReal q) (.ofReal q) ≤ C) :
    rademacherMoment p x ≤ 5 * Real.sqrt q * C * ‖y‖ := by
  have hq₀ := zero_lt_one.trans_le hq
  refine (rademacherMoment_mono_exponent hp hpq x).trans
    ((L.rademacherMoment_le_mul_of_cot_le hy hν hq (lt_two_mul_self hq₀) hC).trans ?_)
  rw [mul_right_comm _ (C : ℝ), mul_right_comm _ (C : ℝ)]
  gcongr ?_ * (C : ℝ) * ‖y‖
  exact rpow_mul_lorentzEmbeddingConstant_mul_bestSignConstant_le hq

end TauCeti.LatticeComplexification
