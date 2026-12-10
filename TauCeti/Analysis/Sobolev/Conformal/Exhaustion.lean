/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of an exhausted domain

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, the conformal factor of the metric
`ρ (ds² + dt²)`. The Sobolev space `W^{1,p}_0(U, V)` of the metric
(`TauCeti.ConformalSobolev.W1p`) is the closure, in `Lᵖ(U, ρ ds dt)`, of the orthonormal jets
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the compactly supported `C²` test sections. A map that is
`C²` on `U` with an `Lᵖ` orthonormal jet need not be compactly supported in `U`, so it is not a test
section; this file shows that it nevertheless lies in `W^{1,p}_0(U, V)` whenever `U` is exhausted
by cutoffs of bounded gradient in the metric, as surfaces with cylindrical ends are.

Suppose `χ n` are `C²` cutoffs with values in `[0, 1]`, compactly supported in `U`, each equal to
`1` near every point of `U` for all large `n`, whose gradients in the metric are bounded uniformly:
`ρ^(-1/2) ‖dχ_n‖ ≤ B` on `U`. Then for `1 ≤ p < ∞` and every map `ξ` that is `C²` on `U` with
orthonormal jet in `Lᵖ(U, ρ ds dt)`, the class of that jet lies in `W^{1,p}_0(U, V)`
(`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).

The proof cuts `ξ` off: each `χ_n ξ` is a test section, and its orthonormal jet differs from that
of `ξ` by `(χ_n - 1)` times the jet of `ξ` plus the terms `ρ^(-1/2) ∂χ_n ξ`, which are at most
`B ‖ξ‖`.
So the jets of the `χ_n ξ` are dominated by `(1 + B)` times the norm of the jet of `ξ`, and at
every point of `U` they eventually agree with it. By dominated convergence they converge to it in
`Lᵖ`, and `W^{1,p}_0(U, V)` is closed. This is the conformal counterpart of
`TauCeti.CylinderSobolev.toLp_jet_mem_W1p` on the cylinder, where the cutoffs depend on `s` alone.

## Main results

* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`: on a domain exhausted by
  cutoffs of bounded gradient in the metric, every `C²` map with an `Lᵖ` orthonormal jet lies in
  `W^{1,p}_0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At a point of `U`, the orthonormal jet of `χ ξ` differs from that of `ξ` by at most
`(1 + B)` times the norm of the jet of `ξ`, when `0 ≤ χ ≤ 1` and `ρ^(-1/2) ‖dχ‖ ≤ B` there. -/
private theorem norm_orthonormalJet_smul_sub_le {χ : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hχd : DifferentiableAt ℝ χ z) (hξd : DifferentiableAt ℝ ξ z) (hχ01 : χ z ∈ Icc (0 : ℝ) 1)
    {B : ℝ} (hB : (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ ≤ B) :
    ‖orthonormalJet ρ (fun w ↦ χ w • ξ w) z - orthonormalJet ρ ξ z‖ ≤
      (1 + B) * ‖orthonormalJet ρ ξ z‖ := by
  set a := (√(ρ z))⁻¹
  have ha : 0 ≤ a := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hfd : fderiv ℝ (fun w ↦ χ w • ξ w) z =
      χ z • fderiv ℝ ξ z + (fderiv ℝ χ z).smulRight (ξ z) := fderiv_smul hχd hξd
  have hsplit : orthonormalJet ρ (fun w ↦ χ w • ξ w) z - orthonormalJet ρ ξ z =
      (χ z - 1) • orthonormalJet ρ ξ z +
        ((0 : V), (a * fderiv ℝ χ z (1, 0)) • ξ z, (a * fderiv ℝ χ z (0, 1)) • ξ z) := by
    simp only [orthonormalJet_apply, hfd, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_add,
      sub_smul, one_smul, smul_smul, mul_comm a, a]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp only <;> abel
  have hdir (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) : ‖(a * fderiv ℝ χ z e) • ξ z‖ ≤ B * ‖ξ z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (((fderiv ℝ χ z).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)) ha).trans
        hB) (norm_nonneg _)
  have hξz := norm_le_norm_orthonormalJet ρ ξ z
  have hB0 : 0 ≤ B := (mul_nonneg ha (norm_nonneg _)).trans hB
  rw [hsplit]
  calc ‖(χ z - 1) • orthonormalJet ρ ξ z +
        ((0 : V), (a * fderiv ℝ χ z (1, 0)) • ξ z, (a * fderiv ℝ χ z (0, 1)) • ξ z)‖ ≤
        1 * ‖orthonormalJet ρ ξ z‖ + B * ‖ξ z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [abs_le]
          constructor <;> linarith [hχ01.1, hχ01.2]
        · simp only [Prod.norm_def, norm_zero]
          exact max_le (mul_nonneg hB0 (norm_nonneg _))
            (max_le (hdir (1, 0) (by simp)) (hdir (0, 1) (by simp)))
    _ ≤ (1 + B) * ‖orthonormalJet ρ ξ z‖ := by
        nlinarith [mul_le_mul_of_nonneg_left hξz hB0]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of an exhausted domain.** Let `ρ` be a
weight on the open set `U` and `χ n` cutoffs of class `C²` with values in `[0, 1]`, compactly
supported in `U`, each equal to `1` near every point of `U` for all large `n`, with gradients in
the metric bounded uniformly: `ρ^(-1/2) ‖dχ_n‖ ≤ B` on `U`. For `1 ≤ p < ∞`, if a map `ξ` is `C²` on
`U` and its orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in `Lᵖ(U, ρ ds dt)`, then the
class of that jet lies in `W^{1,p}_0(U, V)`, although `ξ` need not be compactly supported in `U`. -/
theorem toLp_orthonormalJet_mem_W1p_of_exhaustion (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {χ : ℕ → ℝ × ℝ → ℝ} (hχ : ∀ n, ContDiff ℝ 2 (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχU : ∀ n, tsupport (χ n) ⊆ U) (hχ01 : ∀ n z, χ n z ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ z ∈ U, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 z] fun _ ↦ 1) {B : ℝ}
    (hχB : ∀ n, ∀ z ∈ U, (√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖ ≤ B) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ U) (hj : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ)) :
    hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ p := by
  have hmem (n : ℕ) : (fun z ↦ χ n z • ξ z) ∈ testSection V U :=
    smul_mem_testSection_of_contDiffOn hρ.isOpen (hχ n) (hχc n) (hχU n) hξ
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop)
    (f := fun n : ℕ ↦ jetLp p hρ ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n ↦ jetLp_mem_W1p p hρ _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have hB0 : 0 ≤ 1 + max B 0 := by positivity
  -- The jets of the cut-off maps are dominated by `(1 + B)` times the norm of the jet of `ξ`.
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
    (Eventually.of_forall fun n ↦ (memLp_orthonormalJet hρ (hmem n) p).aestronglyMeasurable)
    (hj.norm.const_mul (1 + max B 0)) (Eventually.of_forall fun n ↦ ?_) ?_).congr fun n ↦
      eLpNorm_congr_ae (((coeFn_jetLp p hρ ⟨_, hmem n⟩).sub hj.coeFn_toLp).symm)
  · filter_upwards [hU] with z hz
    rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (mul_nonneg hB0 (norm_nonneg _))]
    exact norm_orthonormalJet_smul_sub_le ((hχ n).differentiable (by norm_num) z)
      ((hξ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt (by norm_num)) (hχ01 n z)
      ((hχB n z hz).trans (le_max_left _ _))
  -- At every point of `U` the cut-off maps eventually agree with `ξ` nearby.
  · filter_upwards [hU] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ1 z hz] with n hn
    have h : (fun w ↦ χ n w • ξ w) =ᶠ[𝓝 z] ξ := by
      filter_upwards [hn] with w hw
      rw [hw, one_smul]
    simp only [orthonormalJet_apply, h.fderiv_eq, h.eq_of_nhds]

end TauCeti.ConformalSobolev
