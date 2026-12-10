/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of an exhausted domain

Let `U` be an open subset of the plane with a conformal weight `ρ`
(`TauCeti.ConformalSobolev.IsWeight`). The Sobolev space `W^{1,p}_0(U, V)` of the metric
`ρ (ds² + dt²)` is the closure of the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the
test sections (`TauCeti.ConformalSobolev.W1p`), which have compact support in `U`. A map that is
`C²` on `U` and whose orthonormal jet lies in `Lᵖ(U, ρ ds dt)` need not have compact support, and
in general the class of its jet need not lie in this closure. It does when `U` is exhausted by
cutoffs whose derivatives are bounded in the metric: `C²` functions `β_n` with compact support in
`U`, with values in `[0, 1]`, with `‖dβ_n‖ ≤ B √ρ` on `U` for a constant `B` independent of `n`,
and equal to `1` near each point of `U` for all large `n`. This is the case of a surface with
cylindrical ends in its cylindrical metric, such as the pair of pants, where the cutoffs truncate
the ends at height `n` and their derivatives are bounded in the cylindrical coordinates.

Then the cut-off maps `β_n ξ` are test sections
(`TauCeti.ConformalSobolev.smul_mem_testSection_of_contDiffOn`). On `U` their orthonormal jets are
the coefficient fields of the cutoffs applied to the orthonormal jet of `ξ`
(`TauCeti.ConformalSobolev.orthonormalJet_smul_eq_cutoffCoeff`), of norm at most `3 max B 1`
(`TauCeti.ConformalSobolev.norm_cutoffCoeff_le`), so they differ from the jet of `ξ` by at most
`1 + 3 max B 1` times its norm. They converge to it at every point of `U`, so by dominated
convergence the jets of the `β_n ξ` converge to the jet of `ξ` in `Lᵖ`, for `1 ≤ p < ∞`, and its
class lies in `W^{1,p}_0(U, V)` (`TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p`). Its
`W^{1,p}` norm is the `Lᵖ` norm of its orthonormal jet. This is the counterpart for a conformal
metric of the statement for the cylinder, `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`.

## Main results

* `TauCeti.ConformalSobolev.smul_mem_testSection_of_contDiffOn`: a `C²` cutoff with compact support
  in `U` times a map that is `C²` on `U` is a test section.
* `TauCeti.ConformalSobolev.orthonormalJet_smul_eq_cutoffCoeff`: the orthonormal jet of a product
  is the coefficient field of the cutoff applied to the orthonormal jet.
* `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p`: on a domain exhausted by cutoffs with
  derivatives bounded in the metric, the class of an `Lᵖ` orthonormal jet of a map that is `C²` on
  the domain lies in `W^{1,p}_0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **Cutting off by a function with compact support gives a test section.** A `C²` function `β`
with compact support in the open set `U`, times a map `ξ` that is `C²` on `U`, is a test section of
`U`. -/
theorem smul_mem_testSection_of_contDiffOn {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} (hU : IsOpen U)
    (hβ : ContDiff ℝ 2 β) (hβc : HasCompactSupport β) (hβU : tsupport β ⊆ U)
    (hξ : ContDiffOn ℝ 2 ξ U) : (fun z ↦ β z • ξ z) ∈ testSection V U :=
  mem_testSection_iff.2 ⟨hξ.contDiff_smul_of_tsupport_subset hU hβ.contDiffOn hβU,
    hβc.smul_right, (tsupport_smul_subset_left _ _).trans hβU⟩

/-- **The orthonormal jet of a product.** Where `ρ > 0`, the orthonormal jet of `β ξ` is the
coefficient field of the cutoff `β` (`TauCeti.ConformalSobolev.cutoffCoeff`) applied to the
orthonormal jet of `ξ`, as for the conformal jet
(`TauCeti.ConformalSobolev.jet_smul_eq_cutoffCoeff`). -/
theorem orthonormalJet_smul_eq_cutoffCoeff {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z) (hξ : DifferentiableAt ℝ ξ z) (hρ : 0 < ρ z) :
    orthonormalJet ρ (fun w ↦ β w • ξ w) z = cutoffCoeff V ρ β z (orthonormalJet ρ ξ z) := by
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hρ, orthonormalJet_eq_inv_sqrt_smul_jet hρ,
    jet_smul_eq_cutoffCoeff hβ hξ hρ, map_smul]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0`.** Let `1 ≤ p < ∞`, and let `U` be
exhausted by cutoffs with derivatives bounded in the metric `ρ (ds² + dt²)`: `C²` functions `β_n`
with compact support in `U`, with values in `[0, 1]`, with `‖dβ_n‖ ≤ B √ρ` on `U`, and equal to `1`
near each point of `U` for all large `n`. If `ξ` is `C²` on `U` and its orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` lies in `Lᵖ(U, ρ ds dt)`, then the class of that jet lies in
`W^{1,p}_0(U, V)`, although `ξ` need not have compact support in `U`. -/
theorem toLp_orthonormalJet_mem_W1p (hρ : IsWeight U ρ) (hpt : p ≠ ∞)
    {β : ℕ → ℝ × ℝ → ℝ} (hβ : ∀ n, ContDiff ℝ 2 (β n)) (hβc : ∀ n, HasCompactSupport (β n))
    (hβU : ∀ n, tsupport (β n) ⊆ U) (hβ01 : ∀ n z, β n z ∈ Icc (0 : ℝ) 1) {B : ℝ}
    (hβB : ∀ n, ∀ z ∈ U, ‖fderiv ℝ (β n) z‖ ≤ B * √(ρ z))
    (hβ1 : ∀ z ∈ U, ∀ᶠ n in atTop, β n =ᶠ[𝓝 z] fun _ ↦ 1)
    {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 2 ξ U)
    (hj : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ)) :
    hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ p := by
  have hmem (n : ℕ) : (fun z ↦ β n z • ξ z) ∈ testSection V U :=
    smul_mem_testSection_of_contDiffOn hρ.isOpen (hβ n) (hβc n) (hβU n) hξ
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine hclosed.mem_of_tendsto (b := atTop) (f := fun n ↦ jetLp p hρ ⟨_, hmem n⟩) ?_
    (Eventually.of_forall fun n ↦ jetLp_mem_W1p p hρ _)
  -- On `U` the cut-off jets are the coefficient fields of the cutoffs applied to the jet of `ξ`,
  -- of norm at most `3 max B 1`, and equal to the jet of `ξ` for all large `n`.
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have hjet (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ U) : orthonormalJet ρ (fun w ↦ β n w • ξ w) z =
      cutoffCoeff V ρ (β n) z (orthonormalJet ρ ξ z) :=
    orthonormalJet_smul_eq_cutoffCoeff ((hβ n).differentiable two_ne_zero z)
      ((hξ.contDiffAt (hρ.isOpen.mem_nhds hz)).differentiableAt two_ne_zero) (hρ.pos z hz)
  -- So the cut-off jets converge to the jet of `ξ` in `Lᵖ`, dominated by `(1 + 3 max B 1) ‖jet ξ‖`.
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
    (Eventually.of_forall fun n ↦ (continuous_orthonormalJet hρ (hmem n)).aestronglyMeasurable)
    (hj.norm.const_mul (1 + 3 * max B 1)) (Eventually.of_forall fun n ↦ hU.mono fun z hz ↦ ?_)
    (hU.mono fun z hz ↦ ?_)).congr fun n ↦
      eLpNorm_congr_ae (((coeFn_jetLp p hρ ⟨_, hmem n⟩).sub hj.coeFn_toLp).symm)
  · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hjet n hz]
    have hC := norm_cutoffCoeff_le (V := V) (β := β n) (z := z) (B := max B 1)
      (abs_le.2 ⟨by linarith [(hβ01 n z).1, le_max_right B 1],
        by linarith [(hβ01 n z).2, le_max_right B 1]⟩)
      ((hβB n z hz).trans (by gcongr; exact le_max_left B 1))
    calc ‖cutoffCoeff V ρ (β n) z (orthonormalJet ρ ξ z) - orthonormalJet ρ ξ z‖
        ≤ ‖cutoffCoeff V ρ (β n) z (orthonormalJet ρ ξ z)‖ + ‖orthonormalJet ρ ξ z‖ :=
          norm_sub_le _ _
      _ ≤ 3 * max B 1 * ‖orthonormalJet ρ ξ z‖ + ‖orthonormalJet ρ ξ z‖ := by
          gcongr
          exact ((cutoffCoeff V ρ (β n) z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      _ = (1 + 3 * max B 1) * ‖orthonormalJet ρ ξ z‖ := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hβ1 z hz] with n hn
    rw [hjet n hz, cutoffCoeff_of_eventuallyEq hn, one_smul, ContinuousLinearMap.id_apply]

end TauCeti.ConformalSobolev
