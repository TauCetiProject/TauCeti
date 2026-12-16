/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}` of a PSS plane

The Floer operator of a PSS plane is realized on the Sobolev space `W^{1,p}(ℂ, V)` of the metric
`ρ |dw|²` for the cylindrical weight `ρ(w) = (1 + |w|²)⁻¹`
(`TauCeti.Floer.PSSPlane.cylindricalWeight`), the closure of the orthonormal jets of the compactly
supported test sections (`TauCeti.ConformalSobolev.W1p V univ ρ p`). The gluing theorem for a Floer
cylinder glued to the end of a Floer plane describes the solutions `w_R + ξ` near the pre-glued
plane `w_R` through elements `ξ` of this space (`TauCeti.Floer.PSSPlane.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`). To apply
it to an actual solution `w`, the difference `w - w_R`, which is not compactly supported, must be
shown to be such an element. This file proves that every `C²` map with an `Lᵖ` orthonormal jet is
one, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion` does for the pair of
pants.

* **The end cutoffs have bounded gradient in the metric.** The end cutoff
  `β_T = TauCeti.Floer.PSSPlane.endCutoff T` is the radial cutoff `ψ(e^{-4πT} |w|² - 1)`. Its
  derivative vanishes where `|w|² ≤ e^{4πT}`, and `|w| ‖dβ_T‖` is bounded uniformly in `T`
  (`TauCeti.Floer.PSSPlane.exists_endCutoff_bound`). For `T ≥ 0` the derivative is therefore
  supported where `|w| ≥ 1`, on which `ρ^(-1/2) = √(1 + |w|²) ≤ √2 |w|`. So `ρ^(-1/2) ‖dβ_T‖` is
  bounded on the plane uniformly in `T ≥ 0`
  (`TauCeti.Floer.PSSPlane.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le`).
* **Membership.** The cutoffs `1 - β_{n+1}` are compactly supported, equal to `1` on the discs
  `|w|² < e^{4π(n+1)}`, which exhaust the plane, and have gradients bounded in the metric. So for
  `1 ≤ p < ∞` every `C²` map `ξ` with orthonormal jet in `Lᵖ(ℂ, ρ ds dt)` has the class of that jet
  in `W^{1,p}(ℂ, V)` (`TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`, from
  `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).
* **Small elements.** Consequently, if `C²` maps `f k` have orthonormal jets whose `Lᵖ` norms tend
  to zero, then for every `r > 0` their jets are eventually elements of `W^{1,p}(ℂ, V)` of norm at
  most `r` (`TauCeti.Floer.PSSPlane.eventually_exists_ae_eq_orthonormalJet_and_norm_le`), the form
  of the hypothesis `‖ξ‖ ≤ r` of the gluing theorem.

## Main results

* `TauCeti.Floer.PSSPlane.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le`:
  the end cutoffs have gradients bounded uniformly in the cylindrical metric.
* `TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`: a `C²` map with an `Lᵖ` orthonormal jet
  lies in `W^{1,p}` of the plane.
* `TauCeti.Floer.PSSPlane.eventually_exists_ae_eq_orthonormalJet_and_norm_le`: maps whose
  orthonormal jets tend to zero in `Lᵖ` are eventually small in `W^{1,p}`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends, and Chapter 10, on the surjectivity of gluing.
-/

public section

open MeasureTheory Set Filter Topology Real TauCeti.ConformalSobolev
open scoped ENNReal NNReal Real

namespace TauCeti.Floer.PSSPlane

/-- Where the argument `e^{-4πT} |w|² - 1` of the end cutoff at the height `T` is negative, the
end cutoff vanishes near the point. -/
private theorem endCutoff_eventuallyEq_zero {T : ℝ} {z : ℝ × ℝ}
    (hz : -1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < 0) :
    endCutoff T =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hc : Continuous fun z : ℝ × ℝ ↦
      -1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with z' hz'
  rw [endCutoff_apply]
  exact smoothTransition.zero_of_nonpos hz'.le

/-- **The end cutoffs have bounded gradient in the cylindrical metric.** There is a constant `B`
such that for every height `T ≥ 0` the derivative of the end cutoff `β_T`, measured in the
cylindrical metric `ρ |dw|²` of the plane, is at most `B` at every point: `ρ^(-1/2) ‖dβ_T‖ ≤ B`.
The derivative vanishes where `|w|² ≤ e^{4πT}`, and beyond it `ρ^(-1/2) ≤ √2 |w|` while
`|w| ‖dβ_T‖` is bounded uniformly in `T`. -/
theorem exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ z : ℝ × ℝ,
      (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (endCutoff T) z‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound
  refine ⟨2 * B, fun T hT z ↦ ?_⟩
  set w := Complex.equivRealProdCLM.symm z
  by_cases ha : -1 + Real.exp (-(4 * π * T)) * ‖w‖ ^ 2 ≤ 0
  · -- Below the height `T` the cutoff is constant near `z`.
    have hf : endCutoff T = (fun x : ℂ ↦ smoothTransition
        (-1 + Real.exp (-(4 * π * T)) * ‖x - 0‖ ^ 2)) ∘
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := by
      funext z'
      simp only [Function.comp_apply, sub_zero, ContinuousLinearEquiv.coe_coe, endCutoff_apply]
    rw [hf, smoothTransition.fderiv_add_mul_norm_sub_sq_comp_eq_zero _
      (Or.inl (by simpa only [sub_zero, ContinuousLinearEquiv.coe_coe] using ha)), norm_zero,
      mul_zero]
    positivity
  -- Beyond it `|w|² > e^{4πT} ≥ 1`, so `ρ^(-1/2) = √(1 + |w|²) ≤ √2 |w| ≤ 2 |w|`.
  have hw1 : 1 < ‖w‖ ^ 2 := by
    have h1 : 1 < Real.exp (-(4 * π * T)) * ‖w‖ ^ 2 := by linarith
    have h2 : Real.exp (-(4 * π * T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    nlinarith [h1, h2, sq_nonneg ‖w‖]
  have hw0 : w ≠ 0 := fun h ↦ by norm_num [h] at hw1
  have hρ : (√(cylindricalWeight z))⁻¹ ≤ 2 * ‖w‖ := by
    rw [cylindricalWeight_apply, Real.sqrt_inv, inv_inv]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ‖w‖]
  calc (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (endCutoff T) z‖
      ≤ 2 * ‖w‖ * ‖fderiv ℝ (endCutoff T) z‖ := by gcongr
    _ = 2 * (‖w‖ * ‖fderiv ℝ (endCutoff T) z‖) := by ring
    _ ≤ 2 * B := by gcongr; exact (hB T z hw0).2.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}` of the plane.** For `1 ≤ p < ∞`, if a map
`ξ` is `C²` on the plane and its orthonormal jet `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the
cylindrical weight `ρ` of the plane lies in `Lᵖ(ℂ, ρ ds dt)`, then the class of that jet lies in
`W^{1,p}(ℂ, V)`, although `ξ` need not be compactly supported. -/
theorem toLp_orthonormalJet_mem_W1p (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p (areaMeasure univ cylindricalWeight)) :
    hj.toLp (orthonormalJet cylindricalWeight ξ) ∈ W1p V univ cylindricalWeight p := by
  obtain ⟨B, hB⟩ := exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_endCutoff_le
  refine toLp_orthonormalJet_mem_W1p_of_exhaustion isWeight_cylindricalWeight hpt
    (χ := fun n : ℕ ↦ fun z ↦ 1 - endCutoff (n + 1) z)
    (fun n ↦ contDiff_const.sub (contDiff_endCutoff _)) (fun n ↦ ?_) (fun n ↦ subset_univ _)
    (fun n z ↦ ⟨sub_nonneg.2 (endCutoff_le_one _ z), sub_le_self _ (endCutoff_nonneg _ z)⟩)
    (fun z _ ↦ ?_) (B := B) (fun n z _ ↦ ?_) hξ.contDiffOn hj
  · -- The cutoff `1 - β_T` vanishes where `|w|² ≥ 2 e^{4πT}`, outside a closed ball.
    set T : ℝ := n + 1
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) √(2 * Real.exp (4 * π * T)))
      fun z hz ↦ ?_
    set w := Complex.equivRealProdCLM.symm z
    have hzw : ‖z‖ ≤ ‖w‖ := norm_prod_le_iff.2
      ⟨by simpa [w] using Complex.abs_re_le_norm w, by simpa [w] using Complex.abs_im_le_norm w⟩
    have hr : √(2 * Real.exp (4 * π * T)) < ‖w‖ :=
      (lt_of_not_ge fun h ↦ hz (mem_closedBall_zero_iff.2 h)).trans_le hzw
    have h2 : 2 * Real.exp (4 * π * T) ≤ ‖w‖ ^ 2 :=
      (Real.sqrt_lt' (hr.trans_le' (Real.sqrt_nonneg _))).1 hr |>.le
    have harg : 1 ≤ -1 + Real.exp (-(4 * π * T)) * ‖w‖ ^ 2 := by
      have he : Real.exp (-(4 * π * T)) * Real.exp (4 * π * T) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(4 * π * T))]
    rw [endCutoff_apply, smoothTransition.one_of_one_le harg, sub_self]
  · -- The cutoffs are `1` near `z` as soon as `|w|² < e^{4π(n+1)}`.
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (‖Complex.equivRealProdCLM.symm z‖ ^ 2)] with n hn
    have hlt : ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < Real.exp (4 * π * (n + 1)) :=
      hn.trans ((lt_add_one _).trans_le ((Real.add_one_le_exp _).trans' (by
        rw [add_le_add_iff_right]) |>.trans (Real.exp_le_exp.2 (by
          nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) n]))))
    have harg : -1 + Real.exp (-(4 * π * (n + 1))) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < 0 := by
      have he : Real.exp (-(4 * π * (n + 1))) * Real.exp (4 * π * (n + 1)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-(4 * π * (n + 1)))]
    filter_upwards [endCutoff_eventuallyEq_zero harg] with z' hz'
    rw [hz', sub_zero]
  · -- `d(1 - β_T) = -dβ_T`.
    have hd : fderiv ℝ (fun z ↦ 1 - endCutoff (n + 1) z) z = -fderiv ℝ (endCutoff (n + 1)) z := by
      rw [fderiv_const_sub]
    rw [hd, norm_neg]
    exact hB _ (by positivity) z

/-- **Maps whose orthonormal jets tend to zero in `Lᵖ` are eventually small in `W^{1,p}`.** Let
`f k` be `C²` maps on the plane whose orthonormal jets for the cylindrical weight eventually lie in
`Lᵖ(ℂ, ρ ds dt)`, `1 ≤ p < ∞`, with `Lᵖ` norms tending to zero. Then for every `r > 0`, eventually
the class of the orthonormal jet of `f k` is an element of `W^{1,p}(ℂ, V)`
(`TauCeti.Floer.PSSPlane.toLp_orthonormalJet_mem_W1p`) of norm at most `r`. -/
theorem eventually_exists_ae_eq_orthonormalJet_and_norm_le {ι : Type*} {l : Filter ι}
    (hpt : p ≠ ∞) {f : ι → ℝ × ℝ → V} (hf : ∀ k, ContDiff ℝ 2 (f k))
    (hj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (f k)) p
      (areaMeasure univ cylindricalWeight))
    (htend : Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (f k)) p
      (areaMeasure univ cylindricalWeight)) l (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ x : W1p V univ cylindricalWeight p,
      (x : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) =ᵐ[
        areaMeasure univ cylindricalWeight] orthonormalJet cylindricalWeight (f k) ∧ ‖x‖ ≤ r := by
  filter_upwards [hj, htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hr))] with k hk hkr
  refine ⟨⟨hk.toLp _, toLp_orthonormalJet_mem_W1p hpt (hf k) hk⟩, hk.coeFn_toLp, ?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hr.le hkr.le

end TauCeti.Floer.PSSPlane
