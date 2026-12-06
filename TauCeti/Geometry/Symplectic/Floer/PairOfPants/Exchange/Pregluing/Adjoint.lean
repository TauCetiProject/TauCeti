/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.SemiFredholm
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching

/-!
# The estimate of the formal adjoint along the input-exchange family pre-glued at its output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation of `K_c`, converging
along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued
at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height
`R - 1` of the recentred end and the translate of `v` beyond `R + 1`. The Newton iteration that
corrects `w_R` to a solution needs a right inverse of the linearized operator along `w_R` whose norm
does not depend on `R`, and for regular `u` and `v` it comes from an injectivity estimate for the
formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant
independent of `R`.

The energy of a covector field `η` is measured as in the semi-Fredholm estimate of the adjoint
along the input-exchange family
(`exists_forall_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_add` in the
namespace `TauCeti.SymplecticForm`): on each input end `p` the `W^{1,2}` energy beyond a height
`T` of `η` read as a `(0, 1)`-form in the positive end chart `φ'_p`
(`TauCeti.Floer.covectorPullback`), on the output end that of `η` read in the shifted recentred
chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)`, and on the truncation `S_T` the `W^{1,2}` energy of `η`. The
adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ`
(`TauCeti.Floer.cylindricalWeight`).

The injectivity estimate along `w_R` is patched together from two pieces, as for the fixed ends of
the pair of pants in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`:

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u` on all of `S`,
  which expresses that `u` is regular;
* **the far part** of the recentred output end, where `w_R` is close to the translate of `v`, from
  the end estimate of
  `eventually_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`
  against the weight `|z - c|²`, which far out is at most `20 ρ⁻¹`
  (`TauCeti.Floer.norm_sub_ofReal_sq_le_mul_inv_cylindricalWeight_of_fst_positiveEndCoord_inf_pos`).

The covector field is cut as `η = f η + (1 - f) η` by a cutoff `f` that is a function of the
longitudinal coordinate of the shifted recentred chart `ψ`, rising from `0` to `1` on a neck
`[a, b]`. The error `D^*(f η) - f D^* η` is the derivative of the cutoff times `η` read in `ψ`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul_sub_of_comp_eq_smoothTransition`). In
`∫ ρ⁻¹ ‖·‖²` one factor of the Jacobian `4π² |z - c|²` of `ψ` is absorbed by the change of
variables along `ψ`, and the other by `ρ⁻¹ ≤ |z|² ≤ 4π² |z - c|²`, so a long neck absorbs the error
(`TauCeti.SymplecticForm.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le`, for any
weight). The energy, its splitting along the cutoff, the absorption at a long neck, the energy of
the far piece and the transfer of the estimate of the near piece from `u` to `w_R` are the ones
for an arbitrary family of end charts in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`
(`TauCeti.SymplecticForm.adjointEnergy`,
`TauCeti.SymplecticForm.adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff`,
`TauCeti.SymplecticForm.adjointEnergy_eq_setIntegral_of_tsupport_subset`,
`TauCeti.SymplecticForm.adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`),
for the family of the positive end charts on the input ends and `ψ` on the output end.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_recentered`: if `w`
  agrees with `u` near the part of `S` up to the height `b + 1` of the output end recentred at `c`,
  `D^*_u` satisfies the injectivity estimate with constant `C₀`, `D^*_w` controls with constant
  `C₁` the energy in the recentred chart of covector fields supported beyond the height `r` of the
  recentred end, and the neck `[a, b]` is long, then `D^*_w` satisfies the injectivity estimate with
  constant `8 (C₀ + C₁)`.
* `eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd`:
  along the input-exchange family, for every large `R`, the injectivity estimates for `D^*_u` and
  `D^*_v` give the injectivity estimate along `w_R` with the constant `8 (C₀ + 1280 π² Cv)`, which
  does not depend on `R`.

The target is a symplectic vector space. The Sobolev completion and the right inverse along `w_R`
are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {c : ℝ}

/-! ### The longitudinal coordinate of the recentred output end -/

/-- Beyond the height `T + 1` of the output end recentred at `c ∈ [0, 1]`, a point lies beyond the
height `T ≥ 0` of the output end. -/
private theorem lt_fst_positiveEndCoord_inf_of_add_one_lt (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {T : ℝ}
    (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : T + 1 < (positiveEndCoord inf (z - (c, 0))).1) :
    T < (positiveEndCoord inf z).1 := by
  have h0 := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0))) (by rw [← fst_positiveEndCoord]; linarith)
  rw [endCenter_inf] at h0
  have h := (lt_fst_positiveEndCoord_inf_iff h0).1 hz
  rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero] at h
  have hcz := norm_sub_le (Complex.equivRealProdCLM.symm z) (c : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at hcz
  have h₁ := two_mul_exp_two_pi_mul_add_one_le T (by linarith)
  have hpos : 2 * Real.exp (2 * Real.pi * T) < ‖Complex.equivRealProdCLM.symm z‖ := by linarith
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 :=
    norm_pos_iff.1 ((by positivity : (0 : ℝ) < 2 * Real.exp (2 * Real.pi * T)).trans hpos)
  exact (lt_fst_positiveEndCoord_inf_iff hz0).2 hpos

/-- Beyond the height `1` of the output end recentred at `c ∈ [0, 1]`, a point lies in `S`, and
beyond the height `0` of the output end. -/
private theorem mem_thricePuncturedSphereReal_and_pos_of_one_lt (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf (z - (c, 0))).1) :
    z ∈ thricePuncturedSphereReal ∧ 0 < (positiveEndCoord inf z).1 := by
  have h := lt_fst_positiveEndCoord_inf_of_add_one_lt hc₀ hc₁ le_rfl (by linarith)
  refine ⟨mem_thricePuncturedSphereReal_of_two_le_norm ?_, h⟩
  have hz0 := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm z) (by rwa [← fst_positiveEndCoord])
  rw [endCenter_inf] at hz0
  have := (lt_fst_positiveEndCoord_inf_iff hz0).1 h
  rw [mul_zero, Real.exp_zero, mul_one] at this
  exact this.le

/-- The longitudinal coordinate of the output end recentred at `c`, read in the shifted recentred
chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)`, is `ζ.1 + 1`. -/
private theorem fst_positiveEndCoord_positiveEndChart_inf_add_add_sub (c : ℝ) (ζ : ℝ × ℝ) :
    (positiveEndCoord inf (positiveEndChart inf (ζ + (1, 0)) + (c, 0) - (c, 0))).1 = ζ.1 + 1 := by
  rw [add_sub_cancel_right, fst_positiveEndCoord_positiveEndChart, Prod.fst_add]

/-! ### The cutoff along the neck -/

/-- The cutoff `ψ((σ - 1 - a) / (b - a))` of the output end recentred at `c`, for the smooth
transition function `ψ` and the longitudinal coordinate `σ` of the recentred end: it is `0` where
`σ - 1 ≤ a` and `1` where `σ - 1 ≥ b`. Read in the shifted recentred chart it is a function of `s`
alone, rising on the neck `[a, b]`. -/
private noncomputable def recenteredCutoff (c a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((positiveEndCoord inf (z - (c, 0))).1 - 1 - a) / (b - a))

private theorem recenteredCutoff_mem_Icc (c a b : ℝ) (z : ℝ × ℝ) :
    recenteredCutoff c a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes near every point below the height `a + 1` of the recentred end, `a ≥ 0`,
including the recentred centre, near which the longitudinal coordinate is at most `0`. -/
private theorem recenteredCutoff_eventuallyEq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ × ℝ} (hz : (positiveEndCoord inf (z - (c, 0))).1 - 1 < a) :
    recenteredCutoff c a b =ᶠ[𝓝 z] 0 := by
  have h0 {w : ℝ × ℝ} (hw : (positiveEndCoord inf (w - (c, 0))).1 - 1 ≤ a) :
      recenteredCutoff c a b w = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · -- Near the recentred centre `c` the coordinate is at most `0`.
    have hn : ‖Complex.equivRealProdCLM.symm z - c‖ < 2 := by
      rw [hzc, sub_self, norm_zero]
      norm_num
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℝ × ℝ ↦
      ‖Complex.equivRealProdCLM.symm w - c‖) continuous_const).mem_nhds hn] with w hw
    have := cappedEndCoord_false_le (c := c) le_rfl (z := w) (by simpa using hw.le)
    rw [cappedEndCoord_false] at this
    exact h0 (by linarith)
  · filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
      (Iio_mem_nhds (by rw [cappedEndCoord_false]; linarith : cappedEndCoord c false z < a + 1))]
      with w hw
    rw [cappedEndCoord_false] at hw
    exact h0 (by linarith)

/-- The cutoff is `1` near every point beyond the height `b + 1` of the recentred end, `b ≥ 0`. -/
private theorem recenteredCutoff_eventuallyEq_one {a b : ℝ} (hb : 0 ≤ b) (hab : a < b)
    {z : ℝ × ℝ} (hz : b < (positiveEndCoord inf (z - (c, 0))).1 - 1) :
    recenteredCutoff c a b =ᶠ[𝓝 z] 1 := by
  have hzc : Complex.equivRealProdCLM.symm z ≠ c := sub_ne_zero.1 (norm_pos_iff.1
    (zero_lt_two.trans (two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub (by linarith))))
  filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
    (Ioi_mem_nhds (by rw [cappedEndCoord_false]; linarith : b + 1 < cappedEndCoord c false z))]
    with w hw
  rw [cappedEndCoord_false] at hw
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem hasFDerivAt_recenteredCutoff (c a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) :
    HasFDerivAt (recenteredCutoff c a b)
      (deriv Real.smoothTransition (((positiveEndCoord inf (z - (c, 0))).1 - 1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (cappedEndCoord c false) z) z := by
  have hs := ((contDiffAt_cappedEndCoord_false (n := 1) hz).differentiableAt
    one_ne_zero).hasFDerivAt
  convert (((hs.sub_const 1).sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [recenteredCutoff, div_eq_mul_inv, cappedEndCoord_false]
  · simp only [div_eq_mul_inv, cappedEndCoord_false]

/-- The cutoff is smooth, for a neck `[a, b]` with `a ≥ 0`. -/
private theorem contDiff_recenteredCutoff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {n : ℕ∞} :
    ContDiff ℝ n (recenteredCutoff c a b) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · have hz := cappedEndCoord_false_le (c := c) le_rfl (z := z) (by simp [hzc])
    rw [cappedEndCoord_false] at hz
    exact contDiffAt_const.congr_of_eventuallyEq
      (recenteredCutoff_eventuallyEq_zero ha hab (by linarith))
  · have hs := contDiffAt_cappedEndCoord_false (n := n) hzc
    rw [funext (cappedEndCoord_false (c := c))] at hs
    exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (((hs.sub contDiffAt_const).sub contDiffAt_const).div_const _)

/-- Off the neck `a < σ - 1 < b` of the recentred end, the cutoff has derivative zero. -/
private theorem fderiv_recenteredCutoff_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ × ℝ} (h : (positiveEndCoord inf (z - (c, 0))).1 - 1 ∉ Ioo a b) :
    fderiv ℝ (recenteredCutoff c a b) z = 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · have hz := cappedEndCoord_false_le (c := c) le_rfl (z := z) (by simp [hzc])
    rw [cappedEndCoord_false] at hz
    rw [(recenteredCutoff_eventuallyEq_zero ha hab (by linarith)).fderiv_eq]
    exact fderiv_const_apply 0
  rw [(hasFDerivAt_recenteredCutoff c a b hzc).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (by linarith)), zero_smul]

/-- The cutoff read in the shifted recentred chart is a function of `s` alone. -/
private theorem recenteredCutoff_comp (c a b : ℝ) :
    recenteredCutoff c a b ∘ (fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  rw [comp_apply, recenteredCutoff, fst_positiveEndCoord_positiveEndChart_inf_add_add_sub,
    add_sub_cancel_right]

/-! ### The error of the cutoff -/

/-- In the shifted recentred chart, beyond `s = 0`, the inverse of the cylindrical weight is at
most the Jacobian `4π² |z - c|²` of the chart: there `|z - c| ≥ 2`, so `ρ⁻¹ ≤ |z|² ≤ 4 |z - c|²`. -/
private theorem inv_cylindricalWeight_le_det_fderiv_positiveEndChart_inf_add_add (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (cylindricalWeight (positiveEndChart inf (ζ + (1, 0)) + (c, 0)))⁻¹ ≤
      (fderiv ℝ (fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) ζ).det := by
  set y := Complex.equivRealProdCLM.symm (positiveEndChart inf (ζ + (1, 0)) + (c, 0)) with hy_def
  have hd : ‖y - c‖ = 2 * Real.exp (2 * Real.pi * (ζ.1 + 1)) :=
    norm_sub_positiveEndChart_inf_add_add c ζ
  have hd2 : 2 ≤ ‖y - c‖ := by
    rw [hd]
    linarith [Real.add_one_le_exp (2 * Real.pi * (ζ.1 + 1)), Real.pi_pos,
      mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ ζ.1 + 1)]
  have hyc := norm_le_insert' y (c : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at hyc
  have hyc' := norm_sub_le y (c : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at hyc'
  have hy : 0 < ‖y‖ := by linarith
  have hρ := inv_norm_sub_endCenter_sq_le_cylindricalWeight inf
    (positiveEndChart inf (ζ + (1, 0)) + (c, 0))
  rw [endCenter_inf, sub_zero] at hρ
  rw [← hy_def] at hρ
  refine (inv_le_of_inv_le₀ (by positivity) hρ).trans ?_
  rw [det_fderiv_positiveEndChart_inf_add_add, ← hy_def]
  have h₂ : ‖y‖ ^ 2 ≤ 4 * ‖y - c‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h₃ : 4 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg ‖y - c‖]

/-- Off the image under the shifted recentred chart `ψ` of the neck `[a, b] × [0, 1)`, the cutoff
has derivative zero, for `a ≥ 0`. -/
private theorem fderiv_recenteredCutoff_eq_zero_of_notMem_image {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∉ (fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (recenteredCutoff c a b) z = 0 := by
  refine fderiv_recenteredCutoff_eq_zero ha hab fun h ↦ ?_
  have hc := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0)))
    (by rw [← fst_positiveEndCoord]; linarith [h.1])
  refine hz ⟨endBandCoord inf (z - (c, 0)) - (1, 0),
    ⟨?_, by simpa using (endBandCoord_mem inf (z - (c, 0))).2⟩, ?_⟩
  · simp only [endBandCoord_apply, Prod.fst_sub, mem_Icc]
    exact ⟨h.1.le, h.2.le⟩
  · simp only [sub_add_cancel, positiveEndChart_endBandCoord inf hc]

/-! ### The energy of the far piece -/

/-- The end charts in which the energy is measured: the positive end charts `φ'_p` on the input
ends, and the shifted recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` on the output end. Each is
smooth and reaches at least as far out on its end as the positive end chart. -/
private theorem contDiff_and_le_fst_positiveEndCoord_update (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (q : Puncture) :
    ContDiff ℝ 2
        ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) q) ∧
      ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord q
        ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) q
          ζ)).1 := by
  rcases eq_or_ne q inf with rfl | hq
  · simp only [update_self]
    exact ⟨contDiff_positiveEndChart_inf_add_add c,
      fun ζ hζ ↦ le_fst_positiveEndCoord_positiveEndChart_inf_add_add hc₀ hc₁ hζ⟩
  · simp only [update_of_ne hq]
    exact ⟨contDiff_positiveEndChart q 2, fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge⟩

omit [FiniteDimensional ℝ V] in
/-- Read in the shifted recentred chart over `(-1, ∞) × [0, 1]`, a covector field has the energy it
has in the recentred chart `φ_c(ζ) = φ'_∞(ζ) + (c, 0)` over `(0, ∞) × [0, 1]`: the two charts differ
by the translation `ζ ↦ ζ + 1`. -/
private theorem setIntegral_sobolevDensity_covectorPullback_positiveEndChart_inf_add_add (c : ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (θ : ℝ × ℝ → V →L[ℝ] ℝ) :
    ∫ ζ in Ioi (-1 : ℝ) ×ˢ Icc (0 : ℝ) 1, sobolevDensity
        (covectorPullback (fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) J w θ) ζ =
      ∫ ζ in Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1, sobolevDensity
        (covectorPullback (fun ζ ↦ positiveEndChart inf ζ + (c, 0)) J w θ) ζ := by
  set φ : ℝ × ℝ → ℝ × ℝ := fun ζ ↦ positiveEndChart inf ζ + (c, 0)
  have hcp : covectorPullback (fun ζ ↦ φ (ζ + (1, 0))) J w θ =
      fun ζ ↦ covectorPullback φ J w θ (ζ + (1, 0)) := by
    funext ζ
    simp only [covectorPullback_apply, fderiv_comp_add_right (f := φ)]
  have hsd (ζ : ℝ × ℝ) : sobolevDensity (covectorPullback (fun ζ ↦ φ (ζ + (1, 0))) J w θ) ζ =
      sobolevDensity (covectorPullback φ J w θ) (ζ + (1, 0)) := by
    rw [hcp, sobolevDensity_apply, sobolevDensity_apply,
      fderiv_comp_add_right (f := covectorPullback φ J w θ)]
  have hpre : (· + ((1 : ℝ), (0 : ℝ))) ⁻¹' (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) =
      Ioi (-1 : ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨s, t⟩
    simp only [mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Ioi]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, h₂⟩
  simp only [φ] at hsd
  simp_rw [hsd, ← hpre]
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
  exact (measurePreserving_add_right volume _).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) _ _

omit [FiniteDimensional ℝ V] in
/-- **The far piece only sees the output end.** A covector field supported beyond the height
`T + 1` of the output end recentred at `c ∈ [0, 1]`, with `T ≥ 0`, vanishes on the truncation `S_T`
and on the input ends beyond the height `0`, so its energy is at most that of its pullback to the
recentred chart `φ_c` beyond the height `0`. -/
private theorem adjointEnergy_le_of_tsupport_subset_of_recentered {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V} (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z | z ∈ thricePuncturedSphereReal ∧
      T + 1 < (positiveEndCoord inf (z - (c, 0))).1}) :
    adjointEnergy (update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0))
        J w T θ ≤ ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (fun ζ ↦ positiveEndChart inf ζ + (c, 0)) J w θ) ζ := by
  -- Only the output end counts; there, enlarging the band to `(-1, ∞)` and translating by `1`.
  have hI := integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord hJ hw hθ hθc
    (fun z hz ↦ (hθS hz).1) (contDiff_positiveEndChart_inf_add_add c)
    (fun ζ hζ ↦ le_fst_positiveEndCoord_positiveEndChart_inf_add_add hc₀ hc₁ hζ) (-1)
  rw [adjointEnergy_eq_setIntegral_of_tsupport_subset (fun _ hq ↦ update_of_ne hq _ _) J w hT
    fun z hz ↦ lt_fst_positiveEndCoord_inf_of_add_one_lt hc₀ hc₁ hT (hθS hz).2, update_self,
    ← setIntegral_sobolevDensity_covectorPullback_positiveEndChart_inf_add_add]
  exact setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl hx)

/-! ### The patched estimate -/

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` is supported beyond the height `a + 1` of the recentred end. -/
private theorem tsupport_recenteredCutoff_smul_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ recenteredCutoff c a b z • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ a + 1 ≤ (positiveEndCoord inf (z - (c, 0))).1} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [recenteredCutoff_eventuallyEq_zero ha hab (by linarith)] with y hy
  simp [hy]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` is supported up to the height `b + 1` of the recentred end. -/
private theorem tsupport_one_sub_recenteredCutoff_smul_subset {a b : ℝ} (hb : 0 ≤ b)
    (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ (1 - recenteredCutoff c a b z) • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord inf (z - (c, 0))).1 ≤ b + 1} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [recenteredCutoff_eventuallyEq_one hb hab (by linarith)] with y hy
  simp [hy]

/-- **Patching the estimate of the formal adjoint at a long neck of a recentred output end.** Let
`(J, K_s, K_t)` be data on `S = ℂ ∖ {0, 1}` with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w`
that is `C¹` on `S`, let `c ∈ [0, 1]`, and let `u` be a map that agrees with `w` near every point of
`S` whose longitudinal coordinate on the output end recentred at `c` is at most `b + 1`. Suppose
that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in `S`,
  where `E_u(η)` is the energy of `η` read beyond the height `T` in the positive end charts `φ'_p`
  of the input ends and in the shifted recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` of the output
  end, as the `(0, 1)`-forms `η' = η (φ ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus
  the energy of `η` on the truncation `S_T`, and `ρ` is the cylindrical weight;
* **along `w`, far out on the recentred output end**, every such `η` supported beyond the height
  `r` of the recentred end satisfies
  `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`, with `η'` read in the
  recentred chart `φ_c(ζ) = φ'_∞(ζ) + (c, 0)`.

If `0 ≤ T < a < b`, `r < a + 1` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on all of `S`. -/
theorem sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_recentered
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTa : T < a) (hra : r < a + 1) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z ∈ thricePuncturedSphereReal,
      (positiveEndCoord inf (z - (c, 0))).1 ≤ b + 1 → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          J u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧
        r < (positiveEndCoord inf (z - (c, 0))).1} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (fun ζ ↦ positiveEndChart inf ζ + (c, 0)) J w η) ζ ≤
        C₁ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
        ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
        J w η) ζ) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
    8 * (C₀ + C₁) *
      ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  -- The left side is the energy in the recentred end charts by definition.
  rw [← adjointEnergy_def]
  have ha : 0 < a := hT.trans_lt hTa
  set f := recenteredCutoff c a b
  have hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal :=
    (contDiff_recenteredCutoff ha.le hab).contDiffOn
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn
      isOpen_thricePuncturedSphereReal hηS
  -- The far piece `f η` lives beyond the height `a + 1` of the recentred output end.
  have hfarS := tsupport_recenteredCutoff_smul_subset (c := c) ha.le hab hηS
  -- The near piece `(1 - f) η` lives up to the height `b + 1`, where `w = u`.
  have hnearS := tsupport_one_sub_recenteredCutoff_smul_subset (c := c) (by linarith) hab hηS
  have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_const.sub hf) hη.contDiffOn isOpen_thricePuncturedSphereReal hηS
  have hnear := adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    (update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) J Ks Kt T C₀
    (fun z hz ↦ hwu z (hnearS hz).1 (hnearS hz).2)
    ((adjointEnergy_def ..).trans_le (hu h₂ (hc _) fun z hz ↦ (hnearS hz).1))
  have hψ (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) : 0 ≤ ζ.1 := ha.le.trans hζ.1.1
  exact adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff ω hJ hKs hKt hw
    (fun q ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ q).1)
    (fun q ↦ (contDiff_and_le_fst_positiveEndCoord_update hc₀ hc₁ q).2) (update_self ..) hTa hab
    hC₀ hC₁ hneck
    ((injOn_positiveEndChart_inf_add_add c).mono (prod_mono (subset_univ _) subset_rfl))
    (fun ζ hζ ↦ positiveEndChart_inf_add_add_mem_thricePuncturedSphereReal hc₀ hc₁ (hψ ζ hζ))
    (fun ζ _ ↦ (isComplexLinearMap_fderiv_positiveEndChart_inf_add_add_and_ne_zero c ζ).1)
    (fun ζ hζ ↦ inv_cylindricalWeight_le_det_fderiv_positiveEndChart_inf_add_add hc₀ hc₁ (hψ ζ hζ))
    (hf.of_le one_le_two) (fun z _ ↦ recenteredCutoff_mem_Icc c a b z) (recenteredCutoff_comp c a b)
    (fun z _ hz ↦ fderiv_recenteredCutoff_eq_zero_of_notMem_image ha.le hab hz)
    (hη.of_le one_le_two) hηc hηS
    ((adjointEnergy_le_of_tsupport_subset_of_recentered hJ hw hc₀ hc₁ hT (h₁.of_le one_le_two)
      (hc f) fun z hz ↦ ⟨(hfarS hz).1, by linarith [(hfarS hz).2]⟩).trans
      (hfar h₁ (hc f) fun z hz ↦ ⟨(hfarS hz).1, by linarith [(hfarS hz).2]⟩)) hnear

/-! ### Along the input-exchange family -/

/-- **From the weight `|z - c|²` to the weight `ρ⁻¹`.** For a covector field `η` with compact
support beyond the height `r ≥ 1` of the output end recentred at `c ∈ [0, 1]`, a bound by
`∫ |z - c|² ‖D^* η‖²` gives a bound by `20 ∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ`. -/
private theorem mul_integral_norm_sub_sq_le_of_recentered (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (hηR : tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧
      r < (positiveEndCoord inf (z - (c, 0))).1}) (C : ℝ) :
    C * ∫ z, ‖Complex.equivRealProdCLM.symm z - c‖ ^ 2 *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 ≤
      max C 0 * 20 * ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 :=
  ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le (fun _ ↦ sq_nonneg _)
    (fun _ hz ↦ (mem_thricePuncturedSphereReal_and_pos_of_one_lt hc₀ hc₁
      (hr.trans_lt (hηR hz).2)).elim
        (norm_sub_ofReal_sq_le_mul_inv_cylindricalWeight_of_fst_positiveEndCoord_inf_pos hc₀ hc₁))
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_thricePuncturedSphereReal hJ hKs
      hKt hw continuousOn_inv_cylindricalWeight hη subset_rfl hηc fun _ hz ↦ (hηR hz).1) C

/-- **The estimate of the formal adjoint along the input-exchange family pre-glued at its output
end.** For `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `J(z, y)` be structures,
`C¹` on `S × V`, which are `J_e(t)` at the points of the recentred output end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` beyond the height `2`, for a `C²` family `J_e`. Let `x` be a
one-periodic orbit of the end Hamiltonian `H'_∞` of the positive output end, let `u` be `C¹` on `S`,
`C²` and a solution of the Floer equation of the input-exchange datum
`TauCeti.Floer.exchangePerturbation H c` at those points, and let `v` be a `C²` Floer cylinder for
`J_e(t)` and `H'_∞(t) dt`, of period one in `t`. Suppose that `u ∘ φ_c` converges to `x` in `C¹` at
the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in `S`, where `E_u(η)` is the energy of `η` read beyond
  the height `T ≥ 0` in the positive end charts `φ'_p` of the input ends and in the shifted
  recentred chart `ψ(ζ) = φ'_∞(ζ + 1) + (c, 0)` of the output end, as the `(0, 1)`-forms
  `η (φ ·) ∘ (a' + b' J)`, plus the energy of `η` on the truncation `S_T`, and `ρ` is the
  cylindrical weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of the input-exchange datum along the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 1280 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in `S`. The constant does not depend
on `R`. -/
theorem
  eventually_sum_setIntegral_le_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu₂ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          ((update positiveEndChart inf fun ζ ↦ positiveEndChart inf (ζ + (1, 0)) + (c, 0)) p)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd c 1 inf x u v R) η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      8 * (C₀ + 1280 * Real.pi ^ 2 * Cv) * ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd c 1 inf x u v R) η z‖ ^ 2 := by
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian (hHs inf)).of_le one_le_two) hx
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  have hC₁ : 0 ≤ 1280 * Real.pi ^ 2 * Cv := by positivity
  -- The far estimate against the weight `|z - c|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_le_mul_integral_floerLinearizationAdjoint_exchangePerturbation_preglueAffineEnd
    ω hH hHs hc₀ hc₁ (fun ζ hζ y ↦ hJ _ (positiveEndChart_inf_add_mem_thricePuncturedSphereReal
      (abs_le.2 ⟨by linarith, hc₁⟩) (by linarith)) y) hJe hJeq hx hxp hu₂ hF hv hvp hvF hκ hux
    hdux hvx hdvx hCv hestv
  filter_upwards [hfar, eventually_ge_atTop (max (max (2 * T + 1) 8)
    (2 * (√(8 * (C₀ + 1280 * Real.pi ^ 2 * Cv)) * M) + 6))] with R hfarR hR η hη hηc hηS
  have hRT : 2 * T + 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + 1280 * Real.pi ^ 2 * Cv)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  have hw := contDiffOn_preglueAffineEnd_inf (n := 1) (c := c) one_ne_zero hx₁ hxp
    (hv.of_le one_le_two) hvp (by linarith : 1 ≤ R) isOpen_thricePuncturedSphereReal hu
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      ContDiffAt ℝ 1 (uncurry fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (z, y) := by
    simpa only [uncurry_def] using hJ z hz y
  -- The neck `[R / 2, R - 3]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + 1280 * Real.pi ^ 2 * Cv) * M ^ 2 ≤ (R - 3 - R / 2) ^ 2 :=
    calc 8 * (C₀ + 1280 * Real.pi ^ 2 * Cv) * M ^ 2 =
          (√(8 * (C₀ + 1280 * Real.pi ^ 2 * Cv)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 3 - R / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_recentered ω
    (fun z hz ↦ hJ' z hz _) (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hc₀ hc₁ hT
    (by linarith) (by linarith : R / 2 < R / 2 + 1) (by linarith) hC₀ hC₁ hneck
    (fun z _ hz ↦ preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt (by linarith)
      (by linarith)) hest
    (fun θ hθ hθc hθR ↦ ?_) hη hηc hηS
  -- The far estimate, against the weight `ρ⁻¹`.
  refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2
    ⟨inf.ne_endCenter_of_endSign_mul_re_endCoord_pos (by
      rw [← fst_positiveEndCoord]; linarith [(hθR hz).2]), (hθR hz).2⟩).trans ?_
  refine (mul_integral_norm_sub_sq_le_of_recentered ω (fun z hz ↦ hJ' z hz _)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_exchangePerturbation hH hHs c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hc₀ hc₁
    (by linarith : 1 ≤ R / 2) (hθ.of_le one_le_two) hθc hθR _).trans_eq ?_
  rw [max_eq_left (by positivity)]
  ring

end TauCeti.SymplecticForm
