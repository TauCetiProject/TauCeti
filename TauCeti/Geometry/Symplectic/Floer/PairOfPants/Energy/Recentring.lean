/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Recentring the output end of the pair of pants

Some perturbation data on the pair of pants `S = ℂ ∖ {0, 1}` have their output end recentred at a
point `c ∈ [0, 1]`: far out on that end they are `H_∞(t) dt` in the end coordinate
`w = c + φ_∞(s + i t)`, centred at `c` rather than at `0`. The members of the input-exchange
family (`TauCeti.Floer.exchangePerturbation`) and of the input-exchange family capped at `0`
(`TauCeti.Floer.cappedExchangePerturbation`) are such data. The energy identity for data which are
cylindrical in the standard end coordinates of `S` does not apply to them directly. This file
transports it along the diffeomorphism `Φ_c(s, t) = (s + c (1 - μ(|w|)), t)` of the plane, for
`w = s + i t` and a smooth radial cutoff `μ` equal to `1` for `|w| ≤ 3` and to `0` for `|w| ≥ 8`,
with slope at most `1/4` (`TauCeti.Floer.exchangeMap`).

* `Φ_c` is the identity near the inputs `0`, `1` and the translation by `c` near the output end
  (`TauCeti.Floer.exchangeMap_of_norm_le`, `TauCeti.Floer.exchangeMap_of_le_norm`), in
  particular near every point beyond the height `1` of the output end
  (`TauCeti.Floer.exchangeMap_eventuallyEq_add_of_one_lt`). So `Φ_c` fixes the points of the
  input ends beyond the height `0` (`TauCeti.Floer.exchangeMap_eventuallyEq_id_of_pos`,
  `TauCeti.Floer.exchangeMap_eq_self_of_pos`), and for `|c| ≤ 1` the map `Φ_{-c}` undoes the
  recentring at `c` of the output end beyond the height `1`
  (`TauCeti.Floer.exchangeMap_neg_eventuallyEq_sub`,
  `TauCeti.Floer.exchangeMap_neg_eventuallyEq_sub_of_one_lt`,
  `TauCeti.Floer.exchangeMap_neg_add_eq`). It keeps
  the `t` coordinate and, for `c ≥ 0`, moves `s` by an amount between `0` and `c`
  (`TauCeti.Floer.snd_exchangeMap`, `TauCeti.Floer.le_fst_exchangeMap`,
  `TauCeti.Floer.fst_exchangeMap_le`). It is smooth (`TauCeti.Floer.contDiff_exchangeMap`),
  also jointly in `c` and the point (`TauCeti.Floer.contDiff_uncurry_exchangeMap`), so maps and
  data read through it are as regular as they are (`TauCeti.Floer.contDiffAt_comp_exchangeMap`,
  `TauCeti.Floer.contDiffAt_comp_exchangeMap_prod`), and it is the identity for `c = 0`
  (`TauCeti.Floer.exchangeMap_zero`). For `|c| ≤ 1` the slope bound makes it
  bijective with nonnegative Jacobian (`TauCeti.Floer.injective_exchangeMap`,
  `TauCeti.Floer.surjective_exchangeMap`, `TauCeti.Floer.det_fderiv_exchangeMap_nonneg`), and it
  preserves `S` (`TauCeti.Floer.exchangeMap_mem_thricePuncturedSphereReal_iff`) and maps the
  capped surface `ℂ ∖ {1}` to itself (`TauCeti.Floer.equivRealProdCLM_symm_exchangeMap_ne_one`).
  It then maps `S` onto itself (`TauCeti.Floer.image_exchangeMap_thricePuncturedSphereReal`) and
  the part `‖w‖ > 2` of `S` beyond the height `0` of the output end onto itself
  (`TauCeti.Floer.mem_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf_iff`,
  `TauCeti.Floer.image_exchangeMap_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf`),
  and for `0 ≤ c ≤ 1` the truncation `S_R` onto the truncation with recentred output end
  (`TauCeti.Floer.image_exchangeMap_truncation`);
  it fixes the circles `s = R` of the input ends and translates the circles `s = -R` of the
  output end by `c` (`TauCeti.Floer.exchangeMap_cylindricalEndLift`,
  `TauCeti.Floer.exchangeMap_cylindricalEndLift_inf`,
  `TauCeti.Floer.eventually_exchangeMap_endChart`,
  `TauCeti.Floer.eventually_exchangeMap_endChart_inf`), so it is the identity on the input ends
  beyond the height `0` and the translation by `c` on the output end beyond the height `1`
  (`TauCeti.Floer.exchangeMap_endChart`, `TauCeti.Floer.exchangeMap_endChart_inf`). So when the
  loops of a map `u` along the circles of the input ends and of the output end recentred at `c`
  converge, the loops of `u ∘ Φ_c` along the circles of the three ends converge to the same limits
  (`TauCeti.Floer.tendsto_comp_exchangeMap_endChart`), also jointly in the height and the angle
  (`TauCeti.Floer.tendsto_comp_exchangeMap_comp_endChart`,
  `TauCeti.Floer.tendsto_comp_exchangeMap_comp_endChart_inf`), and `u ∘ Φ_c` is continuous on `S`
  when `u` is (`TauCeti.Floer.continuousOn_comp_exchangeMap`). Along the output end the exchange
  `w ↦ 1 - w` of the inputs turns `Φ_(1 - c)` into the half turn followed by `Φ_c`, up to a
  straight-line homotopy in `S` (`TauCeti.Floer.segment_const_sub_exchangeMap_subset`). Eventual
  membership of the end circles in a set, and their `C¹` convergence through a map as for an end at
  a nondegenerate orbit read in a chart, pass from `u` to `u ∘ Φ_c` in the same way
  (`TauCeti.Floer.eventually_forall_comp_exchangeMap_endChart_mem`,
  `TauCeti.Floer.eventually_forall_comp_exchangeMap_endChart_inf_mem`,
  `TauCeti.Floer.eventually_forall_comp_exchangeMap_endChart_le`,
  `TauCeti.Floer.eventually_forall_comp_exchangeMap_endChart_inf_le`).
* Let `K₁` and `K₀` be data with `K₁ = K₀` on the disc `|w| ≤ 3`, with `K₁` vanishing on the
  annulus `2 ≤ |w - c| ≤ 10` and `K₀` on the annulus `2 ≤ |w| ≤ 10`, and with `K₁(w + c) = K₀(w)`
  for `|w| ≥ 3/2`. Then the pullback of `K₁` along `Φ_c` is `K₀`
  (`TauCeti.Floer.perturbationPullback_exchangeMap_of_eq`). A perturbation vanishing off a set of
  the disc `|w| < 3` is its own pullback along `Φ_c`
  (`TauCeti.Floer.perturbationPullback_exchangeMap_of_support`). The pullback along `Φ_c` of any
  `C¹` datum which is `H_q(t) dt` far out on the input ends and on the output end recentred at `c`
  is a `C¹` datum which is `H_q(t) dt` far out on the three ends in their usual position
  (`TauCeti.Floer.exists_perturbationPullback_exchangeMap_eq`).
* For such data which are `C¹` over `S`, and a map `u` into a manifold with a two-form, the energy
  density, the symplectic area density and the curvature are two-forms on the domain
  (`TauCeti.Geometry.Symplectic.Floer.Pullback`). So the energy, area and integrated curvature of
  `u` for `K₁` over the image under `Φ_c` of a measurable part `s` of `S` are those of `u ∘ Φ_c`
  for `K₀` over `s` (`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_exchangeMap`,
  `TauCeti.SmoothTwoForm.integral_area_image_exchangeMap`,
  `TauCeti.SmoothTwoForm.integral_hamiltonianCurvature_image_exchangeMap`), and integrability
  transfers along `Φ_c` (`TauCeti.Floer.integrableOn_image_exchangeMap_iff`,
  `TauCeti.Floer.integrableOn_of_integrableOn_image_exchangeMap`,
  `TauCeti.SmoothTwoForm.floerEnergyDensity_comp_exchangeMap`,
  `TauCeti.SmoothTwoForm.integrableOn_area_comp_exchangeMap`,
  `TauCeti.SmoothTwoForm.integrableOn_hamiltonianCurvature_image_exchangeMap`).

The diffeomorphism is not holomorphic, so `u ∘ Φ_c` need not solve a Floer equation; only the
energy identity, which holds for every map, is transported.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology NNReal Manifold

namespace TauCeti

namespace Floer

/-! ### A diffeomorphism moving the output end -/

section Cutoff

open scoped ContDiff

/-- A smooth radial cutoff: `1` on `(-∞, 3]`, `0` on `[8, ∞)`, antitone, with slope at most
`1/4`. -/
private theorem exists_exchangeCutoff :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ Antitone μ ∧ (∀ r, 0 ≤ μ r) ∧ (∀ r, 8 ≤ r → μ r = 0) ∧
      (∀ r ≤ 3, μ r = 1) ∧ (∀ r, |deriv μ r| ≤ 1 / 4) ∧ ∀ r ∉ Ioo 3 8, deriv μ r = 0 :=
  exists_contDiff_antitone_cutoff_abs_deriv_le (by norm_num) zero_le_one (by norm_num)

/-- The radial cutoff of the map `Φ_c`. -/
private noncomputable def exchangeCutoff : ℝ → ℝ :=
  exists_exchangeCutoff.choose

private theorem contDiff_exchangeCutoff {n : ℕ∞} : ContDiff ℝ n exchangeCutoff :=
  exists_exchangeCutoff.choose_spec.1.of_le (by exact_mod_cast le_top)

end Cutoff

private theorem exchangeCutoff_of_le {r : ℝ} (hr : r ≤ 3) : exchangeCutoff r = 1 :=
  exists_exchangeCutoff.choose_spec.2.2.2.2.1 r hr

private theorem exchangeCutoff_of_ge {r : ℝ} (hr : 8 ≤ r) : exchangeCutoff r = 0 :=
  exists_exchangeCutoff.choose_spec.2.2.2.1 r hr

private theorem exchangeCutoff_nonneg (r : ℝ) : 0 ≤ exchangeCutoff r :=
  exists_exchangeCutoff.choose_spec.2.2.1 r

private theorem exchangeCutoff_le_one (r : ℝ) : exchangeCutoff r ≤ 1 := by
  rcases le_total r 3 with hr | hr
  · exact (exchangeCutoff_of_le hr).le
  · exact (exists_exchangeCutoff.choose_spec.2.1 hr).trans (exchangeCutoff_of_le le_rfl).le

private theorem lipschitzWith_exchangeCutoff : LipschitzWith (1 / 4) exchangeCutoff := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_exchangeCutoff (n := 1)).differentiable one_ne_zero)
    fun r ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact (exists_exchangeCutoff.choose_spec.2.2.2.2.2.1 r).trans_eq (by simp)

/-- The horizontal displacement `c (1 - μ(|w|))` of `Φ_c` at `w = s + i t`. -/
private noncomputable def exchangeShift (c : ℝ) (y : ℝ × ℝ) : ℝ :=
  c * (1 - exchangeCutoff ‖Complex.equivRealProdCLM.symm y‖)

/-- The smooth map `Φ_c(s, t) = (s + c (1 - μ(|w|)), t)` of the plane, for `w = s + i t` and a
smooth radial cutoff `μ` equal to `1` for `|w| ≤ 3` and to `0` for `|w| ≥ 8`, with slope at most
`1/4`. It is the identity near the inputs `0`, `1` and the translation by `c` near the output end,
it is a diffeomorphism of the plane for `|c| ≤ 1`, and it carries the pair-of-pants datum to the
member `c` of the input-exchange family. -/
noncomputable def exchangeMap (c : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (y.1 + exchangeShift c y, y.2)

variable {c : ℝ} {y : ℝ × ℝ}

private theorem exchangeShift_of_norm_le (hy : ‖Complex.equivRealProdCLM.symm y‖ ≤ 3) :
    exchangeShift c y = 0 := by
  simp [exchangeShift, exchangeCutoff_of_le hy]

private theorem exchangeShift_of_le_norm (hy : 8 ≤ ‖Complex.equivRealProdCLM.symm y‖) :
    exchangeShift c y = c := by
  simp [exchangeShift, exchangeCutoff_of_ge hy]

private theorem exchangeShift_nonneg (hc : 0 ≤ c) (y : ℝ × ℝ) : 0 ≤ exchangeShift c y :=
  mul_nonneg hc (sub_nonneg.2 (exchangeCutoff_le_one _))

private theorem exchangeShift_le (hc : 0 ≤ c) (y : ℝ × ℝ) : exchangeShift c y ≤ c :=
  mul_le_of_le_one_right hc (sub_le_self _ (exchangeCutoff_nonneg _))

/-- The displacement is at most `|c|`, and differs from `c` by at most `|c|`. -/
private theorem abs_exchangeShift_le (c : ℝ) (y : ℝ × ℝ) :
    |exchangeShift c y| ≤ |c| ∧ |exchangeShift c y - c| ≤ |c| := by
  have h₀ := exchangeCutoff_nonneg ‖Complex.equivRealProdCLM.symm y‖
  have h₁ := exchangeCutoff_le_one ‖Complex.equivRealProdCLM.symm y‖
  rw [exchangeShift, show c * (1 - exchangeCutoff ‖Complex.equivRealProdCLM.symm y‖) - c =
    -(c * exchangeCutoff ‖Complex.equivRealProdCLM.symm y‖) by ring, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.2 h₁), abs_of_nonneg h₀]
  exact ⟨mul_le_of_le_one_right (abs_nonneg c) (by linarith),
    mul_le_of_le_one_right (abs_nonneg c) h₁⟩

private theorem equivRealProdCLM_symm_exchangeMap (c : ℝ) (y : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (exchangeMap c y) =
      Complex.equivRealProdCLM.symm y + exchangeShift c y := by
  simp only [exchangeMap, Complex.equivRealProdCLM_symm_apply]
  push_cast
  ring

/-- The radial cutoff `y ↦ μ(|w|)` is smooth: near `w = 0`, where the norm is not, it is
constant. -/
private theorem contDiff_exchangeCutoff_norm {n : ℕ∞} :
    ContDiff ℝ n fun y : ℝ × ℝ ↦ exchangeCutoff ‖Complex.equivRealProdCLM.symm y‖ := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  set e := Complex.equivRealProdCLM.symm
  by_cases hy : ‖e y‖ < 3
  · -- Near the disc `|w| < 3` the cutoff is constant.
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_norm.comp e.continuous) continuous_const).mem_nhds hy]
      with y' hy' using exchangeCutoff_of_le (le_of_lt hy')
  · have hne : e y ≠ 0 := fun h ↦ hy (by simp [h])
    exact contDiff_exchangeCutoff.contDiffAt.comp y
      ((contDiffAt_norm ℝ hne).comp y e.contDiff.contDiffAt)

private theorem contDiff_exchangeShift {n : ℕ∞} (c : ℝ) : ContDiff ℝ n (exchangeShift c) :=
  contDiff_const.mul (contDiff_const.sub contDiff_exchangeCutoff_norm)

/-- The map `Φ_c` is smooth. -/
theorem contDiff_exchangeMap {n : ℕ∞} (c : ℝ) : ContDiff ℝ n (exchangeMap c) :=
  (contDiff_fst.add (contDiff_exchangeShift c)).prodMk contDiff_snd

/-- A map read through `Φ_c` is as regular as the map. -/
theorem contDiffAt_comp_exchangeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℝ → E} {n : ℕ∞} {z : ℝ × ℝ} (hu : ContDiffAt ℝ n u (exchangeMap c z)) :
    ContDiffAt ℝ n (fun z ↦ u (exchangeMap c z)) z :=
  hu.comp z (contDiff_exchangeMap c).contDiffAt

/-- Data read through `Φ_c` in the domain variable are as regular, jointly in the domain and target
points, as the data. -/
theorem contDiffAt_comp_exchangeMap_prod {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : (ℝ × ℝ) × E → W} {n : ℕ∞} {z : ℝ × ℝ} {e : E}
    (hg : ContDiffAt ℝ n g (exchangeMap c z, e)) :
    ContDiffAt ℝ n (fun p : (ℝ × ℝ) × E ↦ g (exchangeMap c p.1, p.2)) (z, e) :=
  hg.comp (z, e) (((contDiff_exchangeMap c).comp contDiff_fst).prodMk contDiff_snd).contDiffAt

/-- The maps `Φ_c` are smooth jointly in `c` and the point. -/
theorem contDiff_uncurry_exchangeMap {n : ℕ∞} : ContDiff ℝ n (uncurry exchangeMap) :=
  (contDiff_snd.fst.add (contDiff_fst.mul
    (contDiff_const.sub (contDiff_exchangeCutoff_norm.comp contDiff_snd)))).prodMk
    contDiff_snd.snd

/-- `Φ_0` is the identity. -/
@[simp]
theorem exchangeMap_zero : exchangeMap 0 = id :=
  funext fun y ↦ by simp [exchangeMap, exchangeShift]

/-- For `|c| ≤ 1` the displacement is `1/2`-Lipschitz, since the cutoff has slope at most `1/4`
and `|w| ≤ |s| + |t| ≤ 2 ‖(s, t)‖`. -/
private theorem lipschitzWith_exchangeShift (hc : |c| ≤ 1) :
    LipschitzWith (1 / 2) (exchangeShift c) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  set e := Complex.equivRealProdCLM.symm
  have hμ := lipschitzWith_exchangeCutoff.dist_le_mul ‖e y‖ ‖e y'‖
  have hn : dist ‖e y‖ ‖e y'‖ ≤ 2 * dist y y' := by
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    -- `|s + i t| ≤ |s| + |t| ≤ 2 ‖(s, t)‖` for the sup norm on `ℝ × ℝ`.
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h₁ := norm_fst_le (y - y')
    have h₂ := norm_snd_le (y - y')
    rw [Real.norm_eq_abs] at h₁ h₂
    simp only [e, Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    linarith
  rw [Real.dist_eq, exchangeShift, exchangeShift, ← mul_sub, abs_mul, sub_sub_sub_cancel_left,
    ← Real.dist_eq, dist_comm]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hμ ⊢
  calc |c| * dist (exchangeCutoff ‖e y‖) (exchangeCutoff ‖e y'‖)
      ≤ 1 * (1 / 4 * (2 * dist y y')) :=
        mul_le_mul hc (hμ.trans (by gcongr)) dist_nonneg zero_le_one
    _ = 1 / 2 * dist y y' := by ring

/-- For `|c| ≤ 1` the diffeomorphism `Φ_c` differs from the identity by a `1/2`-Lipschitz map. -/
private theorem approximatesLinearOn_exchangeMap (hc : |c| ≤ 1) :
    ApproximatesLinearOn (exchangeMap c)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) univ
      (1 / 2) := by
  refine LipschitzOnWith.approximatesLinearOn (LipschitzWith.lipschitzOnWith ?_)
  have h : exchangeMap c - ⇑(ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      fun y ↦ (exchangeShift c y, 0) := by
    ext y <;> simp [exchangeMap]
  rw [h]
  simpa using (lipschitzWith_exchangeShift hc).prodMk (LipschitzWith.const (0 : ℝ))

/-- For `|c| ≤ 1` the map `Φ_c` is injective. -/
theorem injective_exchangeMap (hc : |c| ≤ 1) : Injective (exchangeMap c) :=
  injOn_univ.1 <| (approximatesLinearOn_exchangeMap hc).injOn
    (subsingleton_or_lt_inv_nnNorm_refl_symm (by norm_num))

/-- For `|c| ≤ 1` the map `Φ_c` is surjective. -/
theorem surjective_exchangeMap (hc : |c| ≤ 1) : Surjective (exchangeMap c) :=
  (approximatesLinearOn_exchangeMap hc).surjective
    (subsingleton_or_lt_inv_nnNorm_refl_symm (by norm_num))

/-- For `|c| ≤ 1` the diffeomorphism `Φ_c` preserves orientation: its Jacobian determinant is
`1 + ∂_s` of the displacement, which is at least `1/2`. -/
theorem det_fderiv_exchangeMap_nonneg (hc : |c| ≤ 1) (y : ℝ × ℝ) :
    0 ≤ (fderiv ℝ (exchangeMap c) y).det := by
  set g := exchangeShift c
  have hg : HasFDerivAt g (fderiv ℝ g y) y :=
    ((contDiff_exchangeShift c).differentiable two_ne_zero y).hasFDerivAt
  have hΦ : HasFDerivAt (exchangeMap c)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ) + fderiv ℝ g y).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
    (hasFDerivAt_fst.add hg).prodMk hasFDerivAt_snd
  have hnorm : ‖fderiv ℝ g y‖ ≤ 1 / 2 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_exchangeShift hc) (x₀ := y)
  have hcol : |fderiv ℝ g y (1, 0)| ≤ 1 / 2 := by
    have h := (fderiv ℝ g y).le_opNorm (1, 0)
    rw [Real.norm_eq_abs] at h
    have h₁ : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
    rw [h₁, mul_one] at h
    exact h.trans hnorm
  rw [ContinuousLinearMap.det, hΦ.fderiv, LinearMap.det_finTwoProd]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  simp only [_root_.add_apply, ContinuousLinearMap.coe_fst']
  linarith [(abs_le.1 hcol).1]

/-- On the disc `|w| < 3` the map `Φ_c` is the identity nearby. -/
theorem exchangeMap_eventuallyEq_id (hy : ‖Complex.equivRealProdCLM.symm y‖ < 3) :
    exchangeMap c =ᶠ[𝓝 y] id := by
  filter_upwards [(isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous)
    continuous_const).mem_nhds hy] with y' hy'
  ext <;> simp [exchangeMap, exchangeShift_of_norm_le (le_of_lt hy')]

/-- Off the disc `|w| ≤ 8` the map `Φ_c` is the translation by `c` nearby. -/
theorem exchangeMap_eventuallyEq_add (hy : 8 < ‖Complex.equivRealProdCLM.symm y‖) :
    exchangeMap c =ᶠ[𝓝 y] (· + (c, 0)) := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous)).mem_nhds hy] with y' hy'
  ext <;> simp [exchangeMap, exchangeShift_of_le_norm (le_of_lt hy')]

/-- Beyond the height `1` of the output end, the map `Φ_c` is the translation by `c` nearby. -/
theorem exchangeMap_eventuallyEq_add_of_one_lt (hy : 1 < (positiveEndCoord inf y).1) :
    exchangeMap c =ᶠ[𝓝 y] (· + (c, 0)) :=
  exchangeMap_eventuallyEq_add (eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hy)

/-- On the disc `|w| ≤ 3` the map `Φ_c` is the identity. -/
theorem exchangeMap_of_norm_le (hy : ‖Complex.equivRealProdCLM.symm y‖ ≤ 3) :
    exchangeMap c y = y := by
  ext <;> simp [exchangeMap, exchangeShift_of_norm_le hy]

/-- Off the open disc `|w| < 8` the map `Φ_c` is the translation by `c`. -/
theorem exchangeMap_of_le_norm (hy : 8 ≤ ‖Complex.equivRealProdCLM.symm y‖) :
    exchangeMap c y = y + (c, 0) := by
  ext <;> simp [exchangeMap, exchangeShift_of_le_norm hy]

/-- Near a point off the disc `|z| ≤ 8` the map `Φ_{-c}` is the translation by `-c`. -/
theorem exchangeMap_neg_eventuallyEq_sub (c : ℝ) {z : ℝ × ℝ}
    (hz : 8 < ‖Complex.equivRealProdCLM.symm z‖) :
    exchangeMap (-c) =ᶠ[𝓝 z] fun w ↦ w - (c, 0) :=
  (exchangeMap_eventuallyEq_add hz).mono fun w hw ↦ by
    rw [hw]
    ext <;> simp [sub_eq_add_neg]

/-- Beyond the height `1` of the output end, translates by at most `1` lie off the disc
`|z| ≤ 8`. -/
private theorem eight_lt_norm_add_of_one_lt_fst_positiveEndCoord_inf {c : ℝ} (hc : |c| ≤ 1)
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) :
    8 < ‖Complex.equivRealProdCLM.symm (z + (c, 0))‖ := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
    have h8 := eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hz
    rw [h0, norm_zero] at h8
    norm_num at h8
  -- There `|z| > 2 exp (2π) ≥ 14`.
  have h14 := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
  rw [mul_one] at h14
  have h := norm_sub_le (Complex.equivRealProdCLM.symm z + c) (c : ℂ)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [fourteen_le_two_mul_exp_two_pi]

/-- Far out on an input end the map `Φ_c` is the identity near the point. -/
theorem exchangeMap_eventuallyEq_id_of_pos {q : Puncture} (hq : q ≠ inf) {c : ℝ}
    {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord q z).1) : exchangeMap c =ᶠ[𝓝 z] id := by
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at hz
  exact exchangeMap_eventuallyEq_id (by linarith [norm_lt_three_halves_of_re_endCoord_pos hq hz])

/-- Far out on the output end, recentred at `c` with `|c| ≤ 1`, the map `Φ_{-c}` is the
translation by `-c` near the point. -/
theorem exchangeMap_neg_eventuallyEq_sub_of_one_lt {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) :
    exchangeMap (-c) =ᶠ[𝓝 (z + (c, 0))] fun w ↦ w - (c, 0) :=
  exchangeMap_neg_eventuallyEq_sub c (eight_lt_norm_add_of_one_lt_fst_positiveEndCoord_inf hc hz)

/-- Far out on an input end the map `Φ_c` fixes the point. -/
theorem exchangeMap_eq_self_of_pos {q : Puncture} (hq : q ≠ inf) {c : ℝ} {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord q z).1) : exchangeMap c z = z :=
  (exchangeMap_eventuallyEq_id_of_pos hq hz).eq_of_nhds

/-- Far out on the output end recentred at `c`, the map `Φ_{-c}` undoes the recentring. -/
theorem exchangeMap_neg_add_eq {c : ℝ} (hc : |c| ≤ 1) {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) : exchangeMap (-c) (z + (c, 0)) = z := by
  rw [(exchangeMap_neg_eventuallyEq_sub_of_one_lt hc hz).eq_of_nhds, add_sub_cancel_right]

/-- The map `Φ_c` keeps the `t` coordinate. -/
@[simp]
theorem snd_exchangeMap (c : ℝ) (y : ℝ × ℝ) : (exchangeMap c y).2 = y.2 := by
  simp [exchangeMap]

/-- For `c ≥ 0` the map `Φ_c` moves the `s` coordinate to the right. -/
theorem le_fst_exchangeMap (hc : 0 ≤ c) (y : ℝ × ℝ) : y.1 ≤ (exchangeMap c y).1 := by
  simpa [exchangeMap] using exchangeShift_nonneg hc y

/-- For `c ≥ 0` the map `Φ_c` moves the `s` coordinate by at most `c`. -/
theorem fst_exchangeMap_le (hc : 0 ≤ c) (y : ℝ × ℝ) : (exchangeMap c y).1 ≤ y.1 + c := by
  simpa [exchangeMap] using exchangeShift_le hc y

/-! ### Pulling back along `Φ_c` -/

section Datum

variable {M : Type*}

/-- **Pulling back along `Φ_c` moves the recentred output end back to `∞`.** Let `K₁` and `K₀` be
perturbation data on `ℂ` and `|c| ≤ 1`. Suppose that `K₁` agrees with `K₀` on the disc
`|w| ≤ 3`, that `K₁` vanishes on the annulus `2 ≤ |w - c| ≤ 10` and `K₀` on the annulus
`2 ≤ |w| ≤ 10`, and that `K₁(w + c) = K₀(w)` for `|w| ≥ 3/2`. Then the pullback of `K₁` along
`Φ_c` is `K₀`. The member `c` of the input-exchange family is such a datum, with `K₀` the
pair-of-pants datum. -/
theorem perturbationPullback_exchangeMap_of_eq (hc : |c| ≤ 1)
    {K₁ K₀ : ℂ → M → ℂ →L[ℝ] ℝ} (hnear : ∀ w : ℂ, ‖w‖ ≤ 3 → K₁ w = K₀ w)
    (hmid₁ : ∀ w : ℂ, 2 ≤ ‖w - c‖ → ‖w - c‖ ≤ 10 → K₁ w = 0)
    (hmid₀ : ∀ w : ℂ, 2 ≤ ‖w‖ → ‖w‖ ≤ 10 → K₀ w = 0)
    (hfar : ∀ w : ℂ, 3 / 2 ≤ ‖w‖ → K₁ (w + c) = K₀ w) (v y : ℝ × ℝ) (x : M) :
    perturbationPullback (exchangeMap c)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
      K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v) := by
  set e := Complex.equivRealProdCLM.symm
  -- A real-linear form on `ℂ` evaluated on `s + i t`.
  have hv : K₀ (e y) x (e v) = v.1 * K₀ (e y) x 1 + v.2 * K₀ (e y) x Complex.I := by
    have h := ((K₀ (e y) x).comp (e : ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →ₗ[ℝ] ℝ).apply_stdComplexLine v
    simpa [e] using h
  rw [perturbationPullback_apply, hv]
  rcases lt_or_ge ‖e y‖ 3 with h₃ | h₃
  · -- Near the input ends `Φ_c` is the identity and the two data agree.
    rw [(exchangeMap_eventuallyEq_id h₃).fderiv_eq, exchangeMap_of_norm_le h₃.le]
    simp only [fderiv_id, ContinuousLinearMap.id_apply]
    rw [hnear _ h₃.le]
  rcases le_or_gt ‖e y‖ 8 with h₈ | h₈
  · -- In between both data vanish.
    have hw : e (exchangeMap c y) - c = e y + (exchangeShift c y - c : ℝ) := by
      rw [equivRealProdCLM_symm_exchangeMap]
      push_cast
      ring
    have hs : |exchangeShift c y - c| ≤ 1 := (abs_exchangeShift_le c y).2.trans hc
    have hn := norm_add_le (e y) ((exchangeShift c y - c : ℝ) : ℂ)
    have hn' := norm_sub_norm_le (e y) (-((exchangeShift c y - c : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at hn'
    have h0 := hmid₁ (e (exchangeMap c y)) (by rw [hw]; linarith) (by rw [hw]; linarith)
    have h0' := hmid₀ (e y) (by linarith) (by linarith)
    simp [h0, h0']
  · -- Near the output end `Φ_c` is the translation by `c` and the data are translates.
    rw [(exchangeMap_eventuallyEq_add h₈).fderiv_eq, fderiv_add_const,
      exchangeMap_of_le_norm h₈.le]
    simp only [fderiv_fun_id, ContinuousLinearMap.id_apply]
    have he : e (y + (c, 0)) = e y + c := by
      rw [map_add, Complex.equivRealProdCLM_symm_apply (c, 0)]
      simp
    rw [he, hfar _ (by linarith)]

/-- **`Φ_c` leaves a perturbation supported near the input ends unchanged.** For `|c| ≤ 1`, the
pullback along `Φ_c` of a perturbation `δ = δ_s ds + δ_t dt` vanishing off a set `D` of the disc
`|w| < 3` is `δ`: `Φ_c` is the identity near that disc, and off it sends no point into `D`. -/
theorem perturbationPullback_exchangeMap_of_support (hc : |c| ≤ 1) {δs δt : ℝ × ℝ → M → ℝ}
    {D : Set (ℝ × ℝ)} (hD : ∀ z ∈ D, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (v y : ℝ × ℝ) (x : M) :
    perturbationPullback (exchangeMap c) δs δt v y x = v.1 * δs y x + v.2 * δt y x := by
  rw [perturbationPullback_apply]
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm y‖ 3 with h₃ | h₃
  · -- Near the disc `|w| < 3`, `Φ_c` is the identity.
    rw [(exchangeMap_eventuallyEq_id h₃).fderiv_eq, exchangeMap_of_norm_le h₃.le]
    simp
  · -- Off it, neither `y` nor `Φ_c y` lies in `D`: a point of `D` is fixed by `Φ_c`.
    have hy : y ∉ D := fun hy ↦ (hD y hy).not_ge h₃
    have hΦy : exchangeMap c y ∉ D := fun hΦy ↦ hy <| by
      rwa [injective_exchangeMap hc (exchangeMap_of_norm_le (c := c) (hD _ hΦy).le)] at hΦy
    simp [hs _ hy, ht _ hy, hs _ hΦy, ht _ hΦy]

/-- The pullback along `Φ_c` in the directions `∂_s` and `∂_t`, for data as in
`TauCeti.Floer.perturbationPullback_exchangeMap_of_eq`. -/
private theorem perturbationPullback_exchangeMap_stdComplexLine {K₁ K₀ : ℂ → M → ℂ →L[ℝ] ℝ}
    (hpull : ∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v)) :
    perturbationPullback (exchangeMap c) (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal =
      (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1) ∧
    perturbationPullback (exchangeMap c) (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag =
      fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I :=
  ⟨funext fun y ↦ funext fun x ↦ by rw [hpull, equivRealProdCLM_symm_stdComplexLineReal],
    funext fun y ↦ funext fun x ↦ by rw [hpull, equivRealProdCLM_symm_stdComplexLineImag]⟩

end Datum


/-! ### Images of domains under `Φ_c` -/

/-- Norm estimates for `Φ_c(w) = w + g`, where `|g| ≤ 1` and `|g - c| ≤ 1` for `|c| ≤ 1`. -/
private theorem norm_exchangeMap_bounds (hc : |c| ≤ 1) (y : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm y‖ - 1 ≤ ‖Complex.equivRealProdCLM.symm (exchangeMap c y)‖ ∧
      ‖Complex.equivRealProdCLM.symm y‖ - 2 ≤
        ‖Complex.equivRealProdCLM.symm (exchangeMap c y) - 1‖ ∧
      ‖Complex.equivRealProdCLM.symm (exchangeMap c y) - c‖ ≤
        ‖Complex.equivRealProdCLM.symm y‖ + 1 := by
  rw [equivRealProdCLM_symm_exchangeMap]
  set w := Complex.equivRealProdCLM.symm y
  set g := exchangeShift c y
  obtain ⟨hg, hgc⟩ := abs_exchangeShift_le c y
  have hg₁ := hg.trans hc
  obtain ⟨hgl, hgu⟩ := abs_le.1 hg₁
  have h₁ := norm_sub_norm_le w (-(g : ℂ))
  have h₂ := norm_sub_norm_le w (1 - (g : ℂ))
  have h₃ := norm_add_le w ((g : ℂ) - c)
  have hn₁ : ‖(1 : ℂ) - g‖ ≤ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hn₃ : ‖(g : ℂ) - c‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hgc.trans hc
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at h₁
  rw [sub_sub_eq_add_sub] at h₂
  rw [show w + (g : ℂ) - c = w + ((g : ℂ) - c) by ring]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For `|c| ≤ 1`, `Φ_c` preserves the thrice-punctured sphere `S = ℂ ∖ {0, 1}`. -/
theorem exchangeMap_mem_thricePuncturedSphereReal_iff (hc : |c| ≤ 1) (y : ℝ × ℝ) :
    exchangeMap c y ∈ thricePuncturedSphereReal ↔ y ∈ thricePuncturedSphereReal := by
  simp only [mem_thricePuncturedSphereReal_iff]
  set w := Complex.equivRealProdCLM.symm y
  rcases le_or_gt ‖w‖ 3 with h₃ | h₃
  · rw [exchangeMap_of_norm_le h₃]
  · obtain ⟨h₁, h₂, -⟩ := norm_exchangeMap_bounds hc y
    have hne {z : ℂ} (hz : 1 < ‖z‖) : z ≠ 0 ∧ z ≠ 1 :=
      ⟨fun h ↦ by rw [h, norm_zero] at hz; linarith, fun h ↦ by rw [h, norm_one] at hz; linarith⟩
    have hne' {z : ℂ} (hz₀ : 1 < ‖z‖) (hz₁ : 0 < ‖z - 1‖) : z ≠ 0 ∧ z ≠ 1 :=
      ⟨(hne hz₀).1, fun h ↦ by rw [h, sub_self, norm_zero] at hz₁; linarith⟩
    exact iff_of_true (hne' (by linarith) (by linarith)) (hne (by linarith))

/-- For `|c| ≤ 1`, the map `Φ_c` maps the capped surface `ℂ ∖ {1}` to itself: it is the identity
on the disc `|w| ≤ 3`, and off it maps the thrice-punctured sphere to itself. -/
theorem equivRealProdCLM_symm_exchangeMap_ne_one (hc : |c| ≤ 1)
    (hy : Complex.equivRealProdCLM.symm y ≠ 1) :
    Complex.equivRealProdCLM.symm (exchangeMap c y) ≠ 1 := by
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm y‖ 3 with h₃ | h₃
  · rwa [exchangeMap_of_norm_le h₃]
  · have hyS : y ∈ thricePuncturedSphereReal := mem_thricePuncturedSphereReal_iff.2
      ⟨fun h ↦ by rw [h, norm_zero] at h₃; norm_num at h₃, hy⟩
    exact (mem_thricePuncturedSphereReal_iff.1
      ((exchangeMap_mem_thricePuncturedSphereReal_iff hc y).2 hyS)).2

/-- For `|c| ≤ 1`, `Φ_c` maps the thrice-punctured sphere `S = ℂ ∖ {0, 1}` onto itself. -/
theorem image_exchangeMap_thricePuncturedSphereReal (hc : |c| ≤ 1) :
    exchangeMap c '' thricePuncturedSphereReal = thricePuncturedSphereReal := by
  have h : thricePuncturedSphereReal = exchangeMap c ⁻¹' thricePuncturedSphereReal :=
    Set.ext fun y ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc y).symm
  conv_lhs => rw [h]
  exact Set.image_preimage_eq _ (surjective_exchangeMap hc)

/-- For `R ≥ 1`, `Φ_c` maps the truncation `S_R` of the pair of pants onto the truncation with
output end recentred at `c`. -/
theorem image_exchangeMap_truncation (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {R : ℝ} (hR : 1 ≤ R) :
    exchangeMap c '' (Complex.equivRealProdCLM.symm ⁻¹' truncation R) =
      Complex.equivRealProdCLM.symm ⁻¹' exchangeTruncation c R := by
  have hr : Real.exp (-(2 * π * R)) / 2 ≤ 1 / 2 := by
    have : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  have hρ : 14 ≤ 2 * Real.exp (2 * π * R) := by
    have h₁ : 2 * π ≤ 2 * π * R := le_mul_of_one_le_right (by positivity) hR
    linarith [Real.exp_le_exp.2 h₁, fourteen_le_two_mul_exp_two_pi]
  have h : Complex.equivRealProdCLM.symm ⁻¹' truncation R =
      exchangeMap c ⁻¹' (Complex.equivRealProdCLM.symm ⁻¹' exchangeTruncation c R) := by
    ext y
    simp only [mem_preimage, ← exchangeTruncation_zero, mem_exchangeTruncation,
      Complex.ofReal_zero, sub_zero]
    set w := Complex.equivRealProdCLM.symm y
    rcases le_or_gt ‖w‖ 3 with h₃ | h₃
    · -- Near the inputs `Φ_c` is the identity, and both outer circles lie far out.
      rw [exchangeMap_of_norm_le h₃]
      have hwc : ‖w - c‖ ≤ 4 := by
        have := norm_sub_le w (c : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at this
        linarith
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        iff_of_true (by linarith) (by linarith)
    rcases le_or_gt ‖w‖ 8 with h₈ | h₈
    · -- In between every condition holds on both sides.
      obtain ⟨h₁, h₂, h₄⟩ := norm_exchangeMap_bounds (abs_le.2 ⟨by linarith, hc₁⟩) y
      have hw₁ := norm_sub_norm_le w 1
      rw [norm_one] at hw₁
      exact iff_of_true ⟨by linarith, by linarith, by linarith⟩
        ⟨by linarith, by linarith, by linarith⟩
    · -- Near the output end `Φ_c` is the translation by `c`.
      rw [exchangeMap_of_le_norm h₈.le]
      have he : Complex.equivRealProdCLM.symm (y + (c, 0)) = w + c :=
        TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero y c
      have hw₁ := norm_sub_norm_le w 1
      have hw₂ := norm_sub_norm_le (w + c) 1
      have hw₃ := norm_sub_norm_le w (-(c : ℂ))
      rw [norm_one] at hw₁ hw₂
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀, sub_neg_eq_add] at hw₃
      rw [he, add_sub_cancel_right]
      exact and_congr (iff_of_true (by linarith) (by linarith))
        (and_congr (iff_of_true (by linarith) (by linarith)) Iff.rfl)
  rw [h, Set.image_preimage_eq _ (surjective_exchangeMap (abs_le.2 ⟨by linarith, hc₁⟩))]

/-- A point of `S` lies beyond the height `0` of the output end exactly when `‖w‖ > 2`. -/
theorem mem_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf_iff {z : ℝ × ℝ} :
    z ∈ thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} ↔
      2 < ‖Complex.equivRealProdCLM.symm z‖ := by
  constructor
  · rintro ⟨hS, hz⟩
    simpa using (lt_fst_positiveEndCoord_inf_iff (r := 0)
      (mem_thricePuncturedSphereReal_iff.1 hS).1).1 hz
  · intro h
    have h0 : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at h
      linarith
    exact ⟨mem_thricePuncturedSphereReal_of_two_le_norm h.le,
      (lt_fst_positiveEndCoord_inf_iff (r := 0) h0).2 (by simpa using h)⟩

/-- For `|c| ≤ 1`, `Φ_c` maps the part of `S` beyond the height `0` of the output end, the
points with `‖w‖ > 2`, onto itself. -/
theorem image_exchangeMap_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf
    (hc : |c| ≤ 1) :
    exchangeMap c '' (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) =
      thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} := by
  have h : thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1} =
      exchangeMap c ⁻¹' (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) := by
    ext y
    rw [mem_preimage, mem_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf_iff,
      mem_thricePuncturedSphereReal_inter_pos_fst_positiveEndCoord_inf_iff]
    rcases le_or_gt ‖Complex.equivRealProdCLM.symm y‖ 3 with h₃ | h₃
    · rw [exchangeMap_of_norm_le h₃]
    · obtain ⟨h₁, -, -⟩ := norm_exchangeMap_bounds hc y
      exact iff_of_true (by linarith) (by linarith)
  conv_lhs => rw [h]
  exact image_preimage_eq _ (surjective_exchangeMap hc)

/-! ### The boundary loops -/

/-- On the boundary circle `s = R ≥ 0` of an input end, `Φ_c` is the identity. -/
theorem exchangeMap_cylindricalEndLift (c : ℝ) {q : Puncture} (hq : q ≠ inf) {R : ℝ}
    (hR : 0 ≤ R) (t : ℝ) :
    exchangeMap c (Complex.equivRealProdCLM (q.cylindricalEndLift (R + t * Complex.I))) =
      Complex.equivRealProdCLM (q.cylindricalEndLift (R + t * Complex.I)) := by
  refine exchangeMap_of_norm_le ?_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := norm_cylindricalEndLift_sub_le hq le_rfl zero_le_one
    (z := ↑R + ↑t * Complex.I) (by simpa using hR)
  rw [Complex.ofReal_zero, sub_zero] at h
  exact h.trans (by norm_num)

/-- On the boundary circle `s = -R ≤ -1` of the output end, `Φ_c` is the translation by `c`. -/
theorem exchangeMap_cylindricalEndLift_inf (c : ℝ) {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    exchangeMap c (Complex.equivRealProdCLM (inf.cylindricalEndLift (↑(-R) + t * Complex.I))) =
      Complex.equivRealProdCLM (c + inf.cylindricalEndLift (↑(-R) + t * Complex.I)) := by
  rw [exchangeMap_of_le_norm]
  · ext <;> simp [add_comm]
  · rw [ContinuousLinearEquiv.symm_apply_apply]
    have h := two_mul_exp_le_norm_cylindricalEndLift_inf (R := 1)
      (z := ↑(-R) + ↑t * Complex.I) (by simpa using hR)
    rw [mul_one] at h
    linarith [fourteen_le_two_mul_exp_two_pi]

/-- Eventually in the height `R`, `Φ_c` fixes the circles of an input end. -/
theorem eventually_exchangeMap_endChart (c : ℝ) {q : Puncture} (hq : q ≠ inf) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, exchangeMap c (endChart q (q.endSign * R, t)) =
      Complex.equivRealProdCLM (q.cylindricalEndLift (↑R + ↑t * Complex.I)) := by
  filter_upwards [eventually_ge_atTop 0] with R hR t
  rw [endSign_eq_one hq, one_mul, endChart_mk, exchangeMap_cylindricalEndLift c hq hR]

/-- Eventually in the height `R`, `Φ_c` maps the circles of the output end to those of the output
end recentred at `c`. -/
theorem eventually_exchangeMap_endChart_inf (c : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, exchangeMap c (endChart inf (inf.endSign * R, t)) =
      Complex.equivRealProdCLM (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)) := by
  filter_upwards [eventually_ge_atTop 1] with R hR t
  rw [endSign_inf, neg_one_mul, endChart_mk, exchangeMap_cylindricalEndLift_inf c hR]

/-- If the loops of `u` along the circles of the input ends and of the output end recentred at `c`
converge, then so do the loops of `u ∘ Φ_c` along the circles of the three ends of `S`, to the same
limits: they are eventually the same loops. -/
theorem tendsto_comp_exchangeMap_endChart {M : Type*} [TopologicalSpace M]
    {u : ℝ × ℝ → M} {x : Puncture → ℝ → M}
    (hx : ∀ q ≠ inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hxinf : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (↑c + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (x inf t)))
    (q : Puncture) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (u ∘ exchangeMap c) (endChart q (q.endSign * R, t))) atTop
      (𝓝 (x q t)) := by
  rcases eq_or_ne q inf with rfl | hq
  · exact (hxinf t).congr'
      ((eventually_exchangeMap_endChart_inf c).mono fun R hR ↦ congrArg u (hR t).symm)
  · exact (hx q hq t).congr'
      ((eventually_exchangeMap_endChart c hq).mono fun R hR ↦ congrArg u (hR t).symm)

/-- **`Φ_c` fixes the input ends beyond the height `0`.** -/
theorem exchangeMap_endChart (c : ℝ) {q : Puncture} {s : ℝ} (hq : q ≠ inf) (hs : 0 ≤ s) (t : ℝ) :
    exchangeMap c (endChart q (s, t)) = endChart q (s, t) := by
  rw [endChart_mk]
  exact exchangeMap_cylindricalEndLift c hq hs t

/-- **`Φ_c` translates the output end beyond the height `1` by `c`.** -/
theorem exchangeMap_endChart_inf (c : ℝ) {s : ℝ} (hs : s ≤ -1) (t : ℝ) :
    exchangeMap c (endChart inf (s, t)) = endChart inf (s, t) + (c, 0) := by
  have h := exchangeMap_cylindricalEndLift_inf c (R := -s) (by linarith) t
  simp only [neg_neg] at h
  rw [endChart_mk, h]
  ext <;> simp [add_comm]

/-- **The input exchange and the maps `Φ_c`.** For `0 ≤ c ≤ 1` and a point `w` of the region
`‖w‖ ≥ 2` of the output end, the segment from `1 - Φ_(1 - c)(w)` to `Φ_c(-w)` lies in the pair of
pants: both are `-w` moved to the right by at most `1`. -/
theorem segment_const_sub_exchangeMap_subset (hc : c ∈ Icc 0 1)
    (hy : 2 ≤ ‖Complex.equivRealProdCLM.symm y‖) :
    segment ℝ ((1, 0) - exchangeMap (1 - c) y) (exchangeMap c (-y)) ⊆
      thricePuncturedSphereReal := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h₁ := exchangeShift_nonneg (sub_nonneg.2 hc.2) y
  have h₂ := exchangeShift_le (sub_nonneg.2 hc.2) y
  have h₃ := exchangeShift_nonneg hc.1 (-y)
  have h₄ := exchangeShift_le hc.1 (-y)
  set ν := a * (1 - exchangeShift (1 - c) y) + b * exchangeShift c (-y)
  have hν₀ : 0 ≤ ν := add_nonneg (mul_nonneg ha (by linarith [hc.1])) (mul_nonneg hb h₃)
  have hν₁ : ν ≤ 1 := by nlinarith [hc.1, hc.2]
  have hw : Complex.equivRealProdCLM.symm (a • ((1, 0) - exchangeMap (1 - c) y) +
      b • exchangeMap c (-y)) = ν - Complex.equivRealProdCLM.symm y := by
    have habC : (a : ℂ) + b = 1 := by exact_mod_cast hab
    rw [map_add, map_smul, map_smul, Complex.equivRealProdCLM_symm_prodMk_zero_sub,
      equivRealProdCLM_symm_exchangeMap, equivRealProdCLM_symm_exchangeMap, map_neg,
      Complex.real_smul, Complex.real_smul]
    simp only [ν]
    push_cast
    linear_combination (-Complex.equivRealProdCLM.symm y) * habC
  rw [mem_thricePuncturedSphereReal_iff, hw]
  -- A point `w = ν` or `w = ν - 1` with `ν ∈ [0, 1]` has norm at most `1`.
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν₀] at hy
    linarith
  · rw [show Complex.equivRealProdCLM.symm y = ((ν - 1 : ℝ) : ℂ) by
      push_cast; linear_combination -h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)] at hy
    linarith

/-- If `u` is continuous on `S`, then so is `u ∘ Φ_c`. -/
theorem continuousOn_comp_exchangeMap {M : Type*} [TopologicalSpace M] (hc : |c| ≤ 1)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u thricePuncturedSphereReal) :
    ContinuousOn (u ∘ exchangeMap c) thricePuncturedSphereReal :=
  hu.comp (contDiff_exchangeMap (n := 0) c).continuous.continuousOn
    fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw

/-- **The loops of `u ∘ Φ_c` along an input end are those of `u`.** If `u` converges along an
input end, jointly in the height and the angle, so does `u ∘ Φ_c`, to the same limit. -/
theorem tendsto_comp_exchangeMap_comp_endChart {M : Type*} {u : ℝ × ℝ → M} {q : Puncture}
    (hq : q ≠ inf) {t : ℝ} {l : Filter M} (h : Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 t) l) :
    Tendsto ((u ∘ exchangeMap c) ∘ endChart q) (atTop ×ˢ 𝓝 t) l :=
  h.congr' <| (tendsto_fst.eventually (eventually_ge_atTop 0)).mono fun ⟨_, t⟩ hs ↦ by
    simp only [comp_apply, exchangeMap_endChart c hq hs t]

/-- **The loops of `u ∘ Φ_c` along the output end are those of `u` along the output end recentred
at `c`.** If `u` converges along the output end recentred at `c`, jointly in the height and the
angle, then `u ∘ Φ_c` converges along the output end to the same limit. -/
theorem tendsto_comp_exchangeMap_comp_endChart_inf {M : Type*} {u : ℝ × ℝ → M} {t : ℝ}
    {l : Filter M} (h : Tendsto (fun z ↦ u (endChart inf z + (c, 0))) (atBot ×ˢ 𝓝 t) l) :
    Tendsto ((u ∘ exchangeMap c) ∘ endChart inf) (atBot ×ˢ 𝓝 t) l :=
  h.congr' <| (tendsto_fst.eventually (eventually_le_atBot (-1))).mono fun ⟨_, t⟩ hs ↦ by
    simp only [comp_apply, exchangeMap_endChart_inf c hs t]

/-- If eventually in the height the circles of an input end of `u` lie in a set `A`, so do those
of `u ∘ Φ_c`. -/
theorem eventually_forall_comp_exchangeMap_endChart_mem {M : Type*} {u : ℝ × ℝ → M}
    {q : Puncture} (hq : q ≠ inf) {A : Set M}
    (h : ∀ᶠ s in atTop, ∀ t, u (endChart q (s, t)) ∈ A) :
    ∀ᶠ s in atTop, ∀ t, (u ∘ exchangeMap c) (endChart q (s, t)) ∈ A :=
  (h.and (eventually_ge_atTop 0)).mono fun s hs t ↦ by
    simpa only [comp_apply, exchangeMap_endChart c hq hs.2] using hs.1 t

/-- If eventually in the height the circles of the output end of `u` recentred at `c` lie in a
set `A`, so do the circles of the output end of `u ∘ Φ_c`. -/
theorem eventually_forall_comp_exchangeMap_endChart_inf_mem {M : Type*} {u : ℝ × ℝ → M}
    {A : Set M} (h : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t) + (c, 0)) ∈ A) :
    ∀ᶠ s in atTop, ∀ t, (u ∘ exchangeMap c) (endChart inf (-s, t)) ∈ A :=
  (h.and (eventually_ge_atTop 1)).mono fun s hs t ↦ by
    simpa only [comp_apply, exchangeMap_endChart_inf c (neg_le_neg hs.2)] using hs.1 t

/-- The `C¹` convergence through a map `f` of the circles of an input end, as for an end at a
nondegenerate orbit read in a chart, passes from `u` to `u ∘ Φ_c`: beyond the height `0` the two
agree near every point. -/
theorem eventually_forall_comp_exchangeMap_endChart_le {M W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ × ℝ → M} {q : Puncture} (hq : q ≠ inf)
    (f : M → W) {ξ : ℝ → W} {ε : ℝ}
    (h : ∀ᶠ s in atTop, ∀ t, ‖f (u (endChart q (s, t))) - ξ t‖ +
      ‖fderiv ℝ (f ∘ u ∘ endChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    ∀ᶠ s in atTop, ∀ t, ‖f ((u ∘ exchangeMap c) (endChart q (s, t))) - ξ t‖ +
      ‖fderiv ℝ (f ∘ (u ∘ exchangeMap c) ∘ endChart q) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  refine (h.and (eventually_gt_atTop 0)).mono fun s hs t ↦ ?_
  have heq : f ∘ (u ∘ exchangeMap c) ∘ endChart q =ᶠ[𝓝 (s, t)] f ∘ u ∘ endChart q := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs.2] with ⟨_, t'⟩ hw
    simp only [comp_apply, exchangeMap_endChart c hq (le_of_lt hw) t']
  rw [heq.fderiv_eq, comp_apply, exchangeMap_endChart c hq hs.2.le]
  exact hs.1 t

/-- The `C¹` convergence through a map `f` of the circles of the output end of `u` recentred at
`c`, as for an end at a nondegenerate orbit read in a chart, gives that of the circles of the
output end of `u ∘ Φ_c`: beyond the height `1` the two agree near every point. -/
theorem eventually_forall_comp_exchangeMap_endChart_inf_le {M W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ × ℝ → M} (f : M → W) {ξ : ℝ → W} {ε : ℝ}
    (h : ∀ᶠ s in atTop, ∀ t, ‖f (u (endChart inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ f (u (endChart inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    ∀ᶠ s in atTop, ∀ t, ‖f ((u ∘ exchangeMap c) (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ f ((u ∘ exchangeMap c) (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  refine (h.and (eventually_gt_atTop 1)).mono fun s hs t ↦ ?_
  have heq : (fun w : ℝ × ℝ ↦ f ((u ∘ exchangeMap c) (endChart inf (-w.1, w.2)))) =ᶠ[𝓝 (s, t)]
      fun w ↦ f (u (endChart inf (-w.1, w.2) + (c, 0))) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs.2] with w hw
    rw [comp_apply, exchangeMap_endChart_inf c (neg_le_neg (le_of_lt hw))]
  rw [heq.fderiv_eq, comp_apply, exchangeMap_endChart_inf c (neg_le_neg hs.2.le)]
  exact hs.1 t

/-! ### Transport of integrals along `Φ_c` -/

/-- A density is integrable over the image of a measurable set under `Φ_c` if and only if the
density pulled back along `Φ_c` is integrable over the set. -/
theorem integrableOn_image_exchangeMap_iff (hc : |c| ≤ 1) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) {g g' : ℝ × ℝ → ℝ}
    (hg' : ∀ w ∈ s, g' w = (fderiv ℝ (exchangeMap c) w).det * g (exchangeMap c w)) :
    IntegrableOn g (exchangeMap c '' s) ↔ IntegrableOn g' s := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hd (w : ℝ × ℝ) : DifferentiableAt ℝ (exchangeMap c) w :=
    (contDiff_exchangeMap c).differentiable two_ne_zero w
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun w _ ↦ (hd w).hasFDerivAt.hasFDerivWithinAt) (injective_exchangeMap hc).injOn g]
  refine integrableOn_congr_fun (fun w hw ↦ ?_) hs
  rw [abs_of_nonneg (det_fderiv_exchangeMap_nonneg hc w), smul_eq_mul, hg' w hw]

/-- Integrability over the image of a measurable set under `Φ_c` transfers to the density
pulled back along `Φ_c`. -/
theorem integrableOn_of_integrableOn_image_exchangeMap (hc : |c| ≤ 1)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {g g' : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g (exchangeMap c '' s))
    (hg' : ∀ w ∈ s, g' w = (fderiv ℝ (exchangeMap c) w).det * g (exchangeMap c w)) :
    IntegrableOn g' s :=
  (integrableOn_image_exchangeMap_iff hc hs hg').1 hg

section Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- If `u` is `C^n` on `S`, then so is `u ∘ Φ_c`. -/
theorem contMDiffOn_comp_exchangeMap (hc : |c| ≤ 1) {n : ℕ∞}
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ exchangeMap c) thricePuncturedSphereReal :=
  hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
    fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw

/-- If `u` is `C¹` on `S`, then it is differentiable at the image under `Φ_c` of every point of
`S`. -/
theorem mdifferentiableAt_exchangeMap (hc : |c| ≤ 1)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    {w : ℝ × ℝ} (hw : w ∈ thricePuncturedSphereReal) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (exchangeMap c w) :=
  have hS := (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  ((hu.mdifferentiableOn one_ne_zero) _ hS).mdifferentiableAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hS)

end Manifold

/-! ### Pulling back a cylindrical perturbation with recentred output end -/

section Cylindrical

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-- **Recentring a cylindrical perturbation.** Let `K` be a perturbation which is `C¹` over `S` and
`H_q(t) dt` beyond the height `T₀` of the input ends and of the output end recentred at `c`,
`|c| ≤ 1`. Its pullback along `Φ_c` is a perturbation `K₀` which is `C¹` over `S` and `H_q(t) dt`
beyond the height `max T₀ 2` of all three ends in their usual position. -/
theorem exists_perturbationPullback_exchangeMap_eq (hc : |c| ≤ 1)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q ≠ inf, ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ w x, T₀ ≤ -(inf.endCoord w).re →
      K (w + c) x = H inf (inf.endCoord w).im x • inf.endAngularForm w) :
    ∃ K₀ : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v y x, perturbationPullback (exchangeMap c)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
          K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
          (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x v) (z, x)) ∧
      ∀ q w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
        K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w := by
  have hL (L : ℂ →L[ℝ] ℝ) (v : ℝ × ℝ) :
      L (Complex.equivRealProdCLM.symm v) = v.1 * L 1 + v.2 * L Complex.I := by
    simpa using L.apply_eq_re_smul_one_add_im_smul_I (Complex.equivRealProdCLM.symm v)
  refine ⟨fun w x ↦
    (K (Complex.equivRealProdCLM.symm (exchangeMap c (Complex.equivRealProdCLM w))) x).comp
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((fderiv ℝ (exchangeMap c) (Complex.equivRealProdCLM w)).comp
          (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))),
    fun v y x ↦ by simp [perturbationPullback_apply, ← hL],
    fun z hz x v ↦ ?_, fun q w x hw ↦ ?_⟩
  · -- The pullback is bilinear in `K ∘ Φ_c` and `dΦ_c`, which are both `C¹`.
    have hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
        (fun p : (ℝ × ℝ) × M ↦ (exchangeMap c p.1, p.2)) :=
      ((contDiff_exchangeMap (n := 1) c).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) 1
        (fun p : (ℝ × ℝ) × M ↦ fderiv ℝ (exchangeMap c) p.1 (Complex.equivRealProdCLM v)) :=
      (((contDiff_exchangeMap (n := 2) c).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).contMDiff.comp contMDiff_fst
    have hcomp (v : ℂ) := (hK (exchangeMap c z)
      ((exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz) x v).comp (z, x)
        hΦ.contMDiffAt
    have h := ((contDiff_fst.contMDiff.comp hd).contMDiffAt.smul (hcomp 1)).add
      ((contDiff_snd.contMDiff.comp hd).contMDiffAt.smul (hcomp Complex.I))
    refine h.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
    simp [uncurry, hL]
  · have hw₂ : 2 ≤ q.endSign * (q.endCoord w).re := (le_max_right _ _).trans hw
    have hpos : (positiveEndCoord q (Complex.equivRealProdCLM w)).1 =
        q.endSign * (q.endCoord w).re := by
      rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
    rcases eq_or_ne q inf with rfl | hq
    · -- Near the point `Φ_c` is the translation by `c`.
      have hΦ := exchangeMap_eventuallyEq_add_of_one_lt (c := c) (y := Complex.equivRealProdCLM w)
        (by linarith)
      rw [endSign_inf, neg_one_mul] at hw
      beta_reduce
      rw [← hKH' w x ((le_max_left _ _).trans hw), hΦ.fderiv_eq, hΦ.eq_of_nhds, fderiv_add_const,
        TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
        ContinuousLinearEquiv.symm_apply_apply]
      ext v
      simp
    · -- Near the point `Φ_c` is the identity.
      have hΦ := exchangeMap_eventuallyEq_id_of_pos hq (c := c) (z := Complex.equivRealProdCLM w)
        (by linarith)
      beta_reduce
      rw [← hKH q hq w x ((le_max_left _ _).trans hw), hΦ.fderiv_eq, hΦ.eq_of_nhds,
        id_eq, ContinuousLinearEquiv.symm_apply_apply]
      ext v
      simp

end Cylindrical

end Floer

namespace SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {c : ℝ}

variable {K₁ K₀ : ℂ → M → ℂ →L[ℝ] ℝ}

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- **Pulling back along `Φ_c` multiplies the energy density by the Jacobian.** Let `K₁` be a
datum which is `C¹` over `S` and whose pullback along `Φ_c` is `K₀`, as in
`TauCeti.Floer.perturbationPullback_exchangeMap_of_eq`. At points of `S` the energy density of
`u ∘ Φ_c` for `K₀` is `det dΦ_c` times that of `u` for `K₁` at the image point. -/
theorem floerEnergyDensity_comp_exchangeMap (ω : SmoothTwoForm I M)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x))
    (hpull : ∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v))
    (hc : |c| ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {w : ℝ × ℝ}
    (hw : w ∈ thricePuncturedSphereReal) :
    ω.floerEnergyDensity
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ exchangeMap c) w =
      (fderiv ℝ (exchangeMap c) w).det * ω.floerEnergyDensity
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (exchangeMap c w) := by
  have hS := (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  rw [← (perturbationPullback_exchangeMap_stdComplexLine hpull).1,
    ← (perturbationPullback_exchangeMap_stdComplexLine hpull).2]
  exact ω.floerEnergyDensity_perturbationPullback
    ((contDiff_exchangeMap c).differentiable two_ne_zero w)
    (mdifferentiableAt_exchangeMap hc hu hw)
    (mdifferentiableAt_target_of_contMDiffAt (hK _ hS _) one_ne_zero _)
    (mdifferentiableAt_target_of_contMDiffAt (hK _ hS _) one_ne_zero _)

/-- **Energy is invariant under `Φ_c`.** For a datum `K₁` which is `C¹` over `S` and whose
pullback along `Φ_c` is `K₀`, the energy of `u` for `K₁` over the image under `Φ_c` of a
measurable part `s` of `S` is the energy of `u ∘ Φ_c` for `K₀` over `s`, for a manifold
target. -/
theorem integral_floerEnergyDensity_image_exchangeMap (ω : SmoothTwoForm I M)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x))
    (hpull : ∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v))
    (hc : |c| ≤ 1) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsS : s ⊆ thricePuncturedSphereReal) :
    ∫ z in exchangeMap c '' s, ω.floerEnergyDensity
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ z in s, ω.floerEnergyDensity
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
        (u ∘ exchangeMap c) z := by
  have hS {w : ℝ × ℝ} (hw : w ∈ s) : exchangeMap c w ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 (hsS hw)
  rw [ω.integral_floerEnergyDensity_image hs (injective_exchangeMap hc).injOn
    (fun w _ ↦ (contDiff_exchangeMap c).differentiable two_ne_zero w)
    (fun w _ ↦ det_fderiv_exchangeMap_nonneg hc w)
    (fun w hw ↦ mdifferentiableAt_exchangeMap hc hu (hsS hw))
    (fun w hw ↦ mdifferentiableAt_target_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _)
    (fun w hw ↦ mdifferentiableAt_target_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _),
    (perturbationPullback_exchangeMap_stdComplexLine hpull).1,
    (perturbationPullback_exchangeMap_stdComplexLine hpull).2]

/-- **Symplectic area is invariant under `Φ_c`.** The symplectic area of `u` over the image under
`Φ_c` of a measurable part `s` of `S` is that of `u ∘ Φ_c` over `s`. -/
theorem integral_area_image_exchangeMap (ω : SmoothTwoForm I M) (hc : |c| ≤ 1)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsS : s ⊆ thricePuncturedSphereReal) :
    ∫ z in exchangeMap c '' s,
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) =
      ∫ z in s,
        (SmoothBundleForm.eval₂ ω ((u ∘ exchangeMap c) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineImag) : ℝ) :=
  ω.integral_eval₂_mfderiv_stdComplexLine_image hs (injective_exchangeMap hc).injOn
    (fun w _ ↦ (contDiff_exchangeMap c).differentiable two_ne_zero w)
    (fun w _ ↦ det_fderiv_exchangeMap_nonneg hc w)
    (fun _ hw ↦ mdifferentiableAt_exchangeMap hc hu (hsS hw))

/-- **Integrability of the symplectic area density transfers along `Φ_c`.** The symplectic area
density of `u` is integrable over the image under `Φ_c` of a measurable part `s` of `S` if and
only if that of `u ∘ Φ_c` is integrable over `s`. -/
theorem integrableOn_area_image_exchangeMap_iff (ω : SmoothTwoForm I M) (hc : |c| ≤ 1)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsS : s ⊆ thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (exchangeMap c '' s) ↔
      IntegrableOn (fun z ↦
        (SmoothBundleForm.eval₂ ω ((u ∘ exchangeMap c) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z stdComplexLineImag) : ℝ)) s :=
  integrableOn_image_exchangeMap_iff hc hs fun w hw ↦ ω.eval₂_mfderiv_comp_stdComplexLine
    ((contDiff_exchangeMap c).differentiable two_ne_zero w)
    (mdifferentiableAt_exchangeMap hc hu (hsS hw))

/-- **The symplectic area density stays integrable along `Φ_c`.** If the symplectic area density
`ω(∂_s u, ∂_t u)` of a map `u` which is `C¹` on `S` is integrable over `S`, then so is that of
`u ∘ Φ_c`. -/
theorem integrableOn_area_comp_exchangeMap (ω : SmoothTwoForm I M) (hc : |c| ≤ 1)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.val ((u ∘ exchangeMap c) z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ exchangeMap c) z (0, 1)])
      thricePuncturedSphereReal := by
  simpa only [eval₂_mfderiv_stdComplexLine ω] using
    (ω.integrableOn_area_image_exchangeMap_iff hc hu
      isOpen_thricePuncturedSphereReal.measurableSet subset_rfl).1
      (by simpa only [eval₂_mfderiv_stdComplexLine ω,
        image_exchangeMap_thricePuncturedSphereReal hc] using hA)

/-- **Integrated curvature is invariant under `Φ_c`.** For a datum `K₁` which is `C¹` over `S`
and whose pullback along `Φ_c` is `K₀`, the integrated curvature of `K₁` along `u` over the image
under `Φ_c` of a measurable part `s` of `S` is that of `K₀` along `u ∘ Φ_c` over `s`. -/
theorem integral_hamiltonianCurvature_image_exchangeMap (ω : SmoothTwoForm I M)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x))
    (hpull : ∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v))
    (hc : |c| ≤ 1) (u : ℝ × ℝ → M) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsS : s ⊆ thricePuncturedSphereReal) :
    ∫ z in exchangeMap c '' s, ω.hamiltonianCurvature
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) =
      ∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
        z ((u ∘ exchangeMap c) z) := by
  have hS {w : ℝ × ℝ} (hw : w ∈ s) : exchangeMap c w ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 (hsS hw)
  rw [ω.integral_hamiltonianCurvature_image hs (injective_exchangeMap hc).injOn
    (fun w _ ↦ (contDiff_exchangeMap c).contDiffAt)
    (fun w _ ↦ det_fderiv_exchangeMap_nonneg hc w)
    (fun w hw ↦ differentiableAt_domain_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _)
    (fun w hw ↦ differentiableAt_domain_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _)
    (fun w hw ↦ mdifferentiableAt_target_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _)
    (fun w hw ↦ mdifferentiableAt_target_of_contMDiffAt (hK _ (hS hw) _) one_ne_zero _),
    (perturbationPullback_exchangeMap_stdComplexLine hpull).1,
    (perturbationPullback_exchangeMap_stdComplexLine hpull).2]
  simp only [comp_apply]

/-- **Integrability of the curvature transfers along `Φ_c`.** For a datum `K₁` which is `C¹` over
`S` and whose pullback along `Φ_c` is `K₀`, if the curvature of `K₀` along `u ∘ Φ_c` is integrable
over a measurable part `s` of `S`, then the curvature of `K₁` along `u` is integrable over the
image of `s` under `Φ_c`. -/
theorem integrableOn_hamiltonianCurvature_image_exchangeMap (ω : SmoothTwoForm I M)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K₁ p.1 p.2) (Complex.equivRealProdCLM.symm z, x))
    (hpull : ∀ v y x, perturbationPullback (exchangeMap c)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) v y x =
        K₀ (Complex.equivRealProdCLM.symm y) x (Complex.equivRealProdCLM.symm v))
    (hc : |c| ≤ 1) (u : ℝ × ℝ → M) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsS : s ⊆ thricePuncturedSphereReal)
    (hint : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      z ((u ∘ exchangeMap c) z)) s) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) (exchangeMap c '' s) := by
  refine (integrableOn_image_exchangeMap_iff hc hs fun w hw ↦ ?_).2 hint
  have hS := (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 (hsS hw)
  rw [← (perturbationPullback_exchangeMap_stdComplexLine hpull).1,
    ← (perturbationPullback_exchangeMap_stdComplexLine hpull).2]
  exact ω.hamiltonianCurvature_perturbationPullback (contDiff_exchangeMap c).contDiffAt
    (differentiableAt_domain_of_contMDiffAt (hK _ hS _) one_ne_zero _)
    (differentiableAt_domain_of_contMDiffAt (hK _ hS _) one_ne_zero _)
    (mdifferentiableAt_target_of_contMDiffAt (hK _ hS _) one_ne_zero _)
    (mdifferentiableAt_target_of_contMDiffAt (hK _ hS _) one_ne_zero _)

end SmoothTwoForm

end TauCeti
