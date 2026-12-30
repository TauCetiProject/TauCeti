/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The end chart of the pair of pants as a band chart for restriction

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev
space `W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the
cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight`), and the operators of the cylinders glued
into its ends on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). A section of `S` is read
in the positive end chart `φ'_q` of an end `q` (`TauCeti.Floer.positiveEndChart`) by the
restriction along a conformal band chart (`TauCeti.ConformalBandChart.restrictH1`), which needs a
lower bound on the weighted conformal scale `r √ρ` on the support of the cutoff.

The chart `φ'_q` maps the band `ℝ × [0, 1)` onto the plane with the center `c_q` of the end
removed, with conformal scale `r = 2π |w - c_q|`. Since the cylindrical weight is at least
`|w - c_q|⁻²`, the weighted conformal scale `r √ρ` is at least `2π` everywhere
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`), in
particular at least `1`
(`TauCeti.Floer.one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). The kernel bound
for long necks
(`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`) and the
pre-gluing error estimate use this bound. So the `t`-derivative of a map in the cylindrical metric
is at most `1 / 2π` times its derivative read in the end chart
(`TauCeti.Floer.norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div`), and
its whole derivative in the cylindrical metric is at most `1 / π` times its derivative read in the
end chart (`TauCeti.Floer.inv_sqrt_cylindricalWeight_mul_norm_fderiv_le_div_pi`). Hence a map
which is `C¹` on `S` and whose readings in the end charts have bounded derivative far out has
bounded derivative in the cylindrical metric
(`TauCeti.Floer.exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le`). In the same way, a
family `G(z, x)` which far out on every end depends only on `t` and `x` is bounded, with bounded
gradient in the cylindrical metric, along such a map with values in a compact set
(`TauCeti.Floer.exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq`).
Conversely `ρ r² ≤ 20π²` on the part `s ≥ 0` of the end, so `r √ρ ≤ 5π` there
(`TauCeti.Floer.positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi`), and a
derivative bounded by `B` in the metric is bounded by `10π B` in the end chart
(`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`).

Together the two bounds read a function `Φ` on the neck `N = [R - 1, R + 1] × [0, 1]` of the
strip, `R ≥ 1`, back on `S`: if `g` is `λ⁻¹ 1_N Φ` in the band coordinates of the end `q` and
`‖Φ‖ ≤ c` on `N`, then `ρ^(-1/2) g` lies in `Lᵖ(S, ρ ds dt)` with norm at most
`(40π²)^(1/p) c / (2π)`
(`TauCeti.Floer.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`), as the
pre-gluing error estimates need.

Far out on an end, `r √ρ` has a limit, uniformly in the angular coordinate: `2π` on the input ends
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`), where
the weight is dominated by `|w - c_q|⁻²`, and `2π √2` on the output end
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`), where
`r √ρ = 2π √(|w|² ρ(w))` and `|w|² ρ(w)` tends to `2`
(`TauCeti.Floer.tendsto_normSq_mul_cylindricalWeight_add`). The `W^{1,p}` jet coefficient of the
transfer along the chart is `(r √ρ) ^ (2 / p - 1)` times that of the `W^{1,2}` transfer
(`TauCeti.ConformalBandChart.areaTransferCoeff`), so these limits turn comparisons of the ends of
operators on `W^{1,2}` into comparisons on `W^{1,p}`.

The output end recentred at `c`, `ζ ↦ φ'_∞(ζ) + (c, 0)`, is the translate by `(c, 0)` of the band
chart of the output end (`TauCeti.Floer.positiveEndBandChart_translate_chart`), with the same
conformal scale `r`. For `|c| ≤ 1`, on the part `s ≥ 0`, the weighted conformal scale is at least
`π` (`TauCeti.Floer.pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight`), and
for `0 ≤ c ≤ 1` it satisfies `ρ r² ≤ 160π²`
(`TauCeti.Floer.cylindricalWeight_positiveEndBandChart_translate_chart_mul_sq_scale_le`): the
weight changes by at most a factor `8` under the translation
(`TauCeti.Floer.cylindricalWeight_add_le`). So `r √ρ ≤ 13π` there (in the namespace
`TauCeti.Floer`,
`positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi`), and a
derivative bounded by `B` in the metric is bounded by `26π B` in the recentred end chart
(`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_inf_add_le`). Far out, the weight and its
translate have a ratio tending to `1`
(`TauCeti.Floer.tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add`), so `r √ρ` tends to
`2π √2` along the recentred end as along the output end itself (in the namespace `TauCeti.Floer`,
`tendsto_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator through its cylindrical
  ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The end chart as a chart for the restriction -/

section Chart

/-- The product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_q(ζ)` is at least `2π`. -/
theorem two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    2 * π ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply]
  calc 2 * π = 2 * π * d * d⁻¹ := by field_simp
    _ ≤ 2 * π * d * √(cylindricalWeight (positiveEndChart q ζ)) :=
      mul_le_mul_of_nonneg_left hρ (by positivity)

/-- On the part `s ≥ 0` of the end `q`, the product `r √ρ(w)` of the conformal scale of the end
chart at `ζ` and the square root of the cylindrical weight at `w = φ'_q(ζ)` is at most `5π`, since
`ρ r² ≤ 20π²` there. -/
theorem positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi (q : Puncture)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) ≤ 5 * π := by
  refine (positiveEndBandChart q).scale_mul_sqrt_le_of_mul_sq_le (by positivity) ?_
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart]
  nlinarith [cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q hζ, Real.pi_pos]

/-- On the whole end `q`, the conformal scale of the positive end chart and the cylindrical weight
satisfy `r √ρ ≥ 1`, read through the positive end chart as a band chart: indeed `r √ρ ≥ 2π`
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). -/
theorem one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    1 ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  linarith [Real.two_le_pi, two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]

/-- **The `t`-derivative in the cylindrical metric, read in an end chart.** At the point
`φ'_q(ζ)` of the end `q`, the derivative of any map `w` in the direction `(0, 1)`, measured in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, is at most `1 / 2π` times the derivative
of `w ∘ φ'_q` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div (q : Puncture)
    (w : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ w (positiveEndChart q ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by
  have h := (positiveEndBandChart q).norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div w ζ
    (Real.sqrt_nonneg (cylindricalWeight ((positiveEndBandChart q).chart ζ)))
  have hρ := two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  rw [positiveEndBandChart_chart] at h hρ
  exact h.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hρ)

/-- **Gradients in the cylindrical metric, read in the end charts.** For a map `w` differentiable at
the point `z = φ'_q(ζ)` of the positive end chart of an end `q`, the derivative of `w` at `z`,
measured in the cylindrical metric `ρ |dw|²` of the pair of pants, is at most `1 / π` times the
derivative of `w ∘ φ'_q` at `ζ`: `ρ(z)^(-1/2) ‖dw(z)‖ ≤ ‖d(w ∘ φ'_q)(ζ)‖ / π`. -/
theorem inv_sqrt_cylindricalWeight_mul_norm_fderiv_le_div_pi (q : Puncture) {w : ℝ × ℝ → V}
    {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) :
    (√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ * ‖fderiv ℝ w (positiveEndChart q ζ)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / π := by
  have h := (positiveEndBandChart q).norm_inv_smul_fderiv_le_two_mul_norm_fderiv_comp_chart_div
    (w := w) (ζ := ζ) (by rwa [positiveEndBandChart_chart])
    (Real.sqrt_nonneg (cylindricalWeight ((positiveEndBandChart q).chart ζ)))
  have hπ := two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  rw [positiveEndBandChart_chart] at h hπ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h
  calc _ ≤ _ := h
    _ ≤ 2 * ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by gcongr
    _ = _ := by field_simp

/-- **A bounded derivative on the ends is a bounded derivative in the cylindrical metric.** Let `u`
be `C¹` on the pair of pants `S = ℂ ∖ {0, 1}`, with the derivative of its reading `u ∘ φ'_r` in the
positive end chart of every end `r` bounded beyond some height. Then `ρ^(-1/2) ‖du‖` is bounded on
`S`, for the cylindrical weight `ρ`. -/
theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hub : ∀ r, ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ C := by
  choose b C hC using hub
  obtain ⟨T, hT⟩ := (finite_range b).bddAbove
  -- Below the height `T` the maps live on a compact part of `S`.
  obtain ⟨C₀, hC₀⟩ := (isCompact_preimage_truncation T).exists_bound_of_continuousOn
    (((isWeight_cylindricalWeight.continuousOn.sqrt.inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz)).ne').smul
        (hu.continuousOn_fderiv_of_isOpen isOpen_thricePuncturedSphereReal le_rfl)).mono
          (preimage_truncation_subset_thricePuncturedSphereReal T))
  obtain ⟨C₁, hC₁⟩ := (finite_range C).bddAbove
  refine ⟨max C₀ (C₁ / π), fun z hz ↦ ?_⟩
  by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T
  · exact (hC₀ z hzT).trans (le_max_left _ _)
  -- Beyond it, the derivative is read in the end chart, whose weighted scale is at least `2π`.
  obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  set ζ := endBandCoord r z
  have hzζ : positiveEndChart r ζ = z :=
    positiveEndChart_endBandCoord r (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
  have hζ : b r ≤ ζ.1 := by
    rw [show ζ.1 = (positiveEndCoord r z).1 by simp only [ζ, endBandCoord_apply]]
    exact (hT ⟨r, rfl⟩).trans hr.le
  have hD : ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C₁ := (hC r ζ hζ).trans (hC₁ ⟨r, rfl⟩)
  have h := inv_sqrt_cylindricalWeight_mul_norm_fderiv_le_div_pi r (w := u) (ζ := ζ) (by
    rw [hzζ]
    exact (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt
      one_ne_zero)
  rw [hzζ] at h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (h.trans (by gcongr)).trans (le_max_right _ _)

/-- **Coefficients along a map of the pair of pants are bounded with bounded gradient.** Let
`G(z, x)` be a `C¹` family over the pair of pants `S = ℂ ∖ {0, 1}`, which beyond `T₀` in the
positive end chart of every end `r` is `G_r(t, x)`. Let `u` be a `C¹` map of `S` into a compact set,
with bounded derivatives far out in the positive end charts. Then `z ↦ G(z, u z)` is bounded on `S`,
and its gradient is bounded in the cylindrical metric. -/
theorem exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : Set V}
    {G : ℝ × ℝ → V → W} {Ge : Puncture → ℝ → V → W} {T₀ : ℝ}
    (hG : ContDiffOn ℝ 1 (uncurry G) (thricePuncturedSphereReal ×ˢ univ))
    (hGe : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → G (positiveEndChart r ζ) = Ge r ζ.2) (hB : IsCompact B)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huB : MapsTo u thricePuncturedSphereReal B)
    (hub : ∀ r, ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (u ∘ positiveEndChart r) ζ‖ ≤ C) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖G z (u z)‖ ≤ C ∧
      ‖fderiv ℝ (fun z ↦ G z (u z)) z‖ ≤ C * √(cylindricalWeight z) := by
  have hGu : ContDiffOn ℝ 1 (fun z ↦ G z (u z)) thricePuncturedSphereReal :=
    hG.comp (contDiffOn_id.prodMk hu) fun _ hz ↦ ⟨hz, mem_univ _⟩
  have hge (r : Puncture) : ContDiff ℝ 1 (uncurry (Ge r)) :=
    contDiff_uncurry_of_forall_positiveEndChart_eq hG (hGe r)
  choose M hM using fun r ↦ (periodic_of_forall_positiveEndChart_eq r
    (hGe r)).exists_forall_norm_le_and_norm_fderiv_uncurry_le_of_isCompact one_ne_zero (hge r) hB
  choose b C hC using hub
  -- On the ends `G(z, u z)` is `G_r(t, u)`, so the chain rule bounds its derivative.
  have hend (r : Puncture) : ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 →
      ‖fderiv ℝ ((fun z ↦ G z (u z)) ∘ positiveEndChart r) ζ‖ ≤ C := by
    refine ⟨max (b r) (max T₀ 0 + 1), M r * max 1 (C r), fun ζ hζ ↦ ?_⟩
    have hζ₁ : max T₀ 0 < ζ.1 := (lt_add_one _).trans_le ((le_max_right _ _).trans hζ)
    have hS : positiveEndChart r ζ ∈ thricePuncturedSphereReal :=
      positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ₁)
    have hd : HasFDerivAt (u ∘ positiveEndChart r) (fderiv ℝ (u ∘ positiveEndChart r) ζ) ζ :=
      (((hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).comp ζ
        (contDiff_positiveEndChart r 1).contDiffAt).differentiableAt one_ne_zero).hasFDerivAt
    have heq : (fun z ↦ G z (u z)) ∘ positiveEndChart r =ᶠ[𝓝 ζ]
        fun ζ ↦ uncurry (Ge r) (ζ.2, (u ∘ positiveEndChart r) ζ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        ((le_max_left T₀ 0).trans_lt hζ₁)] with η hη
      simp only [comp_apply, hGe r η hη.le, uncurry_apply_pair]
    have hcomp := (((hge r).differentiable one_ne_zero)
      (ζ.2, (u ∘ positiveEndChart r) ζ)).hasFDerivAt.comp ζ (hasFDerivAt_snd.prodMk hd)
    rw [heq.fderiv_eq, ← comp_def (uncurry (Ge r)), hcomp.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM r _ _ (huB hS)).2 ?_
      (norm_nonneg _) ((norm_nonneg _).trans (hM r 0 _ (huB hS)).1))
    exact (ContinuousLinearMap.opNorm_prod _ _).trans_le (max_le_max
      (ContinuousLinearMap.norm_snd_le ..) (hC r ζ ((le_max_left _ _).trans hζ)))
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hGu hend
  -- Below the height `T₀` the values lie over a compact part of `S`.
  obtain ⟨C₀, hC₀⟩ := (isCompact_preimage_truncation T₀).exists_bound_of_continuousOn
    (hGu.continuousOn.mono (preimage_truncation_subset_thricePuncturedSphereReal T₀))
  obtain ⟨C₂, hC₂⟩ := (finite_range M).bddAbove
  refine ⟨max C₁ (max C₀ C₂), fun z hz ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_right _ _)
    by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T₀
    · exact (hC₀ z hzT).trans (le_max_left _ _)
    obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
    have hzζ : positiveEndChart r (endBandCoord r z) = z :=
      positiveEndChart_endBandCoord r
        (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
    have h := hGe r (endBandCoord r z) (by rw [endBandCoord_apply]; exact hr.le)
    rw [hzζ] at h
    rw [h]
    exact ((hM r _ _ (huB hz)).1.trans (hC₂ ⟨r, rfl⟩)).trans (le_max_right _ _)
  · have h := hC₁ z hz
    have hρ := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_comm] at h
    exact h.trans (by gcongr; exact le_max_left _ _)

/-- **The derivative in an end chart is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ'_q(ζ)` of the end `q`, with `ζ.1 ≥ 0`, is at most `B` in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, then the derivative of `w ∘ φ'_q` at `ζ`
is at most `10π B`. -/
theorem norm_fderiv_comp_positiveEndChart_le (q : Puncture) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
      fderiv ℝ w (positiveEndChart q ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  have h := (positiveEndBandChart q).norm_fderiv_comp_chart_le (ζ := ζ) (B := B)
    (by rwa [positiveEndBandChart_chart]) (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)
    (by rwa [positiveEndBandChart_chart])
  have hρr := positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi q hζ
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale] at h hρr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  calc _ ≤ _ := h
    _ ≤ 2 * B * (5 * π) := by gcongr
    _ = 10 * π * B := by ring

end Chart

/-! ### Reading a neck function back in `Lᵖ` of the cylindrical metric -/

/-- **Reading a neck function back on `S`, in `Lᵖ` of the cylindrical metric.** Let `Φ` be
continuous on the neck `N = [R - 1, R + 1] × [0, 1]` of the strip, with `R ≥ 1`, and bounded there
by `c`. If a function `g` on `S` is almost everywhere `λ⁻¹ 1_N Φ` read in the band coordinates of
the end `q`, then for every exponent `p` and the cylindrical weight `ρ`, `ρ^(-1/2) g` lies in
`Lᵖ(S, ρ ds dt)` with norm at most `(40π²)^(1/p) c / (2π)`. -/
theorem memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator (q : Puncture)
    {Φ : ℝ × ℝ → V} {R c : ℝ} (hR : 1 ≤ R)
    (hΦ : ContinuousOn Φ (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖Φ ζ‖ ≤ c) {g : ℝ × ℝ → V}
    (hg : g =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator Φ (endBandCoord q z)) (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
        (40 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)) := by
  -- On the neck, `s ≥ 0`, where `2π ≤ λ √ρ` and `ρ λ² ≤ 20π²` for the cylindrical weight `ρ`.
  have h :=
    ConformalBandChart.memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck
    (positiveEndBandChart q) measurable_cylindricalWeight.aemeasurable (a := 2 * π)
    (b := 20 * π ^ 2) (by positivity)
    (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
    (fun ζ hζ ↦ by
      simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
        cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q
          (by linarith [hζ.1.1] : (0 : ℝ) ≤ ζ.1))
    (hΦ.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) hc
    (by simpa only [positiveEndBandChart_scale, positiveEndBandChart_bandCoord] using hg) p
  rwa [show 2 * (20 * π ^ 2) = 40 * π ^ 2 by ring] at h

/-! ### The conformal factor far out on an end -/

section Limit

/-- **The conformal factor on an input end.** Far out on an input end `q ≠ ∞`, the weighted
conformal scale `r √ρ` of the end chart, the conformal factor of the cylindrical metric
`ρ (ds² + dt²)` read in the chart, tends to `2π`, uniformly in the angular coordinate. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf {q : Puncture}
    (hq : q ≠ inf) :
    Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π)) := by
  simp_rw [positiveEndBandChart_scale, positiveEndBandChart_chart,
    positiveEndChartScale_mul_sqrt_cylindricalWeight]
  have hw := tendsto_equivRealProdCLM_symm_positiveEndChart_of_ne_inf hq
  -- Writing `w` for the point of the end, `d² ρ` is `1` plus the ratio of the squared distances to
  -- the center of the end and to the other input, which tends to `0`.
  suffices h : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) -
      q.endCenter‖ ^ 2 * cylindricalWeight (positiveEndChart q ζ)) (comap Prod.fst atTop) (𝓝 1) by
    simpa using (h.sqrt).const_mul (2 * π)
  cases q with
  | inf => exact absurd rfl hq
  | zero =>
    have hl : Tendsto (fun ζ ↦ 1 + ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ)‖ ^ 2 /
        ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ) - 1‖ ^ 2)
          (comap Prod.fst atTop) (𝓝 1) := by
      simp only [endCenter_zero] at hw
      simpa using tendsto_const_nhds.add ((hw.norm.pow 2).div ((hw.sub_const 1).norm.pow 2)
        (by norm_num))
    refine hl.congr fun ζ ↦ ?_
    have h0 := equivRealProdCLM_symm_positiveEndChart_ne_zero (q := zero) (by decide) ζ
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      endCenter_zero, sub_zero]
    field_simp
  | one =>
    have hl : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart one ζ) - 1‖ ^ 2 /
        ‖Complex.equivRealProdCLM.symm (positiveEndChart one ζ)‖ ^ 2 + 1)
          (comap Prod.fst atTop) (𝓝 1) := by
      simp only [endCenter_one] at hw
      simpa using ((hw.sub_const 1).norm.pow 2).div (hw.norm.pow 2) (by norm_num) |>.add
        tendsto_const_nhds
    refine hl.congr fun ζ ↦ ?_
    have h1 := sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)
    rw [endCenter_one] at h1
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      endCenter_one]
    field_simp

/-- **The conformal factor on the output end.** Far out on the output end `∞`, the weighted
conformal scale `r √ρ` of the end chart, the conformal factor of the cylindrical metric
`ρ (ds² + dt²)` read in the chart, tends to `2π √2`, uniformly in the angular coordinate: near
`∞` the cylindrical weight `|w|⁻² + |w - 1|⁻²` is about `2 |w|⁻²`. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf :
    Tendsto (fun ζ ↦ (positiveEndBandChart inf).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart inf).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π * √2)) := by
  simp_rw [positiveEndBandChart_scale, positiveEndBandChart_chart,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight]
  refine Tendsto.const_mul (2 * π) ?_
  -- The point of the end tends to `∞`, where `|w|² ρ(w) → 2`.
  have h := tendsto_norm_atTop_iff_cobounded.1
    tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf
  exact (tendsto_normSqMulCylindricalWeight_cobounded.comp h).sqrt

end Limit

/-! ### The recentred output end -/

section Recentred

/-- The translate by `v` of the band chart of the end `q` is the end chart translated by `v`,
`ζ ↦ φ'_q(ζ) + v`. -/
theorem positiveEndBandChart_translate_chart (q : Puncture) (v : ℝ × ℝ) :
    ((positiveEndBandChart q).translate v).chart = fun ζ ↦ positiveEndChart q ζ + v := by
  ext1 ζ
  rw [ConformalBandChart.translate_chart, positiveEndBandChart_chart]

/-- **The weighted scale of the recentred output end is bounded below.** For `|c| ≤ 1`, on the
part `s ≥ 0` of the output end recentred at `c`, the product `r √ρ` of the conformal scale of the
translated band chart and the square root of the cylindrical weight is at least `π`: `r = 2π |w|`
for `w = φ'_∞(ζ)`, and `√ρ(w + c) ≥ (2 |w|)⁻¹`. -/
theorem pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight {c : ℝ}
    (hc : |c| ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    π ≤ ((positiveEndBandChart inf).translate (c, 0)).scale ζ *
      √(cylindricalWeight (((positiveEndBandChart inf).translate (c, 0)).chart ζ)) := by
  have hw := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  have hρ := inv_two_mul_norm_le_sqrt_cylindricalWeight_add hc (v := positiveEndChart inf ζ)
    (by linarith)
  rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale,
    positiveEndBandChart_translate_chart, positiveEndChartScale_apply, endCenter_inf, sub_zero]
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖
  calc π = 2 * π * d * (2 * d)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)

/-- **The weighted scale of the recentred output end is bounded above.** For `0 ≤ c ≤ 1`, on the
part `s ≥ 0` of the output end recentred at `c`, the cylindrical weight times the square of the
conformal scale of the translated band chart is at most `160π²`: translating by `c` costs at most
a factor `8` in the weight (`TauCeti.Floer.cylindricalWeight_add_le`), and `ρ r² ≤ 20π²` on the end
itself. -/
theorem cylindricalWeight_positiveEndBandChart_translate_chart_mul_sq_scale_le {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    cylindricalWeight (((positiveEndBandChart inf).translate (c, 0)).chart ζ) *
      ((positiveEndBandChart inf).translate (c, 0)).scale ζ ^ 2 ≤ 160 * π ^ 2 := by
  have h8 := cylindricalWeight_add_le hc₀ hc₁
    (two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ)
  have h20 := cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le inf hζ
  rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale,
    positiveEndBandChart_translate_chart]
  nlinarith [sq_nonneg (positiveEndChartScale inf ζ)]

/-- For `0 ≤ c ≤ 1`, on the part `s ≥ 0` of the output end recentred at `c`, the product `r √ρ`
of the conformal scale of the translated band chart and the square root of the cylindrical weight
is at most `13π`, since `ρ r² ≤ 160π²` there. -/
theorem positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    ((positiveEndBandChart inf).translate (c, 0)).scale ζ *
      √(cylindricalWeight (((positiveEndBandChart inf).translate (c, 0)).chart ζ)) ≤ 13 * π :=
  ((positiveEndBandChart inf).translate (c, 0)).scale_mul_sqrt_le_of_mul_sq_le (by positivity)
    ((cylindricalWeight_positiveEndBandChart_translate_chart_mul_sq_scale_le hc₀ hc₁ hζ).trans
      (by nlinarith [pi_pos]))

/-- **The conformal factor along the recentred output end.** Read in the output end chart moved by
`(c, 0)`, the conformal factor `r √ρ` of the cylindrical metric tends to `2π √2` as the height `s`
of the chart tends to `∞`, as it does along the standard output end. -/
theorem tendsto_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight (c : ℝ) :
    Tendsto (fun ζ ↦ ((positiveEndBandChart inf).translate (c, 0)).scale ζ *
      √(cylindricalWeight (((positiveEndBandChart inf).translate (c, 0)).chart ζ)))
        (comap Prod.fst atTop) (𝓝 (2 * π * √2)) := by
  -- Along the end, the chart leaves every compact set of the plane.
  have hφ : Tendsto (positiveEndChart inf) (comap Prod.fst atTop) (cocompact (ℝ × ℝ)) := by
    refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK ↦ ?_
    obtain ⟨N, hN⟩ := exists_forall_le_fst_positiveEndChart_inf_add_notMem 0 hK
    exact eventually_comap.2 ((eventually_ge_atTop N).mono fun s hs ζ hζ ↦ by
      simpa using hN ζ (hζ ▸ hs))
  -- The conformal factor of the recentred chart is that of the standard chart times
  -- `√ρ(φ(ζ) + (c, 0)) / √ρ(φ(ζ))`, which tends to `1`.
  have h := tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf.mul
    (((tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add (c, 0)).comp hφ).inv₀
      one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' (eventually_comap.2 ((eventually_gt_atTop 0).mono fun s hs ζ hζ ↦ ?_))
  have hρ : 0 < √(cylindricalWeight (positiveEndChart inf ζ)) := Real.sqrt_pos.2
    (isWeight_cylindricalWeight.pos _ (positiveEndChart_mem_thricePuncturedSphereReal (hζ ▸ hs)))
  simp only [comp_apply, ConformalBandChart.translate_scale, ConformalBandChart.translate_chart,
    positiveEndBandChart_chart, inv_div]
  field_simp

/-- **The derivative in the recentred output end chart is bounded by the derivative in the
cylindrical metric.** For `0 ≤ c ≤ 1`, if the derivative of `w` at the point `φ'_∞(ζ) + (c, 0)`
of the output end recentred at `c`, with `ζ.1 ≥ 0`, is at most `B` in the cylindrical metric
`ρ (ds² + dt²)` of the pair of pants, then the derivative of `ζ ↦ w (φ'_∞(ζ) + (c, 0))` at `ζ` is
at most `26π B`. This is the counterpart at the recentred output end of
`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`. -/
theorem norm_fderiv_comp_positiveEndChart_inf_add_le {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (positiveEndChart inf ζ + (c, 0))) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (positiveEndChart inf ζ + (c, 0))))⁻¹ •
      fderiv ℝ w (positiveEndChart inf ζ + (c, 0))‖ ≤ B) :
    ‖fderiv ℝ (fun ζ ↦ w (positiveEndChart inf ζ + (c, 0))) ζ‖ ≤ 26 * π * B := by
  set Φ := (positiveEndBandChart inf).translate (c, 0)
  have hΦ : Φ.chart = fun ζ ↦ positiveEndChart inf ζ + (c, 0) :=
    positiveEndBandChart_translate_chart inf (c, 0)
  have hπ := pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
    ((abs_of_nonneg hc₀).trans_le hc₁) hζ
  have hle := positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi
    hc₀ hc₁ hζ
  have hρ : 0 < √(cylindricalWeight (Φ.chart ζ)) :=
    pos_of_mul_pos_right (pi_pos.trans_le hπ) (Φ.scale_pos ζ).le
  have h := Φ.norm_fderiv_comp_chart_le (ζ := ζ) (B := B) (by rwa [hΦ]) hρ (by rwa [hΦ])
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  calc ‖fderiv ℝ (fun ζ ↦ w (positiveEndChart inf ζ + (c, 0))) ζ‖ =
        ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ := by rw [hΦ, Function.comp_def]
    _ ≤ _ := h
    _ ≤ 2 * B * (13 * π) := by gcongr
    _ = 26 * π * B := by ring

end Recentred

end TauCeti.Floer
