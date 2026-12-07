/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Analysis.Calculus.FDeriv.Puncture
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Gluing a Floer cylinder to the end of a Floer pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. Gluing the broken configuration `(u, v)` corrects the pre-glued pair
of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height
`R - 1` of the end `q` and the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution, by
the Newton iteration for the cylindrical metric `ρ (ds² + dt²)` of `S`
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, for the cylindrical
weight `ρ = TauCeti.Floer.cylindricalWeight` and `2 < p < ∞`). Its inputs must be uniform in `R`:

* **a small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`);
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded independently of `R`
  (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`), which
  this file proves;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`), which is a hypothesis here.

The main result, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, is the resulting conditional
gluing theorem: if `D_{w_R}` has right inverses of norm at most `C₁` for every large `R`, then for
every large `R` some `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` makes `w_R + ξ` a solution
of the Floer equation in jet form, read in the orthonormal frame of the cylindrical metric, almost
everywhere on `S`. The uniform right inverses on `W^{1,2}_0(S)` are in
the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`; their `W^{1,p}`
counterpart for `p > 2` is not treated here.

**The derivative in an end chart.** The positive end chart `φ'_q` is conformal, with derivative
the multiplication by `a + i b` of modulus the conformal scale `r` of the chart
(`TauCeti.Floer.positiveEndChartScale`). So the derivative of a map `w` at `φ'_q(ζ)` in the
direction `(0, 1)` is the derivative of `w ∘ φ'_q` at `ζ` on the vector `(b, a) / r²`, of norm
`1 / r`, and `2π ≤ r √ρ` on the end: `ρ^(-1/2) ‖∂t w‖ ≤ ‖d(w ∘ φ'_q)‖ / 2π`
(`TauCeti.Floer.norm_inv_sqrt_smul_fderiv_positiveEndChart_apply_le`). Conversely `ρ r² ≤ 20π²`
on the part `s ≥ 0` of the end, so a derivative bounded by `B` in the metric gives
`‖d(w ∘ φ'_q)‖ ≤ 10π B` (`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`).

**The bound on the derivative.** Below the height `R - 1` the pre-glued map is `u`, whose
derivative is bounded in the metric by hypothesis. Beyond it, read `w_R` in the end chart, at a
point with angular coordinate in `[0, 1)`: there it is the pre-glued map
`TauCeti.Floer.preglue x (u ∘ φ'_q) v R` translated by `R`, whose derivative differs from the
derivative `(σ, τ) ↦ τ x'(t)` of the stationary cylinder by the corresponding differences for
`u ∘ φ'_q` and `v`, and by the derivative of the cutoff times `‖u ∘ φ'_q - x‖` and `‖v - x‖` on
the neck (`TauCeti.Floer.norm_fderiv_preglue_sub_le`). These are bounded independently of `R` by
the convergence of `u ∘ φ'_q` and `v` to `x`, which also bounds `x'` on `[0, 1]`.

**The punctures.** The Newton iteration bounds `ρ^(-1/2) ∂t w` at every point of the plane,
including the two punctures `0` and `1`, where `w_R` is not a solution and its derivative, if any,
need not be bounded in `R`. On the pair of pants the iteration therefore needs the bound on `S`
only (in the namespace `TauCeti.SymplecticForm`,
`exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`): it is applied to a map equal
to `w` on `S` whose derivative vanishes at the punctures, obtained by changing `w` there to values
at which it is not continuous (`TauCeti.exists_fderiv_update_eq_zero`). On `S` the two maps have
the same germs, hence the same linearized operator and the same defect, and the area measure of the
metric is carried by `S`.

## Main results

* `TauCeti.Floer.norm_inv_sqrt_smul_fderiv_positiveEndChart_apply_le` and
  `TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`: the derivative in the cylindrical metric
  and the derivative in an end chart control each other.
* `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`: the
  `t`-derivative of the pre-glued pair of pants in the cylindrical metric is bounded uniformly in
  the gluing parameter.
* `TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`: the
  Newton iteration on the pair of pants, for a map continuous on `S` with the bound on
  `ρ^(-1/2) ∂t w` on `S`.
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`: given
  uniformly bounded right inverses of `D_{w_R}` on `W^{1,p}_0(S)`, the pre-glued pair of pants is
  within `C' e^{-κ R}` of a solution of the Floer equation, for every large `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Real

/-! ### The derivative in the cylindrical metric and in an end chart -/

/-- The derivative of the positive end chart is multiplication by `a + i b`, of modulus the
conformal scale `r`: it sends the vector `(b, a) / r²`, of norm at most `1 / r`, to `(0, 1)`. -/
private theorem exists_fderiv_positiveEndChart_eq_zero_one (q : Puncture) (ζ : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ (positiveEndChart q) ζ y = (0, 1) ∧
      ‖y‖ ≤ (positiveEndChartScale q ζ)⁻¹ := by
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  set r := positiveEndChartScale q ζ
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := (sq_positiveEndChartScale_eq_sq_add_sq q ζ).symm
  refine ⟨(r ^ 2)⁻¹ • (b, a), ?_, ?_⟩
  · have hsplit : ((r ^ 2)⁻¹ • (b, a) : ℝ × ℝ) =
        ((r ^ 2)⁻¹ * b) • ((1 : ℝ), (0 : ℝ)) + ((r ^ 2)⁻¹ * a) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, fderiv_positiveEndChart_apply_zero_one]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  · have hmax : ‖((b, a) : ℝ × ℝ)‖ ≤ r := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_snd_fderiv_positiveEndChart_le q ζ) (abs_fst_fderiv_positiveEndChart_le q ζ)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r ^ 2)⁻¹ * ‖((b, a) : ℝ × ℝ)‖ ≤ (r ^ 2)⁻¹ * r := by gcongr
      _ = r⁻¹ := by field_simp

/-- The derivative of the positive end chart has norm at most twice its conformal scale. -/
private theorem norm_fderiv_positiveEndChart_le (q : Puncture) (ζ : ℝ × ℝ) :
    ‖fderiv ℝ (positiveEndChart q) ζ‖ ≤ 2 * positiveEndChartScale q ζ := by
  set r := positiveEndChartScale q ζ
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hsplit : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h10 : ‖fderiv ℝ (positiveEndChart q) ζ (1, 0)‖ ≤ r := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_fst_fderiv_positiveEndChart_le q ζ) (abs_snd_fderiv_positiveEndChart_le q ζ)
  have h01 : ‖fderiv ℝ (positiveEndChart q) ζ (0, 1)‖ ≤ r := by
    rw [fderiv_positiveEndChart_apply_zero_one, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    exact max_le (abs_snd_fderiv_positiveEndChart_le q ζ) (abs_fst_fderiv_positiveEndChart_le q ζ)
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hy2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  rw [hsplit, map_add, map_smul, map_smul]
  calc ‖y.1 • fderiv ℝ (positiveEndChart q) ζ (1, 0) +
        y.2 • fderiv ℝ (positiveEndChart q) ζ (0, 1)‖ ≤ ‖y.1‖ * r + ‖y.2‖ * r := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;> gcongr
    _ ≤ 2 * r * ‖y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ))‖ := by
        rw [← hsplit]
        nlinarith

/-- **The `t`-derivative in the cylindrical metric, read in an end chart.** At the point
`φ'_q(ζ)` of the end `q`, the derivative of any map `w` in the direction `(0, 1)`, measured in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, is at most `1 / 2π` times the derivative
of `w ∘ φ'_q` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_positiveEndChart_apply_le (q : Puncture)
    (w : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ w (positiveEndChart q ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by
  by_cases hw : DifferentiableAt ℝ w (positiveEndChart q ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, zero_apply, smul_zero, norm_zero]
    positivity
  set r := positiveEndChartScale q ζ
  set ρ := cylindricalWeight (positiveEndChart q ζ)
  obtain ⟨y, hy, hyr⟩ := exists_fderiv_positiveEndChart_eq_zero_one q ζ
  have heq : fderiv ℝ w (positiveEndChart q ζ) (0, 1) = fderiv ℝ (w ∘ positiveEndChart q) ζ y := by
    rw [fderiv_comp ζ hw (hasFDerivAt_positiveEndChart q ζ).differentiableAt,
      ContinuousLinearMap.comp_apply, hy]
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hρ : 2 * π ≤ r * √ρ := by
    simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
      two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  have hsq : 0 < √ρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsq.le)]
  calc (√ρ)⁻¹ * ‖fderiv ℝ (w ∘ positiveEndChart q) ζ y‖ ≤
      (√ρ)⁻¹ * (‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ * r⁻¹) := by
        gcongr
        exact (le_opNorm _ _).trans (by gcongr)
    _ = ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (r * √ρ) := by field_simp
    _ ≤ ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by gcongr

/-- **The derivative in an end chart is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ'_q(ζ)` of the end `q`, with `ζ.1 ≥ 0`, is at most `B` in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, then the derivative of `w ∘ φ'_q` at `ζ`
is at most `10π B`. -/
theorem norm_fderiv_comp_positiveEndChart_le (q : Puncture) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
      fderiv ℝ w (positiveEndChart q ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  set r := positiveEndChartScale q ζ
  set ρ := cylindricalWeight (positiveEndChart q ζ)
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  -- On the end `ρ r² ≤ 20π²`, so `r √ρ ≤ 5π`.
  have hρr : r * √ρ ≤ 5 * π := by
    have h := cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q hζ
    have hρ0 : 0 ≤ ρ := cylindricalWeight_nonneg _
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_mul hρ0, Real.sqrt_sq hr.le] at h
    calc r * √ρ = √ρ * r := mul_comm _ _
      _ ≤ √(20 * π ^ 2) := h
      _ ≤ √((5 * π) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      _ = 5 * π := Real.sqrt_sq (by positivity)
  have hdw : ‖fderiv ℝ w (positiveEndChart q ζ)‖ ≤ √ρ * B := by
    have hρpos : 0 < √ρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρpos.le)] at hB
    calc ‖fderiv ℝ w (positiveEndChart q ζ)‖ =
          √ρ * ((√ρ)⁻¹ * ‖fderiv ℝ w (positiveEndChart q ζ)‖) := by field_simp
      _ ≤ √ρ * B := by gcongr
  rw [fderiv_comp ζ hw (hasFDerivAt_positiveEndChart q ζ).differentiableAt]
  calc ‖(fderiv ℝ w (positiveEndChart q ζ)).comp (fderiv ℝ (positiveEndChart q) ζ)‖ ≤
        ‖fderiv ℝ w (positiveEndChart q ζ)‖ * ‖fderiv ℝ (positiveEndChart q) ζ‖ :=
        opNorm_comp_le _ _
    _ ≤ (√ρ * B) * (2 * r) := by gcongr; exact norm_fderiv_positiveEndChart_le q ζ
    _ = 2 * B * (r * √ρ) := by ring
    _ ≤ 2 * B * (5 * π) := by gcongr
    _ = 10 * π * B := by ring

/-! ### The derivative of the pre-glued pair of pants -/

/-- `C e^a ≤ |C|` for `a ≤ 0`. -/
private theorem mul_exp_le_abs {C a : ℝ} (ha : a ≤ 0) : C * exp a ≤ |C| :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos a).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (exp_le_one_iff.2 ha))

/-- A map differentiable on `S` with derivative at most `B` in the cylindrical metric is, read in
the end chart `φ'_q` at a point `ζ` with `ζ.1 > 0`, differentiable with derivative at most
`10π B`. -/
private theorem differentiableAt_and_norm_fderiv_comp_positiveEndChart_le {q : Puncture}
    {u : ℝ × ℝ → V} (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) {B : ℝ}
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ ∧
      ‖fderiv ℝ (u ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
  have hdu : DifferentiableAt ℝ u (positiveEndChart q ζ) :=
    hu.differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)
  exact ⟨hdu.comp ζ (hasFDerivAt_positiveEndChart q ζ).differentiableAt,
    norm_fderiv_comp_positiveEndChart_le q hζ.le hdu (huB _ hS)⟩

/-- A bound on the derivative of the pre-glued map at `z` from bounds at `z ± (R, 0)`: by
`TauCeti.Floer.norm_fderiv_preglue_sub_le`, if the derivative `(σ, τ) ↦ τ x'` of the stationary
cylinder is at most `D`, the derivatives of `u` and `v` at `z + (R, 0)` and `z - (R, 0)` are at
most `Bu` and `Bv`, and the cutoff terms are at most `E₁` and `E₂`, then the derivative of the
pre-glued map at `z` is at most `D + (E₁ + (Bu + D)) + (E₂ + (Bv + D))`. -/
private theorem norm_fderiv_preglue_le {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}
    {x' : V} (hx : HasDerivAt x x' z.2) (hu : DifferentiableAt ℝ u (z + (R, 0)))
    (hv : DifferentiableAt ℝ v (z - (R, 0))) {D Bu Bv E₁ E₂ : ℝ}
    (hD : ‖(snd ℝ ℝ ℝ).smulRight x'‖ ≤ D) (hBu : ‖fderiv ℝ u (z + (R, 0))‖ ≤ Bu)
    (hBv : ‖fderiv ℝ v (z - (R, 0))‖ ≤ Bv)
    (hE₁ : |deriv pregluingCutoff z.1| * ‖u (z + (R, 0)) - x z.2‖ ≤ E₁)
    (hE₂ : |deriv pregluingCutoff (-z.1)| * ‖v (z - (R, 0)) - x z.2‖ ≤ E₂) :
    ‖fderiv ℝ (preglue x u v R) z‖ ≤ D + (E₁ + (Bu + D)) + (E₂ + (Bv + D)) := by
  have h := norm_fderiv_preglue_sub_le hx hu hv
  calc ‖fderiv ℝ (preglue x u v R) z‖ ≤ ‖(snd ℝ ℝ ℝ).smulRight x'‖ +
        ‖fderiv ℝ (preglue x u v R) z - (snd ℝ ℝ ℝ).smulRight x'‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ D + (E₁ + (Bu + D) + (E₂ + (Bv + D))) := by
        gcongr
        exact h.trans (add_le_add (add_le_add hE₁ ((norm_sub_le _ _).trans (add_le_add hBu hD)))
          (add_le_add hE₂ ((norm_sub_le _ _).trans (add_le_add hBv hD))))
    _ = D + (E₁ + (Bu + D)) + (E₂ + (Bv + D)) := by ring

/-- **The derivative of the pre-glued map in the end chart, beyond the height `R - 1`.** Under the
hypotheses of `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`, for every
large `R` the derivative of the pre-glued map `preglue x (u ∘ φ'_q) v R` at `ζ - (R, 0)` is bounded
independently of `R`, for every `ζ` with `ζ.1 ≥ R - 1` and `ζ.2 ∈ [0, 1]`. Its distance to the
derivative `(σ, τ) ↦ τ X(t)` of the stationary cylinder is controlled by those of `u ∘ φ'_q` and
`v`, and by the cutoff derivative times `‖u ∘ φ'_q - x‖` and `‖v - x‖` on the neck. -/
private theorem exists_eventually_forall_norm_fderiv_preglue_comp_positiveEndChart_le
    {q : Puncture} {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) (hv : Differentiable ℝ v)
    {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ D', ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (preglue x (u ∘ positiveEndChart q) v R) (ζ - (R, 0))‖ ≤ D' := by
  obtain ⟨Bc, hBc⟩ := exists_abs_deriv_pregluingCutoff_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hux.and (hdux.and (eventually_ge_atTop 1)))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hvx
  -- On the end, `u ∘ φ'_q` is differentiable with derivative at most `10π B`.
  have huφ {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :=
    differentiableAt_and_norm_fderiv_comp_positiveEndChart_le (q := q) hu huB hζ
  -- The derivative `X` of the loop is bounded on `[0, 1]`, by the convergence of `u ∘ φ'_q` at
  -- the height `s₁`.
  set D := 10 * π * B + |C|
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ D := by
    obtain ⟨-, hd, hs₀⟩ := hs₁ s₁ le_rfl
    calc ‖(snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ ‖fderiv ℝ (u ∘ positiveEndChart q) (s₁, t)‖ +
          ‖fderiv ℝ (u ∘ positiveEndChart q) (s₁, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ :=
          norm_le_norm_add_norm_sub _ _
      _ ≤ D := add_le_add (huφ (ζ := (s₁, t)) (by simp; linarith)).2
          ((hd t ht).trans (mul_exp_le_abs (by nlinarith)))
  have hs₁1 : 1 ≤ s₁ := (hs₁ s₁ le_rfl).2.2
  set Bc' := max Bc 0
  refine ⟨D + (Bc' * |C| + (10 * π * B + D)) + (Bc' * |C| + (B + D)), ?_⟩
  filter_upwards [eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂)]
    with R hRs₁ hRs₂ ζ hζ₁ hζ₂
  set z' := ζ - ((R, 0) : ℝ × ℝ)
  have hz'u : z' + (R, 0) = ζ := sub_add_cancel _ _
  have hz'v : z' - (R, 0) = (ζ.1 - 2 * R, ζ.2) := by
    ext
    · simp only [z', Prod.fst_sub]
      ring
    · simp [z']
  have hz'2 : z'.2 = ζ.2 := by simp [z']
  obtain ⟨hud, hduB⟩ := huφ (by linarith)
  rw [← hz'u] at hud hduB
  refine norm_fderiv_preglue_le (hx z'.2) hud (hv _) (by rw [hz'2]; exact hX ζ.2 hζ₂) hduB
    (hvB _) ?_ ?_
  -- The cutoff terms are bounded: beyond the height `R - 1` the map `u ∘ φ'_q` is near `x`, and
  -- `v` is near `x` on the neck, off which the cutoff is constant.
  · rw [hz'u, hz'2]
    exact mul_le_mul ((hBc _).trans (le_max_left _ _)) (((hs₁ ζ.1 (by linarith)).1 ζ.2 hζ₂).trans
      (mul_exp_le_abs (by nlinarith [(hs₁ ζ.1 (by linarith)).2.2]))) (norm_nonneg _)
      (le_max_right _ _)
  · rw [hz'v, hz'2]
    by_cases hn : 1 < |-z'.1|
    · rw [deriv_pregluingCutoff_of_one_lt_abs hn, abs_zero, zero_mul]
      positivity
    · have hle : ζ.1 ≤ R + 1 := by
        have := (abs_le.1 (not_lt.1 hn)).1
        simp only [z', Prod.fst_sub] at this
        linarith
      exact mul_le_mul ((hBc _).trans (le_max_left _ _))
        ((hs₂ (ζ.1 - 2 * R) (by linarith) ζ.2 hζ₂).trans (mul_exp_le_abs (by nlinarith)))
        (norm_nonneg _) (le_max_right _ _)

/-- **The `t`-derivative of the pre-glued pair of pants is bounded uniformly in the gluing
parameter.** Let `u` be differentiable on `S` with derivative at most `B` in the cylindrical metric
`ρ (ds² + dt²)`, let `v` be differentiable with derivative at most `B`, of period one in `t`, and
let `x` be a loop of period one with derivative `X`. Suppose that `u ∘ φ'_q` converges to `x` in
`C¹` as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for
`t ∈ [0, 1]`. Then the `t`-derivative of the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, measured in the cylindrical metric, is bounded on `S` by a constant
independent of every large gluing parameter `R`. This is the bound on `ρ^(-1/2) ∂t w` that the
Newton iteration of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton` takes. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le {q : Puncture}
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1)‖ ≤ B' := by
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_comp_positiveEndChart_le hx hu
    hv hκ huB hvB hux hdux hvx
  refine ⟨max B (D' / (2 * π)), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  have hzc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  rcases lt_or_ge (positiveEndCoord q z).1 (R - 1) with hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    refine le_max_of_le_left ?_
    rw [(preglueEnd_eventuallyEq_of_lt (x := x) (v := v) hzc hlt).fderiv_eq, ← smul_apply]
    refine (le_opNorm _ _).trans ?_
    simpa using huB z hz
  · -- Beyond it, read `z` in the end chart at a point `ζ` with angular coordinate in `[0, 1)`.
    refine le_max_of_le_right ?_
    set ζ₀ := positiveEndCoord q z
    set ζ : ℝ × ℝ := (ζ₀.1, Int.fract ζ₀.2)
    have hζz : positiveEndChart q ζ = z := by
      have hper : Periodic (fun t ↦ positiveEndChart q (ζ₀.1, t)) 1 :=
        fun t ↦ positiveEndChart_add_one q ζ₀.1 t
      have h := hper.sub_int_mul_eq (x := ζ₀.2) ⌊ζ₀.2⌋
      simp only [mul_one] at h
      simp only [ζ, Int.fract, h]
      exact positiveEndChart_positiveEndCoord q hzc
    rw [← hζz]
    refine (norm_inv_sqrt_smul_fderiv_positiveEndChart_apply_le q _ ζ).trans ?_
    gcongr
    -- In the end chart the pre-glued map is the pre-glued map of `u ∘ φ'_q` and `v`.
    rw [preglueEnd_comp_positiveEndChart hxp hvp (by linarith), fderiv_comp_sub]
    exact hR ζ hge ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-! ### Removing the punctures -/

/-- **Removing the punctures.** Every map `w` of the plane agrees on the pair of pants `S` with a
map whose derivative vanishes at the two punctures `0` and `1`, the points of the plane off `S`:
change `w` there to values at which it is not continuous (`TauCeti.exists_fderiv_update_eq_zero`).
-/
private theorem exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero (w : ℝ × ℝ → V) :
    ∃ w' : ℝ × ℝ → V, EqOn w' w thricePuncturedSphereReal ∧
      ∀ z ∉ thricePuncturedSphereReal, fderiv ℝ w' z = 0 := by
  set c₀ : ℝ × ℝ := Complex.equivRealProdCLM 0
  set c₁ : ℝ × ℝ := Complex.equivRealProdCLM 1
  have hc : c₀ ≠ c₁ := fun h ↦ zero_ne_one (Complex.equivRealProdCLM.injective h)
  obtain ⟨a₀, ha₀⟩ := exists_fderiv_update_eq_zero (𝕜 := ℝ) w c₀
  obtain ⟨a₁, ha₁⟩ := exists_fderiv_update_eq_zero (𝕜 := ℝ) (update w c₀ a₀) c₁
  refine ⟨update (update w c₀ a₀) c₁ a₁, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    have hz₀ : z ≠ c₀ := by
      rintro rfl
      exact h₀ (Complex.equivRealProdCLM.symm_apply_apply 0)
    have hz₁ : z ≠ c₁ := by
      rintro rfl
      exact h₁ (Complex.equivRealProdCLM.symm_apply_apply 1)
    rw [update_of_ne hz₁, update_of_ne hz₀]
  · rw [mem_thricePuncturedSphereReal_iff, not_and_or, not_not, not_not] at hz
    rcases hz with h | h
    · have hz : z = c₀ := by rw [← Complex.equivRealProdCLM.apply_symm_apply z, h]
      subst hz
      rw [fderiv_update_of_ne hc]
      exact ha₀
    · have hz : z = c₁ := by rw [← Complex.equivRealProdCLM.apply_symm_apply z, h]
      subst hz
      exact ha₁

end Floer

namespace SymplecticForm

open Floer Real

/-! ### The Newton iteration on the pair of pants -/

section Newton

variable [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Floer solutions near an approximate solution on the pair of pants.** This is the Newton
iteration `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` for the
cylindrical metric `ρ (ds² + dt²)` of `S = ℂ ∖ {0, 1}`, with the bound `B` on `ρ^(-1/2) ∂t w`
required only on `S`, for a map `w` continuous on `S`, and the differentiability of the Hamiltonian
vector fields at every target point. Let `Q` be a right inverse of the realization `D_w` of the
linearized Floer operator on `W^{1,p}_0(S)`, `2 < p < ∞`, and let the defect `ρ^(-1/2) F(w)` lie
in `Lᵖ(S, ρ ds dt)` with `2 ‖Q‖² Λ ‖ρ^(-1/2) F(w)‖ < 1`, where `Λ = ‖e‖ (2 K + M B + N)` with `e`
the Sobolev embedding. Then some `ξ`, of norm at most `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖`, makes `w + ξ` a
solution of the Floer equation in jet form, read in the orthonormal frame, almost everywhere on
`S`. The values of `w` at the punctures do not matter. -/
theorem exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    (hw : ContinuousOn w thricePuncturedSphereReal) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
      w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hsmall : 2 * ‖Q‖ ^ 2 *
        (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
          (2 * K + M * max B 0 + N)) *
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal < 1) :
    ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z)
        p (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  have hSm : MeasurableSet thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.measurableSet
  -- The iteration reads the derivative of the map at every point of the plane, so apply it to a
  -- map equal to `w` on `S` whose derivative vanishes at the punctures. On `S` the two maps have
  -- the same germs, hence the same linearized operator and defect, and the area measure is
  -- carried by `S`.
  obtain ⟨w', hw'S, hw'0⟩ := exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero w
  have hgerm (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : w' =ᶠ[𝓝 z] w :=
    eventuallyEq_of_mem (isOpen_thricePuncturedSphereReal.mem_nhds hz) hw'S
  have hfd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : fderiv ℝ w' z = fderiv ℝ w z :=
    (hgerm z hz).fderiv_eq
  have hw'B (z : ℝ × ℝ) : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w' z (0, 1)‖ ≤ max B 0 := by
    by_cases hz : z ∈ thricePuncturedSphereReal
    · rw [hfd z hz]
      exact (hwB z hz).trans (le_max_left _ _)
    · rw [hw'0 z hz, zero_apply, smul_zero, norm_zero]
      exact le_max_right _ _
  have hw'm : AEStronglyMeasurable w' (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    ((hw.congr hw'S).aestronglyMeasurable hSm).mono_ac
      (by rw [areaMeasure_def]; exact withDensity_absolutelyContinuous _ _)
  have hD : ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt w' =
      ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt w := by
    rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
    filter_upwards [ae_areaMeasure_mem hSm] with z hz
    exact ω.floerConformalJetCoeff_congr_of_eventuallyEq cylindricalWeight J Ks Kt (hgerm z hz)
  have hFae : (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w' z) =ᵐ[
      areaMeasure thricePuncturedSphereReal cylindricalWeight]
      fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [ae_areaMeasure_mem hSm] with z hz
    simp only [floerOperator_def, hfd z hz, hw'S hz]
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight hp hpt hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG
    hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) (Q := Q) (by rwa [hD])
    ((memLp_congr_ae hFae).2 hF) (by rwa [eLpNorm_congr_ae hFae])
  refine ⟨ξ, by rwa [eLpNorm_congr_ae hFae] at hξn, ?_⟩
  filter_upwards [hξ, ae_areaMeasure_mem hSm] with z hz hzS
  rwa [hfd z hzS, hw'S hzS] at hz

end Newton

/-! ### Gluing -/

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {q : Puncture}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
  {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Gluing a Floer cylinder to the end of a Floer pair of pants, given uniformly bounded right
inverses.** Let `u` be a `C¹` Floer pair of pants on `S`, for data `(J, K_s, K_t)` equal to the
pair-of-pants data of the end `q` beyond the height `R₁`, whose end `q` converges in `C¹` at the
exponential rate `κ > 0` to a one-periodic orbit `x` of the end Hamiltonian `H'_q`, and let `v` be
a `C¹` Floer cylinder of the end data, of period one in `t`, converging to `x` at the same rate as
`s → -∞`; let the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v` be
bounded. Let `2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`: `J` is bounded, and the
derivatives `J'` of `J` and `G'` of the zeroth-order term `ρ^(-1/2) G` in the target point are
bounded and Lipschitz in the target point, uniformly on the plane. Suppose that for every large
`R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the pre-glued pair of
pants `w_R = preglueEnd q x u v R` has a right inverse of norm at most `C₁`. Then for every large
`R` there is `ξ ∈ W^{1,p}_0(S)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer
equation in jet form, read in the orthonormal frame of the cylindrical metric, almost everywhere on
`S`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          (J z (preglueEnd q x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd q x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd q x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`, so the smallness condition of the iteration holds for large `R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω hH hHs hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hB', hCF, hQ, hsmall, eventually_ge_atTop 1] with R hBR ⟨hFm, hFn⟩
    ⟨Q, hQR, hQn⟩ hsm hR1
  have hw : ContinuousOn (preglueEnd q x u v R) thricePuncturedSphereReal :=
    (contDiffOn_preglueEnd (n := 0) (contDiff_zero.2 hxc) hxp (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hvp hR1).continuousOn
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  obtain ⟨ξ, hξn, hξ⟩ := exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal hp hpt
    hJc hGc hJ'c hG'c hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

end SymplecticForm

end TauCeti
