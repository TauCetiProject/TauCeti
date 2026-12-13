/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The Newton estimates at a translated end of a domain with a band chart

Let `U` be an open set of the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, with a conformal weight
`ρ`, and let one of its ends be the end `q` of the pair of pants translated by `(c, 0)`, `c ∈ ℝ`: a
conformal band chart `Φ` of `U` (`TauCeti.ConformalBandChart`) whose chart is
`ζ ↦ φ'_q(ζ) + (c, 0)`, for the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), and
whose conformal scale is that of `φ'_q`. On the part `s ≥ 0` of the end, let the conformal factor
`r √ρ` of the metric `ρ (ds² + dt²)` read in the chart lie between two positive constants `a` and
`b`. The input end at `1` of the capped surface `ℂ ∖ {1}` (`c = 0`) and its output end recentred at
`c ∈ [0, 1]` are such ends.

Let `u` solve on `U` the Floer equation of a Hamiltonian perturbation `K` which, read through the
translated end, is `H_q(t) dt` far out, for almost complex structures equal to `J_q(t)` there; let
`u` converge along the end to an orbit `x` in `C¹` at an exponential rate `κ > 0`, and let `v` be a
Floer cylinder converging to `x` at the same rate as `s → -∞`. Gluing the broken configuration
corrects the map `w_R = preglueAffineEnd c 1 q x u v R` pre-glued at the translated end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution by the Newton iteration for the
metric `ρ (ds² + dt²)` off finitely many punctures
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`). Two of its inputs
must be uniform in `R`, and this file proves them.

* **A small defect**: for every exponent `p`, `ρ^(-1/2) F(w_R)` lies in `Lᵖ(U, ρ ds dt)` with norm
  at most `C' e^{-κ R}` (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart`
  ). Below the neck `[R - 1, R + 1]` of the end `w_R`
  agrees with `u` near every point, so `F(w_R) = F(u) = 0`; beyond it `w_R` is the translate of `v`
  read in the chart, which solves the Floer equation there (in the namespace
  `TauCeti.SymplecticForm`,
  `isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart`).
  On the neck the translated chart pulls `K` back to the cylindrical datum, so
  `λ F(w_R) ∘ (φ'_q + (c, 0))` is the scaled end error of the end data along `w_R` read in the
  chart (`TauCeti.SymplecticForm.scaledEndError`), which is the scaled end error of the pre-glued
  pair of pants of the translate `z ↦ u(z + (c, 0))` and is `O(e^{-κ R})`. The change of
  variables along `Φ`
  (`TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`)
  then gives the bound, with the constant `(2 b²)^(1 / p) / a`.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `U` by a constant
  independent of `R`, when the derivative of `u` in the metric and that of `v` are bounded (in the
  namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart`).
  Below the neck `w_R` is `u` near every point; this needs `U` to avoid the translated centre
  `c + e_q` of the end, unless the end is the output end, whose centre is not a puncture and near
  which `w_R` is `u` (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq`). Beyond it, read in the
  chart, `w_R` is the pre-glued cylinder of `u` read there and `v`, whose derivative is bounded
  uniformly in `R` (`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`), and
  `r √ρ ≥ a` converts the bound back to the metric.

These are the estimates at a translated end of any domain of the corresponding statements at a
fixed end of the pair of pants (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`, and
`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`). The third
input of the iteration, right inverses of the linearized operator bounded uniformly in `R`, comes
from the linear gluing theorems at the end.

## Main results

* The defect of the pre-glued map is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)`, in the namespace
  `TauCeti.SymplecticForm`:
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart`
* `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart`, in
  the namespace `TauCeti.Floer`: the `t`-derivative of the pre-glued map in the metric is bounded
  uniformly in `R`.

The target is a symplectic vector space.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction, its error estimate and gluing by the Newton iteration.
-/

public section

open Set Function Filter Topology MeasureTheory ContinuousLinearMap
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul realChart_sub_ofReal_div_one
  equivRealProdCLM_symm_add_prodMk_zero equivRealProdCLM_symm_sub_prodMk_zero)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- The end chart of `q` moved by the real translation `w ↦ c + 1 w` is `ζ ↦ φ'_q(ζ) + (c, 0)`. -/
private theorem realChart_ofReal_add_one_mul_comp_positiveEndChart (q : Puncture) (c : ℝ) :
    realChart (fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart q =
      fun ζ ↦ positiveEndChart q ζ + (c, 0) :=
  funext fun _ ↦ realChart_ofReal_add_one_mul c _

/-- Read in the chart `ζ ↦ φ'_q(ζ) + (c, 0)` of a band chart `Φ` of `U` at a point `ζ` with
`ζ.1 > 0`, which `Φ` maps into `U`, a map differentiable on `U` with derivative at most `B` in the
metric `ρ (ds² + dt²)` is differentiable with derivative at most `2 B b`, where `a ≤ r √ρ ≤ b` with
`a > 0` beyond the height `0`. -/
private theorem differentiableAt_and_norm_fderiv_comp_add_le_of_bandChart {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c : ℝ} (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = fun ζ ↦ positiveEndChart q ζ + (c, 0))
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U) {a b : ℝ} (ha : 0 < a)
    (hρa : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ b) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u U) {B : ℝ} (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) ζ ∧
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) ζ‖ ≤ 2 * B * b := by
  have hS := hUq ζ hζ
  have hdu : DifferentiableAt ℝ u (Φ.chart ζ) := hu.differentiableAt (hU.mem_nhds hS)
  have hsq : 0 < √(ρ (Φ.chart ζ)) := pos_of_mul_pos_right
    (ha.trans_le (hρa ζ hζ.le)) (Φ.scale_pos ζ).le
  have hB := huB _ hS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h := (Φ.norm_fderiv_comp_chart_le hdu hsq hB).trans
    (mul_le_mul_of_nonneg_left (hρb ζ hζ.le) (by positivity))
  rw [hΦc] at hdu h
  exact ⟨hdu.comp ζ (((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).add_const
    (c, 0)), h⟩

/-- **The `t`-derivative of the pre-glued map beyond the neck.** At a point `z` other than the
translated centre of the end, beyond the height `R - 1` of the end translated by `(c, 0)`, the
`t`-derivative of `w_R = preglueAffineEnd c 1 q x u v R` in the metric is at most `D' / a`, when
the derivative of the pre-glued cylinder of `u` read in the chart and `v` is at most `D'` beyond
`R - 1` and `a ≤ r √ρ` beyond the height `0`. -/
private theorem norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c : ℝ} (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = fun ζ ↦ positiveEndChart q ζ + (c, 0)) {a : ℝ} (ha : 0 < a)
    (hρa : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {x : ℝ → V}
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {R D' : ℝ} (hR1 : 1 ≤ R)
    (hD' : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (preglue x (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) v R) (ζ - (R, 0))‖ ≤ D')
    {z : ℝ × ℝ} (hzc : Complex.equivRealProdCLM.symm z ≠ c + 1 * q.endCenter)
    (hge : R - 1 ≤ (positiveEndCoord q (z - (c, 0))).1) :
    ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 q x u v R) z (0, 1)‖ ≤ D' / a := by
  set z' := z - ((c, 0) : ℝ × ℝ)
  have hz' : Complex.equivRealProdCLM.symm z' ≠ q.endCenter := by
    rw [equivRealProdCLM_symm_sub_prodMk_zero]
    exact fun h ↦ hzc (by rw [one_mul, ← h, add_sub_cancel])
  -- Read `z` in the chart at a point `ζ` with angular coordinate in `[0, 1)`.
  set ζ := endBandCoord q z' with hζ
  have hζ1 : ζ.1 = (positiveEndCoord q z').1 := by rw [hζ, endBandCoord_apply]
  have hζz : Φ.chart ζ = z := by
    rw [hΦc]
    beta_reduce
    rw [positiveEndChart_endBandCoord q hz', sub_add_cancel]
  rw [← hζz]
  refine (Φ.norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div _ ζ
    (Real.sqrt_nonneg _)).trans ?_
  -- In the chart the pre-glued map is the pre-glued cylinder of `u` read there and `v`.
  have hW : preglueAffineEnd c 1 q x u v R ∘ Φ.chart = fun y ↦
      preglue x (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) v R (y - (R, 0)) := by
    have h := preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (c := (c : ℂ))
      (q := q) (u := u) one_ne_zero hxp hvp hR1
    rw [realChart_ofReal_add_one_mul_comp_positiveEndChart] at h
    rw [hΦc, h]
    rfl
  rw [hW, fderiv_comp_sub]
  have hDζ := hD' ζ (by rw [hζ1]; exact hge) (Ico_subset_Icc_self (endBandCoord_mem q z').2)
  exact div_le_div₀ ((norm_nonneg _).trans hDζ) hDζ ha (hρa ζ (by rw [hζ1]; linarith))

/-- **The `t`-derivative of the map pre-glued at a translated end is bounded uniformly in the
gluing parameter.** Let `Φ` be a conformal band chart of an open set `U` with chart
`ζ ↦ φ'_q(ζ) + (c, 0)`, mapping the part `s > 0` into `U`, and let the conformal factor `r √ρ` of a
weight `ρ` read in the chart lie between `a > 0` and `b` on the part `s ≥ 0`. Let `U` avoid the
translated centre `c + e_q` of the end, unless `q` is the output end. Let `u` be differentiable on
`U` with derivative at most `B` in the metric `ρ (ds² + dt²)`, let `v` be differentiable with
derivative at most `B`, of period one in `t`, and let `x` be a loop of period one with derivative
`X`. Suppose that `u` read in the chart converges to `x` in `C¹` as `s → ∞`, and `v` to `x` in `C⁰`
as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the `t`-derivative of the map
`w_R = preglueAffineEnd c 1 q x u v R` pre-glued at the translated end, measured in the metric, is
bounded on `U` by a constant independent of every large gluing parameter `R`. -/
theorem
exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c : ℝ}
    (Φ : ConformalBandChart U) (hΦc : Φ.chart = fun ζ ↦ positiveEndChart q ζ + (c, 0))
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    (hUc : q = inf ∨ ∀ z ∈ U, Complex.equivRealProdCLM.symm z ≠ c + q.endCenter) {a b : ℝ}
    (ha : 0 < a) (hρa : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ b)
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u U) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ U,
      ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 q x u v R) z (0, 1)‖ ≤ B' := by
  -- Beyond the height `R - 1`, the pre-glued cylinder of `u` read in the chart and `v` has
  -- derivative bounded uniformly in `R`.
  have hUφ (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :=
    differentiableAt_and_norm_fderiv_comp_add_le_of_bandChart hU Φ hΦc hUq ha hρa hρb hu huB hζ
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun _ hζ ↦ (hUφ _ hζ).1) hv hκ (fun _ hζ ↦ (hUφ _ hζ).2) hvB hux hdux hvx
  refine ⟨max B (D' / a), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  have hR1 : 1 ≤ R := by linarith
  -- Near a point where `w_R` agrees with `u`, the bound is that of `u`.
  have hle_u (h : preglueAffineEnd c 1 q x u v R =ᶠ[𝓝 z] u) :
      ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 q x u v R) z (0, 1)‖ ≤ max B (D' / a) := by
    refine le_max_of_le_left ?_
    rw [h.fderiv_eq, ← smul_apply]
    exact (le_opNorm _ _).trans (by simpa using huB z hz)
  by_cases hzc : Complex.equivRealProdCLM.symm z = c + 1 * q.endCenter
  · -- At the translated centre the end is the output end, near whose centre `w_R` is `u`.
    obtain rfl : q = inf := hUc.resolve_right fun h ↦ h z hz (by rwa [one_mul] at hzc)
    rw [endCenter_inf, mul_zero, add_zero] at hzc
    have hz' : z = Complex.equivRealProdCLM c := by
      rw [← hzc, ContinuousLinearEquiv.apply_symm_apply]
    exact hle_u (hz' ▸ preglueAffineEnd_inf_eventuallyEq one_ne_zero hR1)
  rcases lt_or_ge (positiveEndCoord q (z - (c, 0))).1 (R - 1) with hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    exact hle_u (preglueAffineEnd_eventuallyEq_of_lt one_ne_zero hzc
      (by rwa [realChart_sub_ofReal_div_one]))
  exact le_max_of_le_right (norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart Φ hΦc
    ha hρa hxp hvp hR1 hR hzc hge)

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- At a point `ζ` beyond the height `T₀` of the end `q` translated by `(c, 0)`, where the
structures are `J_q(t)` and the translated datum is `H_q(t) dt`, the conformal scale `λ` of the end
chart times the Floer operator of `K` along a map `w` differentiable at `φ'_q(ζ) + (c, 0)` is the
scaled end error of the end data along `w` read in the translated chart. -/
private theorem positiveEndChartScale_smul_floerOperator_eq_scaledEndError_of_translate
    (ω : SymplecticForm V) {q : Puncture} {c : ℝ} {K : ℂ → V → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hJq : J (positiveEndChart q ζ + (c, 0)) = Jq ζ.2)
    (hw : DifferentiableAt ℝ w (positiveEndChart q ζ + (c, 0))) :
    positiveEndChartScale q ζ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) w
          (positiveEndChart q ζ + (c, 0)) =
      scaledEndError ω q (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q) (fun ζ ↦ w (positiveEndChart q ζ + (c, 0))) ζ := by
  have hψ := realChart_ofReal_add_one_mul_comp_positiveEndChart q c
  -- The translated chart is holomorphic with nonzero derivative and pulls `K` back to the
  -- cylindrical datum of the end.
  have hKs := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le
    (K := K) hKH hζ
  have hKt := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le
    (K := K) hKH hH hζ
  have hJ := isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart q (c : ℂ) 1 ζ
  have h₀ := fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero q (c : ℂ) one_ne_zero ζ
  rw [hψ] at hKs hKt hJ h₀
  have hd : DifferentiableAt ℝ (fun ζ ↦ positiveEndChart q ζ + (c, 0)) ζ :=
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).add_const _
  have h := ω.floerOperator_comp_of_chart (contDiff_uncurry_positiveEndHamiltonian hHs) hd hJ h₀
    hJq hKs hKt hw
  rw [fderiv_add_const, stdComplexLineReal_eq, hJq] at h
  exact positiveEndChartScale_smul_eq_scaledEndError ω q (w := fun z ↦ w (z + (c, 0))) h

/-- **The pre-gluing error at a point of the translated end.** Let `u` be `C¹` on an open set `U`
and solve there the Floer equation of `K`, whose translated datum is `H_q(t) dt` beyond the height
`T₀` of the end `q` translated by `(c, 0)`, where the structures are `J_q(t)`. For
`R ≥ max T₀ 1 + 1`, at a point `φ'_q(ζ) + (c, 0)` of `U` with `ζ.2 ∈ [0, 1)` the Floer operator of
the pre-glued map `w_R = preglueAffineEnd c 1 q x u v R` is `λ⁻¹ 1_N Φ` at `ζ`, where
`N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ` is the scaled end error of `w_R` read in the
translated chart: below the neck `w_R` agrees with `u`, and beyond it with the translate of the
Floer cylinder `v`. -/
private theorem floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_translate
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c : ℝ}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ + (c, 0)) = Jq ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : max T₀ 1 + 1 ≤ R) {ζ : ℝ × ℝ} (hζt : ζ.2 ∈ Ico (0 : ℝ) 1)
    (hζU : positiveEndChart q ζ + (c, 0) ∈ U) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 q x u v R) (positiveEndChart q ζ + (c, 0)) =
      (positiveEndChartScale q ζ)⁻¹ • (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
        (scaledEndError ω q (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q)
          (fun ζ ↦ preglueAffineEnd c 1 q x u v R (positiveEndChart q ζ + (c, 0)))) ζ := by
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 1]
  set z := positiveEndChart q ζ + (c, 0) with hz_def
  have hψ := realChart_ofReal_add_one_mul_comp_positiveEndChart q c
  -- The point `z` is not the translated centre of the end.
  have hzc : Complex.equivRealProdCLM.symm z ≠ c + 1 * q.endCenter := by
    rw [hz_def, equivRealProdCLM_symm_add_prodMk_zero, one_mul, add_comm]
    exact fun h ↦ equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ (add_left_cancel h)
  rcases lt_or_ge ζ.1 (R - 1) with hlt | hge
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hN : ζ ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1.1]
    have hwu : preglueAffineEnd c 1 q x u v R =ᶠ[𝓝 z] u :=
      preglueAffineEnd_eventuallyEq_of_lt one_ne_zero hzc (by
        rwa [realChart_sub_ofReal_div_one, hz_def, add_sub_cancel_right,
          fst_positiveEndCoord_positiveEndChart])
    rw [indicator_of_notMem hN, smul_zero, ω.floerOperator_congr_of_eventuallyEq _ _ _ hwu]
    exact huF z hζU
  have hT₀ : T₀ ≤ ζ.1 := by linarith [le_max_left T₀ 1]
  have hsc := positiveEndChartScale_pos q ζ
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · -- On the neck `λ F(w_R)` is the scaled end error.
    have hwd : DifferentiableAt ℝ (preglueAffineEnd c 1 q x u v R) z :=
      (contDiffAt_preglueAffineEnd one_ne_zero hx hxp hv hvp hR1 hzc
        (hu.contDiffAt (hU.mem_nhds hζU))).differentiableAt one_ne_zero
    rw [indicator_of_mem hζN,
      ← positiveEndChartScale_smul_floerOperator_eq_scaledEndError_of_translate ω hKH hH hHs hT₀
        (hJq ζ hT₀) hwd, smul_smul, inv_mul_cancel₀ hsc.ne', one_smul]
  -- Beyond the neck `w_R` is the translate of `v` read in the chart, which solves the Floer
  -- equation there.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨hge, h'⟩, Ico_subset_Icc_self hζt⟩
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hreal : realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart q ζ) = z :=
    congrFun hψ ζ
  have hwd : DifferentiableAt ℝ (preglueAffineEnd c 1 q x u v R)
      (realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart q ζ)) := by
    rw [hreal]
    exact (contDiffAt_preglueAffineEnd one_ne_zero hx hxp hv hvp hR1 hzc
      (hu.contDiffAt (hU.mem_nhds hζU))).differentiableAt one_ne_zero
  have h := ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
    one_ne_zero hKH hH hHd hxp hvp hvF (by linarith) hT₀ h' (by rw [hreal]; exact hJq ζ hT₀) hwd
  rw [hreal] at h
  rw [indicator_of_notMem hζN, smul_zero]
  exact (ω.floerOperator_eq_zero_iff J _ _ _ z).2 h

/-- Beyond the height `T₀` of the end `q` translated by `(c, 0)`, at a point that the translated
chart maps into `U`, a solution `u` of the Floer equation of `K` on `U`, read in the translated
chart, solves the cylindrical equation of the end. -/
private theorem floerOperator_comp_positiveEndChart_add_eq_zero_of_translate
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c : ℝ}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ + (c, 0)) = Jq ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hS : positiveEndChart q ζ + (c, 0) ∈ U) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) ζ =
        0 := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hreal : realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart q ζ) =
      positiveEndChart q ζ + (c, 0) := realChart_ofReal_add_one_mul c _
  have hud : DifferentiableAt ℝ u (positiveEndChart q ζ + (c, 0)) :=
    (hu.differentiableOn one_ne_zero _ hS).differentiableAt (hU.mem_nhds hS)
  have hfl := (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ hS)
  rw [← hreal] at hud hfl
  have h := ω.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero one_ne_zero
    hKH hH hHd hζ (by rw [hreal]; exact hJq ζ hζ) hud hfl
  rw [realChart_ofReal_add_one_mul_comp_positiveEndChart] at h
  exact h

/-- **The scaled end error on the neck of a translated end.** Under the hypotheses of
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart`,
with the chart `ζ ↦ φ'_q(ζ) + (c, 0)` mapping the part `s > 0` into `U`, there is a constant `c'`
such that for every large `R` the scaled end error of `w_R = preglueAffineEnd c 1 q x u v R` read
in the translated chart is continuous on the neck `N = [R - 1, R + 1] × [0, 1]` and bounded there
by `c' e^{-κ R}`: it is the scaled end error of the pre-glued pair of pants of the translate
`z ↦ u(z + (c, 0))`. -/
private theorem exists_eventually_continuousOn_and_norm_scaledEndError_le_of_translate
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c : ℝ}
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → positiveEndChart q ζ + (c, 0) ∈ U)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ c', ∀ᶠ R in atTop,
      ContinuousOn (scaledEndError ω q (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q)
          (fun ζ ↦ preglueAffineEnd c 1 q x u v R (positiveEndChart q ζ + (c, 0))))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω q (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q)
            (fun ζ ↦ preglueAffineEnd c 1 q x u v R (positiveEndChart q ζ + (c, 0))) ζ‖ ≤
              c' * Real.exp (-(κ * R)) := by
  set Je : ℝ → V → V →L[ℝ] V := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap
  set û : ℝ × ℝ → V := fun z ↦ u (z + (c, 0))
  have hH' := contDiff_uncurry_positiveEndHamiltonian hHs
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH'.of_le (by norm_num)) hx
  -- On the part `s > 0` of the end, the translate of `u` read in the end chart is `C¹`.
  have hU' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : ContDiffAt ℝ 1 (û ∘ positiveEndChart q) ζ :=
    ((hu.contDiffAt (hU.mem_nhds (hUq ζ hζ))).comp (positiveEndChart q ζ)
      (contDiffAt_id.add (contDiffAt_const (c := ((c, 0) : ℝ × ℝ))))).comp
      ζ (contDiff_positiveEndChart q 1).contDiffAt
  -- The pre-gluing error of the pre-glued pair of pants of `û` is `O(e^{-κ R})` beyond the height
  -- `max T₀ 0`, and the structures along it are bounded on the neck.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le q (J := Je)
    (T := max T₀ 0) (u := û) hH' hJc hx hxp hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ (hU' (s, t) hs).differentiableAt one_ne_zero)
    hux hdux (fun ζ hζ ↦ floerOperator_comp_positiveEndChart_add_eq_zero_of_translate ω hU hKH hH
      hHs hJq hu huF ((le_max_left T₀ 0).trans hζ.1.out.le)
      (hUq ζ (lt_of_le_of_lt (le_max_right T₀ 0) hζ.1)))
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero (s, t)) hvx hdvx hvp fun z _ ↦ hvF z
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp (q := q) (u := û) hJc
    hx₁.continuous hxp hvp hκ hux hvx
  refine ⟨(1 + max M 0) * C', ?_⟩
  filter_upwards [hC', hM, eventually_ge_atTop (max T₀ 0 + 2)] with R hR hMR hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 0]
  -- Read in the translated chart, the pre-glued map is the pre-glued pair of pants of `û`.
  have hWw : (fun ζ ↦ preglueAffineEnd c 1 q x u v R (positiveEndChart q ζ + (c, 0))) =
      preglueEnd q x û v R ∘ positiveEndChart q := by
    funext ζ
    rw [comp_apply, preglueAffineEnd_eq_preglueEnd_sub, add_sub_cancel_right]
  have hWC : ContDiffOn ℝ 1 (preglueEnd q x û v R ∘ positiveEndChart q) {ζ | 0 < ζ.1} :=
    fun ζ hζ ↦ by
    rw [preglueEnd_comp_positiveEndChart hxp hvp hR1]
    refine ((contDiffAt_preglue hx₁.contDiffAt ?_ hv.contDiffAt).comp ζ
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
    rw [sub_add_cancel]
    exact hU' ζ hζ
  rw [hWw]
  refine ⟨(continuousOn_scaledEndError ω q hJc (hH'.of_le (by norm_num))
      (isOpen_lt continuous_const continuous_fst) hWC).mono fun ζ hζ ↦
        (by linarith [hζ.1.1, le_max_right T₀ 0] : (0 : ℝ) < ζ.1), fun ζ hζ ↦ ?_⟩
  refine (norm_scaledEndError_le ω q Je _ _ ((hMR ζ hζ).trans (le_max_left M 0))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hR ζ ⟨by simp only [mem_Ioi]; linarith [hζ.1.1], hζ.2⟩)
    (by positivity)

/-- If the conformal factor `r √ρ` read in a band chart lies between `a > 0` and `b` at `ζ`, then
the area factor `ρ r²` is at most `b²` there. -/
private theorem mul_sq_scale_le_sq_of_le_scale_mul_sqrt {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)
    {ρ : ℝ × ℝ → ℝ} {a b : ℝ} (ha : 0 < a) {ζ : ℝ × ℝ} (hρa : a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ b) : ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 ≤ b ^ 2 := by
  have hs : 0 < √(ρ (Φ.chart ζ)) := pos_of_mul_pos_right (ha.trans_le hρa) (Φ.scale_pos ζ).le
  calc ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 = (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_pos.1 hs).le, mul_comm]
    _ ≤ b ^ 2 := pow_le_pow_left₀ (mul_nonneg (Φ.scale_pos ζ).le hs.le) hρb 2

/-- **The pre-gluing error at a translated end in `Lᵖ` of the metric.** Let `Φ` be a conformal band
chart of an open set `U` with chart `ζ ↦ φ'_q(ζ) + (c, 0)` and the conformal scale of `φ'_q`,
mapping the part `s > 0` into `U`, and let the conformal factor `r √ρ` of a weight `ρ` read in the
chart lie between `a > 0` and `b` on the part `s ≥ 0`. Let `K` be a perturbation whose translated
datum `w ↦ K(c + w)` is `H_q(t) dt` beyond the height `T₀` of the end `q`, for a one-periodic `C²`
Hamiltonian `H_q`, and let the structures `J` be a continuous family `J_q(t)` there. Let `u` be `C¹`
on `U` and solve there the Floer equation of `K`, with `u` read in the chart converging to a
one-periodic orbit `x` of the end Hamiltonian `H'_q` in `C¹` at the exponential rate `κ > 0`, and
let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_q, H'_q)` converging to `x` at the
same rate as `s → -∞`. Then for every exponent `p` and every large `R` the Floer operator of the map
`w_R = preglueAffineEnd c 1 q x u v R` pre-glued at the translated end, measured in the metric
`ρ (ds² + dt²)`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in `Lᵖ(U, ρ ds dt)` with norm at
most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ}
    (hρ : AEMeasurable ρ (volume.restrict U)) {q : Puncture} {c : ℝ} (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = fun ζ ↦ positiveEndChart q ζ + (c, 0))
    (hΦs : Φ.scale = positiveEndChartScale q) (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    {a b : ℝ} (ha : 0 < a) (hρa : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → a ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρb : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ b)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + 1 * w) y).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ + (c, 0)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart q ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s)) (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 q x u v R) z) p (ConformalSobolev.areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c 1 q x u v R) z) p
          (ConformalSobolev.areaMeasure U ρ)).toReal ≤ C' * Real.exp (-(κ * R)) := by
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx
  have hUq' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : positiveEndChart q ζ + (c, 0) ∈ U := by
    simpa only [hΦc] using hUq ζ hζ
  obtain ⟨c', hc'⟩ := exists_eventually_continuousOn_and_norm_scaledEndError_le_of_translate ω hU
    hUq' hKH hH hHs hJq hJc hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx
  refine ⟨(2 * b ^ 2) ^ p.toReal⁻¹ * (c' / a), ?_⟩
  filter_upwards [hc', eventually_ge_atTop (max T₀ 1 + 2)] with R ⟨hcont, hbd⟩ hRT
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN0 (ζ : ℝ × ℝ) (hζ : ζ ∈ N) : 0 ≤ ζ.1 := by linarith [hζ.1.1, le_max_right T₀ 1]
  -- On `U`, the Floer operator of `w_R` is `λ⁻¹ 1_N Ψ` read in the band coordinates, for the
  -- scaled end error `Ψ` of `w_R` read in the chart.
  have hg : (fun z ↦ ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd c 1 q x u v R) z) =ᵐ[volume.restrict U] fun z ↦
        (Φ.scale (Φ.bandCoord z))⁻¹ • N.indicator (scaledEndError ω q
          (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap) (positiveEndHamiltonian H q)
          (fun ζ ↦ preglueAffineEnd c 1 q x u v R (positiveEndChart q ζ + (c, 0))))
          (Φ.bandCoord z) := by
    filter_upwards [ae_restrict_mem hU.measurableSet, Φ.ae_ne_center] with z hzU hzc
    have hz : positiveEndChart q (Φ.bandCoord z) + (c, 0) = z := by
      have h := Φ.chart_bandCoord hzc
      rwa [hΦc] at h
    have key := floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_translate ω hU hKH hH hHs
      hJq hx₁ hxp hu huF hv hvp hvF (by linarith) (Φ.bandCoord_mem z).2 (by rwa [hz])
    rw [hz] at key
    rw [key, hΦs]
  -- The change of variables along the band chart, where `ρ r² ≤ b²`.
  have hN2 : StripSobolev.stripMeasure N = ENNReal.ofReal 2 := by
    rw [StripSobolev.stripMeasure_Icc_prod_Icc]
    ring_nf
  obtain ⟨h₁, h₂⟩ := Φ.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator hρ
    (measurableSet_Icc.prod measurableSet_Icc) (by rw [hN2]; exact ENNReal.ofReal_ne_top) ha
    (fun ζ hζ ↦ hρa ζ (hN0 ζ hζ))
    (fun ζ hζ ↦ mul_sq_scale_le_sq_of_le_scale_mul_sqrt Φ ha (hρa ζ (hN0 ζ hζ)) (hρb ζ (hN0 ζ hζ)))
    (hcont.aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)) hbd hg p
  have hc0 : 0 ≤ c' * Real.exp (-(κ * R)) :=
    (norm_nonneg _).trans (hbd (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  have hK : 0 ≤ (2 * b ^ 2) ^ p.toReal⁻¹ := by positivity
  have he : (2 * b ^ 2) ^ p.toReal⁻¹ * (c' / a) * Real.exp (-(κ * R)) =
      (2 * b ^ 2) ^ p.toReal⁻¹ * (c' * Real.exp (-(κ * R)) / a) := by ring
  refine ⟨h₁, ENNReal.toReal_le_of_le_ofReal (he ▸ mul_nonneg hK (div_nonneg hc0 ha.le))
    (h₂.trans_eq ?_)⟩
  rw [he, hN2, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_comm (b ^ 2)]

end SymplecticForm

end TauCeti
