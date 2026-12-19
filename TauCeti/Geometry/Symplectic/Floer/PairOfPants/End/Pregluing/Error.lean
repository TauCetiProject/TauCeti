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
# The Newton estimates at a moved end of a domain with a band chart

Let `U` be an open set of the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, with a conformal weight
`ρ`, and let one of its ends be the end `q` of the pair of pants moved by an affine map
`A(w) = c + a w`, `a ≠ 0`: a conformal band chart `Φ` of `U` (`TauCeti.ConformalBandChart`) whose
chart is `A ∘ φ'_q`, for the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), and whose
conformal scale is `|a|` times that of `φ'_q`. On the part `s ≥ 0` of the end, let the conformal
factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart lie between two positive constants
`r₀` and `r₁`. The ends of the pair of pants `ℂ ∖ {0, 1}` (`A = id`), its output end recentred at
`c ∈ [0, 1]` (`A(w) = c + w`), on which the input-exchange family lives, the ends of the capped
surface `ℂ ∖ {1}`, and the input ends `c_i + a_i φ'_0` of the spheres with moving input ends, on
which the associativity family lives, are such ends.

Let `u` solve on `U` the Floer equation of a Hamiltonian perturbation `K` which, read through the
moved end, is `H_q(t) dt` far out, for almost complex structures equal to `J_q(t)` there; let `u`
converge along the end to an orbit `x` in `C¹` at an exponential rate `κ > 0`, and let `v` be a
Floer cylinder converging to `x` at the same rate as `s → -∞`. Gluing the broken configuration
corrects the map `w_R = preglueAffineEnd c a q x u v R` pre-glued at the moved end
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
  On the neck the moved chart pulls `K` back to the cylindrical datum. The Floer operator of the
  end data along `w_R` read in the chart is then `a F(w_R)`, where the complex number `a` acts on
  `V` as `Re a - Im a J`, read through `φ'_q`; this is the scaled end error
  (`TauCeti.SymplecticForm.scaledEndError`) of the pre-glued pair of pants of `u ∘ A`, which is
  `O(e^{-κ R})` (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le`). Inverting
  `Re a - Im a J` costs the factor `1 + ‖J‖`, which stays bounded since `w_R` is close to `x` on the
  neck. The change of variables along `Φ`
  (`TauCeti.ConformalBandChart.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`)
  then gives the bound, with the constant `(2 r₁²)^(1 / p) / r₀`.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `U` by a constant
  independent of `R`, when the derivative of `u` in the metric and that of `v` are bounded (in the
  namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart`).
  Below the neck `w_R` is `u` near every point; this needs `U` to avoid the moved centre
  `c + a e_q` of the end, unless the end is the output end, whose centre is not a puncture and near
  which `w_R` is `u` (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq`). Beyond it, read in the
  chart, `w_R` is the pre-glued cylinder of `u` read there and `v`, whose derivative is bounded
  uniformly in `R` (`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`), and
  `r √ρ ≥ r₀` converts the bound back to the metric.

These are the estimates at a moved end of any domain of the corresponding statements at a fixed
end of the pair of pants (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`, and
`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`, which is
derived from the bound here). The third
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
open TauCeti.Complex (realChart contDiff_realChart fderiv_realChart_apply
  realChart_add_mul_realChart_sub_div realChart_sub_div_realChart_add_mul)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- **The `t`-derivative of the pre-glued map beyond the neck.** At a point `z` other than the
moved centre `c + a e_q` of the end, beyond the height `R - 1` of the end moved by
`A(w) = c + a w`, the `t`-derivative of `w_R = preglueAffineEnd c a q x u v R` in the metric is at
most `D' / r₀`, when the derivative of the pre-glued cylinder of `u` read in the chart `A ∘ φ'_q`
and `v` is at most `D'` beyond `R - 1` and `r₀ ≤ r √ρ` beyond the height `0`. -/
private theorem norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hρr₀ : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → r₀ ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {x : ℝ → V}
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {R D' : ℝ} (hR1 : 1 ≤ R)
    (hD' : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (preglue x (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) v R)
        (ζ - (R, 0))‖ ≤ D')
    {z : ℝ × ℝ} (hzc : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter)
    (hge : R - 1 ≤ (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1) :
    ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c a q x u v R) z (0, 1)‖ ≤ D' / r₀ := by
  set z' := realChart (fun w ↦ (w - c) / a) z
  -- Read `z` in the chart at a point `ζ` with angular coordinate in `[0, 1)`.
  set ζ := endBandCoord q z' with hζ
  have hζ1 : ζ.1 = (positiveEndCoord q z').1 := by rw [hζ, endBandCoord_apply]
  have hζz : Φ.chart ζ = z := by
    rw [hΦc, comp_apply, positiveEndChart_endBandCoord q
      (equivRealProdCLM_symm_realChart_sub_div_ne ha hzc), realChart_add_mul_realChart_sub_div ha]
  rw [← hζz]
  refine (Φ.norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div _ ζ
    (Real.sqrt_nonneg _)).trans ?_
  -- In the chart the pre-glued map is the pre-glued cylinder of `u` read there and `v`.
  have hW : preglueAffineEnd c a q x u v R ∘ Φ.chart = fun y ↦
      preglue x (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) v R (y - (R, 0)) := by
    rw [hΦc]
    exact preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart ha hxp hvp hR1
  rw [hW, fderiv_comp_sub]
  have hDζ := hD' ζ (by rw [hζ1]; exact hge) (Ico_subset_Icc_self (endBandCoord_mem q z').2)
  exact div_le_div₀ ((norm_nonneg _).trans hDζ) hDζ hr₀ (hρr₀ ζ (by rw [hζ1]; linarith))

/-- **The `t`-derivative of the map pre-glued at a moved end is bounded uniformly in the gluing
parameter.** Let `Φ` be a conformal band chart of an open set `U` with chart `A ∘ φ'_q` for an
affine map `A(w) = c + a w`, `a ≠ 0`, mapping the part `s > 0` into `U`, and let the conformal
factor `r √ρ` of a weight `ρ` read in the chart lie between `r₀ > 0` and `r₁` on the part `s ≥ 0`.
Let `U` avoid the moved centre `c + a e_q` of the end, unless `q` is the output end. Let `u` be
differentiable on `U` with derivative at most `B` in the metric `ρ (ds² + dt²)`, let `v` be
differentiable with derivative at most `B`, of period one in `t`, and let `x` be a loop of period
one with derivative `X`. Suppose that `u` read in the chart converges to `x` in `C¹` as `s → ∞`,
and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the
`t`-derivative of the map `w_R = preglueAffineEnd c a q x u v R` pre-glued at the moved end,
measured in the metric, is bounded on `U` by a constant independent of every large gluing
parameter `R`. -/
theorem
exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    (hUc : q = inf ∨ ∀ z ∈ U, Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hρr₀ : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → r₀ ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρr₁ : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ r₁)
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u U) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ U,
      ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c a q x u v R) z (0, 1)‖ ≤ B' := by
  -- Beyond the height `0`, `u` read in the chart is differentiable with derivative at most
  -- `2 B r₁`, since `r √ρ ≤ r₁` there.
  have hUφ (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      DifferentiableAt ℝ (u ∘ Φ.chart) ζ ∧ ‖fderiv ℝ (u ∘ Φ.chart) ζ‖ ≤ 2 * B * r₁ := by
    have hS := hUq ζ hζ
    have hdu : DifferentiableAt ℝ u (Φ.chart ζ) := hu.differentiableAt (hU.mem_nhds hS)
    have hsq : 0 < √(ρ (Φ.chart ζ)) :=
      pos_of_mul_pos_right (hr₀.trans_le (hρr₀ ζ hζ.le)) (Φ.scale_pos ζ).le
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (huB _ hS)
    exact ⟨hdu.comp ζ (Φ.differentiable_chart ζ), (Φ.norm_fderiv_comp_chart_le hdu hsq
      (huB _ hS)).trans (mul_le_mul_of_nonneg_left (hρr₁ ζ hζ.le) (by positivity))⟩
  rw [hΦc] at hUφ
  -- Beyond the height `R - 1`, the pre-glued cylinder of `u` read in the chart and `v` has
  -- derivative bounded uniformly in `R`.
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun _ hζ ↦ (hUφ _ hζ).1) hv hκ (fun _ hζ ↦ (hUφ _ hζ).2) hvB hux hdux hvx
  refine ⟨max B (D' / r₀), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  have hR1 : 1 ≤ R := by linarith
  -- Near a point where `w_R` agrees with `u`, the bound is that of `u`.
  have hle_u (h : preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] u) :
      ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c a q x u v R) z (0, 1)‖ ≤ max B (D' / r₀) := by
    refine le_max_of_le_left ?_
    rw [h.fderiv_eq, ← smul_apply]
    exact (le_opNorm _ _).trans (by simpa using huB z hz)
  by_cases hzc : Complex.equivRealProdCLM.symm z = c + a * q.endCenter
  · -- At the moved centre the end is the output end, near whose centre `w_R` is `u`.
    obtain rfl : q = inf := hUc.resolve_right fun h ↦ h z hz hzc
    rw [endCenter_inf, mul_zero, add_zero] at hzc
    have hz' : z = Complex.equivRealProdCLM c := by
      rw [← hzc, ContinuousLinearEquiv.apply_symm_apply]
    exact hle_u (hz' ▸ preglueAffineEnd_inf_eventuallyEq ha hR1)
  rcases lt_or_ge (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1 (R - 1)
    with hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    exact hle_u (preglueAffineEnd_eventuallyEq_of_lt ha hzc hlt)
  exact le_max_of_le_right (norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart ha
    Φ hΦc hr₀ hρr₀ hxp hvp hR1 hR hzc hge)

end Floer

namespace SymplecticForm

open Floer

/-- Turning `r (Re a v - Im a J v)` back through `a ≠ 0` with `|a|⁻¹ (Re a + Im a J)` gives
`|a| r v`, since `(Re a + Im a J) (Re a - Im a J) = |a|²`. -/
private theorem inv_norm_smul_smul_add_smul_apply_smul_smul_sub_smul
    (J : AlmostComplexStructure V) {a : ℂ} (ha : a ≠ 0) (r : ℝ) (v : V) :
    ‖a‖⁻¹ • (a.re • (r • (a.re • v - a.im • J v)) + a.im • J (r • (a.re • v - a.im • J v))) =
      (‖a‖ * r) • v := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hn2 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [AlmostComplexStructure.apply_smul, AlmostComplexStructure.apply_sub,
    AlmostComplexStructure.apply_apply]
  match_scalars
  · field_simp
    linear_combination r * hn2
  · ring

variable [FiniteDimensional ℝ V]

/-- The scaled end error `S` of the end data along `W` turned back through the scale `a` of a moved
end: `|a|⁻¹ (Re a S + Im a J_e S)` at `ζ`. Where `W = (w ∘ A) ∘ φ'_q` for `A(w) = c + a w` and the
data of the domain are the end data read through `A`, it is `|a| λ F(w)` at `A(φ'_q ζ)`, the
conformal scale of the moved chart times the Floer operator of `w`
(`smul_floerOperator_eq_movedEndError`). -/
private noncomputable def movedEndError (ω : SymplecticForm V) (q : Puncture) (a : ℂ)
    (Je : ℝ → V → V →L[ℝ] V) (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) (ζ : ℝ × ℝ) : V :=
  ‖a‖⁻¹ • (a.re • scaledEndError ω q Je He W ζ +
    a.im • Je ζ.2 (W ζ) (scaledEndError ω q Je He W ζ))

/-- The derivative of the moved chart `A ∘ φ'_q` along `(1, 0)` is `a` times that of `φ'_q`, read as
complex numbers. -/
private theorem fderiv_realChart_add_mul_comp_positiveEndChart_one_zero (q : Puncture) (c a : ℂ)
    (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ (1, 0) =
      Complex.equivRealProdCLM
        (a * Complex.equivRealProdCLM.symm (fderiv ℝ (positiveEndChart q) ζ (1, 0))) := by
  rw [fderiv_realChart_add_mul_comp_positiveEndChart, ContinuousLinearMap.comp_apply,
    fderiv_realChart_apply ((hasDerivAt_const_mul a).const_add c)]

/-- **The Floer operator at a point of a moved end, from its reading in the chart.** At a point
`ζ` beyond the height `T₀` of the end `q` moved by `A(w) = c + a w`, where the structures are
`J_q(t)` and the moved datum is `H_q(t) dt`, the conformal scale `|a| λ` of the moved chart times
the Floer operator of `K` along a map `w` differentiable at `A(φ'_q ζ)` is the scaled end error of
the end data along `w ∘ A` read in the chart `φ'_q`, turned back through `a`. -/
private theorem smul_floerOperator_eq_movedEndError (ω : SymplecticForm V) {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hJq : J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    (hw : DifferentiableAt ℝ w (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))) :
    (‖a‖ * positiveEndChartScale q ζ) •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) w
          (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) =
      movedEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q) ((w ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q)
        ζ := by
  -- The moved chart is holomorphic with nonzero derivative and pulls `K` back to the cylindrical
  -- datum of the end.
  have hKs := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le
    (K := K) hKH hζ
  have hKt := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le
    (K := K) hKH hH hζ
  have hd : DifferentiableAt ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ :=
    ((contDiff_realChart (n := 1) (by fun_prop)).differentiable one_ne_zero _).comp ζ
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
  have h := ω.floerOperator_comp_of_chart (contDiff_uncurry_positiveEndHamiltonian hHs) hd
    (isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ)
    (fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero q c ha ζ) hJq hKs hKt hw
  rw [stdComplexLineReal_eq, fderiv_realChart_add_mul_comp_positiveEndChart_one_zero,
    Function.comp_apply, hJq] at h
  generalize ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) w
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = F at h ⊢
  generalize hJz : Jq ζ.2 (w (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))) = Jz at h
  -- Read through `φ'_q`, the operator in the chart is `α X - β J X` for `(α, β) = dφ'_q (1, 0)` and
  -- `X = Re a F - Im a J F`: the derivative of the moved chart is `a (α + β i)`.
  have hcyl : ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
      ((w ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) ζ =
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • (a.re • F - a.im • Jz F) -
          (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 •
            Jq ζ.2 ((w ∘ realChart fun w ↦ c + a * w) (positiveEndChart q ζ))
              (a.re • F - a.im • Jz F) := by
    refine h.trans ?_
    rw [Function.comp_apply, hJz]
    simp only [Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, AlmostComplexStructure.apply_sub,
      AlmostComplexStructure.apply_smul, AlmostComplexStructure.apply_apply]
    module
  have hS := positiveEndChartScale_smul_eq_scaledEndError ω q (w := w ∘ realChart fun w ↦ c + a * w)
    hcyl
  -- Since `(Re a + Im a J) (Re a - Im a J) = |a|²`, the turned error is `|a| λ F`.
  rw [movedEndError, ← hS, Function.comp_apply, Function.comp_apply, hJz]
  exact (inv_norm_smul_smul_add_smul_apply_smul_smul_sub_smul Jz ha _ F).symm

/-- **The pre-gluing error at a point of the moved end.** Let `u` be `C¹` on an open set `U` and
solve there the Floer equation of `K`, whose moved datum is `H_q(t) dt` beyond the height `T₀` of
the end `q` moved by `A(w) = c + a w`, where the structures are `J_q(t)`. For `R ≥ max T₀ 1 + 1`,
at a point `A(φ'_q ζ)` of `U` with `ζ.2 ∈ [0, 1)` the Floer operator of the pre-glued map
`w_R = preglueAffineEnd c a q x u v R` is `(|a| λ)⁻¹ 1_N Ψ` at `ζ`, where
`N = [R - 1, R + 1] × [0, 1]` is the neck and `Ψ` is the scaled end error of `w_R ∘ A` read in the
chart `φ'_q`, turned back through `a`: below the neck `w_R` agrees with `u`, and beyond it with the
translate of the Floer cylinder `v`. -/
private theorem floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c a : ℂ}
    (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : max T₀ 1 + 1 ≤ R) {ζ : ℝ × ℝ} (hζt : ζ.2 ∈ Ico (0 : ℝ) 1)
    (hζU : realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c a q x u v R) (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) =
      (‖a‖ * positiveEndChartScale q ζ)⁻¹ • (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
        (movedEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q)
          ((preglueAffineEnd c a q x u v R ∘ realChart fun w ↦ c + a * w) ∘
            positiveEndChart q)) ζ := by
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 1]
  set z := realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) with hz_def
  -- The point `z` is not the moved centre of the end.
  have hzc : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter := by
    rw [hz_def, TauCeti.Complex.equivRealProdCLM_symm_realChart]
    exact fun h ↦ equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ
      (mul_left_cancel₀ ha (add_left_cancel h))
  have hzA : (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1 = ζ.1 := by
    rw [hz_def, realChart_sub_div_realChart_add_mul ha, fst_positiveEndCoord_positiveEndChart]
  rcases lt_or_ge ζ.1 (R - 1) with hlt | hge
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hN : ζ ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1.1]
    have hwu : preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] u :=
      preglueAffineEnd_eventuallyEq_of_lt ha hzc (by rwa [hzA])
    rw [indicator_of_notMem hN, smul_zero, ω.floerOperator_congr_of_eventuallyEq _ _ _ hwu]
    exact huF z hζU
  have hT₀ : T₀ ≤ ζ.1 := by linarith [le_max_left T₀ 1]
  have hsc : 0 < ‖a‖ * positiveEndChartScale q ζ :=
    mul_pos (norm_pos_iff.2 ha) (positiveEndChartScale_pos q ζ)
  have hwd : DifferentiableAt ℝ (preglueAffineEnd c a q x u v R) z :=
    (contDiffAt_preglueAffineEnd ha hx hxp hv hvp hR1 hzc
      (hu.contDiffAt (hU.mem_nhds hζU))).differentiableAt one_ne_zero
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · -- On the neck `|a| λ F(w_R)` is the turned scaled end error.
    rw [indicator_of_mem hζN,
      ← smul_floerOperator_eq_movedEndError ω ha hKH hH hHs hT₀ (hJq ζ hT₀) hwd, smul_smul,
      inv_mul_cancel₀ hsc.ne', one_smul]
  -- Beyond the neck `w_R` is the translate of `v` read in the chart, which solves the Floer
  -- equation there.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨hge, h'⟩, Ico_subset_Icc_self hζt⟩
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have h := ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
    ha hKH hH hHd hxp hvp hvF (by linarith) hT₀ h' (hJq ζ hT₀) hwd
  rw [indicator_of_notMem hζN, smul_zero]
  exact (ω.floerOperator_eq_zero_iff J _ _ _ z).2 h

/-- **The pre-gluing error on `U`, read in a band chart of the moved end.** Under the hypotheses of
`floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine`, for a conformal band chart `Φ` of
`U` with chart `A ∘ φ'_q` and conformal scale `|a| λ`, the Floer operator of
`w_R = preglueAffineEnd c a q x u v R` is almost everywhere on `U` the function `(|a| λ)⁻¹ 1_N Ψ`
read in the band coordinates of `Φ`, for the neck `N = [R - 1, R + 1] × [0, 1]` and the scaled end
error `Ψ` of `w_R ∘ A` read in the chart `φ'_q`, turned back through `a`. -/
private theorem floerOperator_preglueAffineEnd_ae_eq_inv_smul_indicator_of_bandChart
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c a : ℂ}
    (ha : a ≠ 0) (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    (hΦs : Φ.scale = fun ζ ↦ ‖a‖ * positiveEndChartScale q ζ)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : max T₀ 1 + 1 ≤ R) :
    (fun z ↦ ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd c a q x u v R) z) =ᵐ[volume.restrict U] fun z ↦
        (Φ.scale (Φ.bandCoord z))⁻¹ • (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (movedEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q)
            ((preglueAffineEnd c a q x u v R ∘ realChart fun w ↦ c + a * w) ∘
              positiveEndChart q))
          (Φ.bandCoord z) := by
  filter_upwards [ae_restrict_mem hU.measurableSet, Φ.ae_ne_center] with z hzU hzc
  have hz : realChart (fun w ↦ c + a * w) (positiveEndChart q (Φ.bandCoord z)) = z := by
    have h := Φ.chart_bandCoord hzc
    rwa [hΦc] at h
  have key := floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine ω hU ha hKH hH hHs
    hJq hx hxp hu huF hv hvp hvF hR (Φ.bandCoord_mem z).2 (by rwa [hz])
  rw [hz] at key
  rw [key, hΦs]

/-- **The domain solution read in the moved end.** Under the hypotheses of
`floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine` on `u`, at a point `ζ` beyond the
height `T₀` whose image `A(φ'_q ζ)` under the moved chart lies in `U`, the map `u ∘ A` read in the
chart `φ'_q` solves the cylindrical Floer equation of `(J_q, H'_q)`. -/
private theorem floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c a : ℂ}
    (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ U, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hζU : realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2)
      ((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) ζ = 0 := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  exact ω.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero ha hKH hH hHd hζ
    (hJq ζ hζ) ((hu.differentiableOn one_ne_zero _ hζU).differentiableAt (hU.mem_nhds hζU))
    ((ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ hζU))

/-- **The turned scaled end error on a set.** Where the map `W` is continuous, the scaled end error
`S` of the end data along `W` is continuous and at most `c`, and the structures `J_e(t)` along `W`
are bounded by `M`, the scaled end error turned back through a scale `a ≠ 0` is continuous and at
most `(1 + max M 0) c`: `|Re a|, |Im a| ≤ |a|`. -/
private theorem continuousOn_and_norm_movedEndError_le (ω : SymplecticForm V) (q : Puncture)
    {a : ℂ} (ha : a ≠ 0) {Je : ℝ → V → V →L[ℝ] V} (hJe : Continuous (uncurry Je))
    {He : ℝ → V → ℝ} {W : ℝ × ℝ → V} {N : Set (ℝ × ℝ)} (hW : ContinuousOn W N)
    (hS : ContinuousOn (scaledEndError ω q Je He W) N) {M c : ℝ}
    (hM : ∀ ζ ∈ N, ‖Je ζ.2 (W ζ)‖ ≤ M) (hSc : ∀ ζ ∈ N, ‖scaledEndError ω q Je He W ζ‖ ≤ c) :
    ContinuousOn (movedEndError ω q a Je He W) N ∧
      ∀ ζ ∈ N, ‖movedEndError ω q a Je He W ζ‖ ≤ (1 + max M 0) * c := by
  have hJW : ContinuousOn (fun ζ : ℝ × ℝ ↦ Je ζ.2 (W ζ)) N :=
    hJe.comp_continuousOn (continuous_snd.continuousOn.prodMk hW)
  refine ⟨continuousOn_const.smul ((continuousOn_const.smul hS).add
    (continuousOn_const.smul (hJW.clm_apply hS))), fun ζ hζ ↦ ?_⟩
  set S := scaledEndError ω q Je He W ζ
  have hJS : ‖Je ζ.2 (W ζ) S‖ ≤ max M 0 * ‖S‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((hM ζ hζ).trans (le_max_left M 0)) S
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hre := Complex.abs_re_le_norm a
  have him := Complex.abs_im_le_norm a
  have hSc' := hSc ζ hζ
  rw [movedEndError, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hna]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a.re| * ‖S‖ + |a.im| * ‖Je ζ.2 (W ζ) S‖ ≤ ‖a‖ * ‖S‖ + ‖a‖ * (max M 0 * ‖S‖) := by
        gcongr
    _ = ‖a‖ * ((1 + max M 0) * ‖S‖) := by ring
    _ ≤ ‖a‖ * ((1 + max M 0) * c) := by gcongr

/-- **The pre-gluing error at a moved end in `Lᵖ` of the metric.** Let `Φ` be a conformal band
chart of an open set `U` with chart `A ∘ φ'_q` for an affine map `A(w) = c + a w`, `a ≠ 0`, and
conformal scale `|a|` times that of `φ'_q`, mapping the part `s > 0` into `U`, and let the
conformal factor `r √ρ` of a weight `ρ` read in the chart lie between `r₀ > 0` and `r₁` on the part
`s ≥ 0`. Let `K` be a perturbation whose moved datum `w ↦ K(c + a w) ∘ a` is `H_q(t) dt` beyond the
height `T₀` of the end `q`, for a one-periodic `C²` Hamiltonian `H_q`, and let the structures `J`
be a continuous family `J_q(t)` there. Let `u` be `C¹` on `U` and solve there the Floer equation of
`K`, with `u` read in the chart converging to a one-periodic orbit `x` of the end Hamiltonian `H'_q`
in `C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t`
for `(J_q, H'_q)` converging to `x` at the same rate as `s → -∞`. Then for every exponent `p` and
every large `R` the Floer operator of the map `w_R = preglueAffineEnd c a q x u v R` pre-glued at
the moved end, measured in the metric `ρ (ds² + dt²)`, is exponentially small: `ρ^(-1/2) F(w_R)`
lies in `Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ}
    (hρ : AEMeasurable ρ (volume.restrict U)) {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (Φ : ConformalBandChart U)
    (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    (hΦs : Φ.scale = fun ζ ↦ ‖a‖ * positiveEndChartScale q ζ)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hρr₀ : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → r₀ ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρr₁ : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ r₁)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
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
      ‖u (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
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
            (preglueAffineEnd c a q x u v R) z) p (ConformalSobolev.areaMeasure U ρ) ∧
        (eLpNorm (fun z ↦ (√(ρ z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c a q x u v R) z) p
          (ConformalSobolev.areaMeasure U ρ)).toReal ≤ C' * Real.exp (-(κ * R)) := by
  set A := realChart (fun w ↦ c + a * w)
  have hA : ContDiff ℝ 1 A := contDiff_realChart (by fun_prop)
  have hUq' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : A (positiveEndChart q ζ) ∈ U := by
    simpa only [hΦc, Function.comp_apply] using hUq ζ hζ
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx
  -- On the part `s > 0` of the end, `û = u ∘ A` read in the end chart is `C¹`, and beyond the
  -- height `max T₀ 0` it solves the cylindrical equation of the end.
  have hU' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : ContDiffAt ℝ 1 ((u ∘ A) ∘ positiveEndChart q) ζ :=
    ((hu.contDiffAt (hU.mem_nhds (hUq' ζ hζ))).comp _ hA.contDiffAt).comp ζ
      (contDiff_positiveEndChart q 1).contDiffAt
  obtain ⟨c', hc'⟩ := ω.exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le q
    (u := u ∘ A) (T := max T₀ 0) (contDiff_uncurry_positiveEndHamiltonian hHs) hJc hx hxp hU'
    (fun ζ hζ ↦ floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_of_le ω hU ha
      hKH hH hHs hJq hu huF ((le_max_left T₀ 0).trans hζ.1.out.le)
      (hUq' ζ ((le_max_right T₀ 0).trans_lt hζ.1)))
    hv hvp (fun z _ ↦ hvF z) hκ hux hdux hvx hdvx
  -- Near the neck the pre-glued map stays close to `x`, where `J_q` is bounded by `M`.
  obtain ⟨M, hM⟩ := exists_eventually_norm_le_preglueEnd_comp hJc hx₁.continuous hxp hvp hκ
    (u := u ∘ A) hux hvx
  refine ⟨(2 * r₁ ^ 2) ^ p.toReal⁻¹ * ((1 + max M 0) * c' / r₀), ?_⟩
  filter_upwards [hc', hM, eventually_ge_atTop (max T₀ 1 + 2)] with R ⟨hcont, hbd⟩ hMR hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 1]
  -- Read through `A`, the pre-glued map is the pre-glued pair of pants of `û`.
  have hWw : preglueAffineEnd c a q x u v R ∘ A = preglueEnd q x (u ∘ A) v R :=
    preglueAffineEnd_comp_realChart_add_mul ha
  set W := (preglueAffineEnd c a q x u v R ∘ A) ∘ positiveEndChart q
  rw [← hWw] at hcont hbd hMR
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN0 (ζ : ℝ × ℝ) (hζ : ζ ∈ N) : 0 ≤ ζ.1 := by linarith [hζ.1.1, le_max_right T₀ 1]
  -- Read in the end chart, the pre-glued map is continuous on the part `s > 0`.
  have hWc : ContinuousOn W {ζ | 0 < ζ.1} := fun ζ hζ ↦ by
    simp only [W, hWw]
    exact ((contDiffAt_preglueEnd_positiveEndChart hx₁ hxp hvp hR1
      ((hu.contDiffAt (hU.mem_nhds (hUq' ζ hζ))).comp _ hA.contDiffAt) hv.contDiffAt).comp ζ
      (contDiff_positiveEndChart q 1).contDiffAt).continuousAt.continuousWithinAt
  -- The turned scaled end error is continuous on the neck and `O(e^{-κ R})` there.
  obtain ⟨hmc, hmb⟩ := continuousOn_and_norm_movedEndError_le ω q ha hJc
    (hWc.mono fun ζ hζ ↦ (by linarith [hζ.1.1, le_max_right T₀ 1] : (0 : ℝ) < ζ.1)) hcont hMR hbd
  -- On `U`, the Floer operator of `w_R` is `(|a| λ)⁻¹ 1_N Ψ` read in the band coordinates.
  have hg := floerOperator_preglueAffineEnd_ae_eq_inv_smul_indicator_of_bandChart ω hU ha Φ hΦc
    hΦs hKH hH hHs hJq hx₁ hxp hu huF hv hvp hvF (R := R) (by linarith)
  -- The change of variables along the band chart, where `ρ r² ≤ r₁²`.
  obtain ⟨h₁, h₂⟩ := Φ.memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck hρ
    hr₀ (fun ζ hζ ↦ hρr₀ ζ (hN0 ζ hζ))
    (fun ζ hζ ↦ Φ.mul_sq_scale_le_sq_of_scale_mul_sqrt_le (hρr₁ ζ (hN0 ζ hζ)))
    (hmc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) hmb hg p
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

end SymplecticForm

end TauCeti
