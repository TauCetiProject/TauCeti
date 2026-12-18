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
chart is the moved end chart `A ∘ φ'_q`, for the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`), and whose conformal scale is `|a|` times that of `φ'_q`, as
for the band chart `φ'_q` moved by `A` (`TauCeti.ConformalBandChart.affine`). On the part `s ≥ 0`
of the end, let the conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart lie
between two positive constants `m` and `M`. The input end at `1` of the capped surface
`ℂ ∖ {1}` and its output end recentred at `c ∈ [0, 1]` are such ends, translated by a real `c`
(`TauCeti.Floer.realChart_ofReal_add_one_mul_comp_positiveEndChart`), and so are the ends of the
pair of pants `ℂ ∖ {0, 1}` and its output end recentred at `c ∈ [0, 1]`, on which the
input-exchange family lives. The input ends of a sphere with moving input ends, at the centres `c i`
with the scales `a i`, are such ends with a scale `a ≠ 1`.

Let `u` solve on `U` the Floer equation of a Hamiltonian perturbation `K` whose datum read through
the moved end, `w ↦ K(A w) ∘ (a ·)`, is `H_q(t) dt` far out, for almost complex structures equal to
`J_q(t)` there; let `u` read in the moved end chart converge to an orbit `x` in `C¹` at an
exponential rate `κ > 0`, and let `v` be a Floer cylinder converging to `x` at the same rate as
`s → -∞`. Gluing the broken configuration corrects the map `w_R = preglueAffineEnd c a q x u v R`
pre-glued at the moved end (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1`
of the end and the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution by the Newton
iteration for the metric `ρ (ds² + dt²)` off finitely many punctures
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`). Two of its inputs
must be uniform in `R`, and this file proves them.

* **A small defect**: for every exponent `p`, `ρ^(-1/2) F(w_R)` lies in `Lᵖ(U, ρ ds dt)` with norm
  at most `C' e^{-κ R}` (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart`
  ). Below the neck `[R - 1, R + 1]` of the end `w_R` agrees with `u` near every point, so
  `F(w_R) = F(u) = 0`; beyond it `w_R` is the translate of `v` read in the chart, which solves the
  Floer equation there (in the namespace `TauCeti.SymplecticForm`,
  `isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart`). On
  the neck the moved chart pulls `K` back to the cylindrical datum, whose Floer operator along
  `w_R` read in the chart is that of `w_R` multiplied by `a` times the derivative of `φ'_q`, acting
  through `J`. So `|a| λ F(w_R) ∘ (A ∘ φ'_q)` is the scaled end error `Ψ` of the end data along
  `w_R` read in the chart (`TauCeti.SymplecticForm.scaledEndError`) multiplied by `a / |a|`
  through `J`, where `λ` is the conformal scale of `φ'_q`. Since `w_R ∘ A` is the pre-glued pair
  of pants of `u ∘ A` (`TauCeti.Floer.preglueAffineEnd_comp_realChart_add_mul`), `Ψ` is
  `O(e^{-κ R})` (in the namespace
  `TauCeti.SymplecticForm`, `exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le`),
  and `J` is bounded on the neck. The change of variables along `Φ` (in the namespace
  `TauCeti.ConformalBandChart`,
  `memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck`) then gives the
  bound.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `U` by a constant
  independent of `R`, when the derivative of `u` in the metric and that of `v` are bounded (in the
  namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart`).
  Below the neck `w_R` is `u` near every point; this needs `U` to avoid the moved centre
  `c + a e_q` of the end, unless the end is the output end, whose centre is not a puncture and near
  which `w_R` is `u` (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq`). Beyond it, read in the
  chart, `w_R` is the pre-glued cylinder of `u` read there and `v`, whose derivative is bounded
  uniformly in `R` (`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_le`), and
  `r √ρ ≥ m` converts the bound back to the metric.

These are the estimates at a moved end of any domain of the corresponding statements at a fixed end
of the pair of pants (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`, and
`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`, which is
derived from the bound here). The third input of the iteration, right inverses of the linearized
operator bounded uniformly in `R`, comes from the linear gluing theorems at the end.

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
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and of spheres
  with moving input ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction, its error estimate and gluing by the Newton iteration.
-/

public section

open Set Function Filter Topology MeasureTheory ContinuousLinearMap
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal
open TauCeti.Complex (realChart contDiff_realChart equivRealProdCLM_symm_realChart
  realChart_add_mul_realChart_sub_div fderiv_realChart_add_mul_comp_apply)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- Read in a band chart `Φ` of `U` at a point `ζ` with `ζ.1 > 0`, which `Φ` maps into `U`, a map
differentiable on `U` with derivative at most `B` in the metric `ρ (ds² + dt²)` is differentiable
with derivative at most `2 B M`, where `m ≤ r √ρ ≤ M` with `m > 0` beyond the height `0`. -/
private theorem differentiableAt_and_norm_fderiv_comp_chart_le_of_bandChart {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} (Φ : ConformalBandChart U)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U) {m M : ℝ} (hm : 0 < m)
    (hρm : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρM : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M) {u : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u U) {B : ℝ} (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    DifferentiableAt ℝ (u ∘ Φ.chart) ζ ∧ ‖fderiv ℝ (u ∘ Φ.chart) ζ‖ ≤ 2 * B * M := by
  have hS := hUq ζ hζ
  have hdu : DifferentiableAt ℝ u (Φ.chart ζ) := hu.differentiableAt (hU.mem_nhds hS)
  have hsq : 0 < √(ρ (Φ.chart ζ)) := pos_of_mul_pos_right
    (hm.trans_le (hρm ζ hζ.le)) (Φ.scale_pos ζ).le
  have hB := huB _ hS
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  exact ⟨hdu.comp ζ (Φ.differentiable_chart ζ), (Φ.norm_fderiv_comp_chart_le hdu hsq hB).trans
    (mul_le_mul_of_nonneg_left (hρM ζ hζ.le) (by positivity))⟩

/-- **The `t`-derivative of the pre-glued map beyond the neck.** At a point `z` other than the
moved centre of the end, beyond the height `R - 1` of the end moved by `A(w) = c + a w`, the
`t`-derivative of `w_R = preglueAffineEnd c a q x u v R` in the metric is at most `D' / m`, when
the derivative of the pre-glued cylinder of `u` read in the chart and `v` is at most `D'` beyond
`R - 1` and `m ≤ r √ρ` beyond the height `0`. -/
private theorem norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (Φ : ConformalBandChart U) (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    {m : ℝ} (hm : 0 < m) (hρm : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {R D' : ℝ} (hR1 : 1 ≤ R)
    (hD' : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (preglue x (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) v R)
        (ζ - (R, 0))‖ ≤ D')
    {z : ℝ × ℝ} (hzc : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter)
    (hge : R - 1 ≤ (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1) :
    ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c a q x u v R) z (0, 1)‖ ≤ D' / m := by
  set z' := realChart (fun w ↦ (w - c) / a) z
  have hz' : Complex.equivRealProdCLM.symm z' ≠ q.endCenter := by
    rw [equivRealProdCLM_symm_realChart]
    intro h
    rw [div_eq_iff ha] at h
    exact hzc (by linear_combination h)
  -- Read `z` in the chart at a point `ζ` with angular coordinate in `[0, 1)`.
  set ζ := endBandCoord q z' with hζ
  have hζ1 : ζ.1 = (positiveEndCoord q z').1 := by rw [hζ, endBandCoord_apply]
  have hζz : Φ.chart ζ = z := by
    rw [hΦc, Function.comp_apply, positiveEndChart_endBandCoord q hz',
      realChart_add_mul_realChart_sub_div ha]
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
  exact div_le_div₀ ((norm_nonneg _).trans hDζ) hDζ hm (hρm ζ (by rw [hζ1]; linarith))

/-- **The `t`-derivative of the map pre-glued at a moved end is bounded uniformly in the gluing
parameter.** Let `Φ` be a conformal band chart of an open set `U` whose chart is the end chart
`φ'_q` moved by `A(w) = c + a w`, `a ≠ 0`, mapping the part `s > 0` into `U`, and let the conformal
factor `r √ρ` of a weight `ρ` read in the chart lie between `m > 0` and `M` on the part `s ≥ 0`.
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
    (Φ : ConformalBandChart U) (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    (hUc : q = inf ∨ ∀ z ∈ U, Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter) {m M : ℝ}
    (hm : 0 < m) (hρm : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρM : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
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
  -- Beyond the height `R - 1`, the pre-glued cylinder of `u` read in the chart and `v` has
  -- derivative bounded uniformly in `R`.
  have hUφ (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) := by
    have h := differentiableAt_and_norm_fderiv_comp_chart_le_of_bandChart hU Φ hUq hm hρm hρM hu
      huB hζ
    rwa [hΦc] at h
  obtain ⟨D', hD'⟩ := exists_eventually_forall_norm_fderiv_preglue_le hx
    (fun _ hζ ↦ (hUφ _ hζ).1) hv hκ (fun _ hζ ↦ (hUφ _ hζ).2) hvB hux hdux hvx
  refine ⟨max B (D' / m), ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z hz
  have hR1 : 1 ≤ R := by linarith
  -- Near a point where `w_R` agrees with `u`, the bound is that of `u`.
  have hle_u (h : preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] u) :
      ‖(√(ρ z))⁻¹ • fderiv ℝ (preglueAffineEnd c a q x u v R) z (0, 1)‖ ≤ max B (D' / m) := by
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
  rcases lt_or_ge (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1 (R - 1) with
    hlt | hge
  · -- Below the neck the pre-glued map is `u`.
    exact hle_u (preglueAffineEnd_eventuallyEq_of_lt ha hzc hlt)
  exact le_max_of_le_right (norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart ha Φ
    hΦc hm hρm hxp hvp hR1 hR hzc hge)

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- The scaled end error of the end `q` moved by `w ↦ c + a w`: the scaled end error `Ψ` of the
end data along `W` (`TauCeti.SymplecticForm.scaledEndError`), multiplied by `a / |a|` through the
structure `J_e(t)` at `W(ζ)`, that is `|a|⁻¹ (Re a Ψ + Im a J_e Ψ)`. Where `W` is a map `w` read in
the moved end chart, it is `|a| λ F(w)` (`scale_smul_floerOperator_eq_affineScaledEndError`). -/
private noncomputable def affineScaledEndError (ω : SymplecticForm V) (q : Puncture) (a : ℂ)
    (Je : ℝ → V → V →L[ℝ] V) (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) (ζ : ℝ × ℝ) : V :=
  ‖a‖⁻¹ • (a.re • scaledEndError ω q Je He W ζ +
    a.im • Je ζ.2 (W ζ) (scaledEndError ω q Je He W ζ))

omit [FiniteDimensional ℝ V] in
/-- Multiplication by `a = Re a + i Im a` through an almost complex structure `j`, followed by a
real factor `r`, is inverted by `a / |a|²`: if `Ψ = r (Re a F - Im a j F)`, then
`|a| r F = |a|⁻¹ (Re a Ψ + Im a j Ψ)`. -/
private theorem norm_mul_smul_eq_inv_norm_smul_re_smul_add_im_smul
    (j : AlmostComplexStructure V) {a : ℂ} (ha : a ≠ 0) (r : ℝ) (F : V) :
    (‖a‖ * r) • F = ‖a‖⁻¹ • (a.re • r • (a.re • F - a.im • j F) +
      a.im • j (r • (a.re • F - a.im • j F))) := by
  have hsq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [j.apply_smul]
  calc (‖a‖ * r) • F = ‖a‖⁻¹ • r • ((a.re ^ 2 + a.im ^ 2) • F) := by
        rw [hsq, smul_smul, smul_smul]
        congr 1
        field_simp
    _ = ‖a‖⁻¹ • r • (a.re • (a.re • F - a.im • j F) + a.im • j (a.re • F - a.im • j F)) := by
        rw [j.smul_add_smul_apply_smul_sub_smul]
    _ = _ := by module

/-- At a point `ζ` beyond the height `T₀` of the end `q` moved by `A(w) = c + a w`, where the
structures are `J_q(t)` and the datum read through `A` is `H_q(t) dt`, the conformal scale
`|a| λ` of the moved end chart times the Floer operator of `K` along a map `w` differentiable at
`A(φ'_q(ζ))` is the scaled end error of the moved end along `w` read in the moved chart. -/
private theorem scale_smul_floerOperator_eq_affineScaledEndError (ω : SymplecticForm V)
    {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
    {T₀ : ℝ}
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
      affineScaledEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q) (w ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
        ζ := by
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) w
    (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
  set j := Jq ζ.2 (w (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)))
  -- The moved chart is holomorphic with nonzero derivative and pulls `K` back to the cylindrical
  -- datum of the end.
  have hd : Differentiable ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) :=
    (contDiff_realChart (n := 1) (by fun_prop)).differentiable one_ne_zero |>.comp
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero)
  have h := ω.floerOperator_comp_of_chart (contDiff_uncurry_positiveEndHamiltonian hHs) (hd ζ)
    (isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ)
    (fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero q c ha ζ) hJq
    (perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le hKH hζ)
    (perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le hKH hH
      hζ) hw
  -- The derivative of the moved chart is that of `φ'_q` multiplied by `a`.
  have hA : fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ (1, 0) =
      Complex.equivRealProdCLM
        (a * Complex.equivRealProdCLM.symm (fderiv ℝ (positiveEndChart q) ζ (1, 0))) :=
    fderiv_realChart_add_mul_comp_apply
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) c a (1, 0)
  simp only [comp_apply] at h
  rw [stdComplexLineReal_eq, hJq, hA] at h
  -- So the Floer operator of the end data along `w` read in the moved chart is that of `φ'_q` for
  -- the vector `(Re a - Im a J) F`.
  have h' : ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        ((w ∘ realChart (fun w ↦ c + a * w)) ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • (a.re • F - a.im • j F) -
        (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 •
          Jq ζ.2 ((w ∘ realChart (fun w ↦ c + a * w)) (positiveEndChart q ζ))
            (a.re • F - a.im • j F) := by
    refine h.trans ?_
    simp only [comp_apply]
    rw [j.apply_sub, j.apply_smul, j.apply_smul, j.apply_apply]
    simp only [Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    module
  rw [affineScaledEndError, ← comp_assoc, ← positiveEndChartScale_smul_eq_scaledEndError ω q h']
  simp only [comp_apply, LinearMap.coe_toContinuousLinearMap']
  exact norm_mul_smul_eq_inv_norm_smul_re_smul_add_im_smul j ha _ F

/-- **The scaled end error of a moved end is controlled by that of the end.**
`‖|a|⁻¹ (Re a Ψ + Im a J Ψ)‖ ≤ (1 + M) ‖Ψ‖` when `‖J‖ ≤ M`, since `|Re a|, |Im a| ≤ |a|`. -/
private theorem norm_affineScaledEndError_le (ω : SymplecticForm V) (q : Puncture) {a : ℂ}
    (ha : a ≠ 0) (Je : ℝ → V → V →L[ℝ] V) (He : ℝ → V → ℝ) (W : ℝ × ℝ → V) {ζ : ℝ × ℝ} {M : ℝ}
    (hM : ‖Je ζ.2 (W ζ)‖ ≤ M) :
    ‖affineScaledEndError ω q a Je He W ζ‖ ≤ (1 + M) * ‖scaledEndError ω q Je He W ζ‖ := by
  set Ψ := scaledEndError ω q Je He W ζ
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hJΨ : ‖Je ζ.2 (W ζ) Ψ‖ ≤ M * ‖Ψ‖ := (Je ζ.2 (W ζ)).le_of_opNorm_le hM Ψ
  rw [affineScaledEndError, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hna]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ ‖a‖ * ‖Ψ‖ + ‖a‖ * (M * ‖Ψ‖) :=
        add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm a) (norm_nonneg _))
          (mul_le_mul (Complex.abs_im_le_norm a) hJΨ (norm_nonneg _) hna.le)
    _ = _ := by ring

/-- The scaled end error of a moved end is continuous where the scaled end error of the end and
the map `W` are, for a continuous family `J_e`. -/
private theorem continuousOn_affineScaledEndError (ω : SymplecticForm V) (q : Puncture) (a : ℂ)
    {Je : ℝ → V → V →L[ℝ] V} (hJe : Continuous (uncurry Je)) {He : ℝ → V → ℝ} {W : ℝ × ℝ → V}
    {N : Set (ℝ × ℝ)} (hΨ : ContinuousOn (scaledEndError ω q Je He W) N)
    (hW : ContinuousOn W N) : ContinuousOn (affineScaledEndError ω q a Je He W) N := by
  have hJW := hJe.comp_continuousOn (continuous_snd.continuousOn.prodMk hW)
  exact continuousOn_const.smul ((continuousOn_const.smul hΨ).add
    (continuousOn_const.smul (hJW.clm_apply hΨ)))

omit [FiniteDimensional ℝ V] in
/-- For `R ≥ 1`, the map `w_R = preglueAffineEnd c a q x u v R` pre-glued at the end `q` moved by
`A(w) = c + a w`, read in the moved end chart `A ∘ φ'_q`, is continuous on the part `s > 0`, when
`u` is `C¹` on an open set containing the image of that part. -/
private theorem continuousOn_preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR : 1 ≤ R)
    (hu : ContDiffOn ℝ 1 u U) :
    ContinuousOn
      (preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
      {ζ | 0 < ζ.1} := fun ζ hζ ↦ by
  have hψ : ContinuousAt (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ :=
    ((contDiff_realChart (f := fun w ↦ c + a * w) (n := 0) (by fun_prop)).continuous.comp
      (contDiff_positiveEndChart q 0).continuous).continuousAt
  exact (ContinuousAt.comp (g := preglueAffineEnd c a q x u v R)
    (f := realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (x := ζ)
    (contDiffAt_preglueAffineEnd ha hx hxp hv hvp hR
      (equivRealProdCLM_symm_realChart_add_mul_positiveEndChart_ne_add_mul_endCenter q c ha ζ)
      (hu.contDiffAt (hU.mem_nhds (hUq ζ hζ)))).continuousAt hψ).continuousWithinAt

/-- **The pre-gluing error at a point of the moved end.** Let `u` be `C¹` on an open set `U` and
solve there the Floer equation of `K`, whose datum read through `A(w) = c + a w` is `H_q(t) dt`
beyond the height `T₀` of the end `q`, where the structures are `J_q(t)`. For
`R ≥ max T₀ 1 + 1`, at a point `A(φ'_q(ζ))` of `U` with `ζ.2 ∈ [0, 1)` the Floer operator of the
pre-glued map `w_R = preglueAffineEnd c a q x u v R` is `(|a| λ)⁻¹ 1_N Φ` at `ζ`, where
`N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ` is the scaled end error of the moved end along
`w_R` read in the moved chart: below the neck `w_R` agrees with `u`, and beyond it with the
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
        (affineScaledEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
          (positiveEndHamiltonian H q)
          (preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q))
        ζ := by
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 1]
  set z := realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) with hz_def
  -- The point `z` is not the moved centre of the end.
  have hzc : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter :=
    equivRealProdCLM_symm_realChart_add_mul_positiveEndChart_ne_add_mul_endCenter q c ha ζ
  rcases lt_or_ge ζ.1 (R - 1) with hlt | hge
  · -- Below the neck `w_R` agrees with `u` near `z`, and `F(u) = 0`.
    have hN : ζ ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1.1]
    have hwu : preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] u :=
      preglueAffineEnd_eventuallyEq_of_lt ha hzc (by
        rwa [hz_def, TauCeti.Complex.realChart_sub_div_realChart_add_mul ha,
          fst_positiveEndCoord_positiveEndChart])
    rw [indicator_of_notMem hN, smul_zero, ω.floerOperator_congr_of_eventuallyEq _ _ _ hwu]
    exact huF z hζU
  have hT₀ : T₀ ≤ ζ.1 := by linarith [le_max_left T₀ 1]
  have hsc : 0 < ‖a‖ * positiveEndChartScale q ζ :=
    mul_pos (norm_pos_iff.2 ha) (positiveEndChartScale_pos q ζ)
  have hwd : DifferentiableAt ℝ (preglueAffineEnd c a q x u v R) z :=
    (contDiffAt_preglueAffineEnd ha hx hxp hv hvp hR1 hzc
      (hu.contDiffAt (hU.mem_nhds hζU))).differentiableAt one_ne_zero
  by_cases hζN : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · -- On the neck `|a| λ F(w_R)` is the scaled end error of the moved end.
    rw [indicator_of_mem hζN,
      ← scale_smul_floerOperator_eq_affineScaledEndError ω ha hKH hH hHs hT₀ (hJq ζ hT₀) hwd,
      smul_smul, inv_mul_cancel₀ hsc.ne', one_smul]
  -- Beyond the neck `w_R` is the translate of `v` read in the chart, which solves the Floer
  -- equation there.
  have h' : R + 1 < ζ.1 := lt_of_not_ge fun h' ↦ hζN ⟨⟨hge, h'⟩, Ico_subset_Icc_self hζt⟩
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have h := ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
    ha hKH hH hHd hxp hvp hvF (by linarith) hT₀ h' (hJq ζ hT₀) hwd
  rw [indicator_of_notMem hζN, smul_zero]
  exact (ω.floerOperator_eq_zero_iff J _ _ _ z).2 h

/-- **The pre-gluing error on `U`, read in a band chart of the moved end.** Under the hypotheses
of `floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine`, for a conformal band chart `Φ`
of `U` with chart `A ∘ φ'_q`, `A(w) = c + a w`, and the conformal scale `|a| λ`, the Floer
operator of `w_R = preglueAffineEnd c a q x u v R` is almost everywhere on `U` the function
`(|a| λ)⁻¹ 1_N Ψ` read in the band coordinates of `Φ`, for the neck `N = [R - 1, R + 1] × [0, 1]`
and the scaled end error `Ψ` of the moved end along `w_R` read in the moved chart. -/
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
          (affineScaledEndError ω q a (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q)
            (preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q))
          (Φ.bandCoord z) := by
  filter_upwards [ae_restrict_mem hU.measurableSet, Φ.ae_ne_center] with z hzU hzc
  have hz : realChart (fun w ↦ c + a * w) (positiveEndChart q (Φ.bandCoord z)) = z := by
    have h := Φ.chart_bandCoord hzc
    rwa [hΦc] at h
  have key := floerOperator_preglueAffineEnd_eq_inv_smul_indicator_of_affine ω hU ha hKH hH hHs
    hJq hx hxp hu huF hv hvp hvF hR (Φ.bandCoord_mem z).2 (by rwa [hz])
  rw [hz] at key
  rw [key, hΦs]

/-- **The pre-gluing error at a moved end in `Lᵖ` of the metric.** Let `Φ` be a conformal band
chart of an open set `U` whose chart is the end chart `φ'_q` moved by `A(w) = c + a w`, `a ≠ 0`,
with conformal scale `|a|` times that of `φ'_q`, mapping the part `s > 0` into `U`, and let the
conformal factor `r √ρ` of a weight `ρ` read in the chart lie between `m > 0` and `M` on the part
`s ≥ 0`. Let `K` be a perturbation whose datum read through the moved end,
`w ↦ K(A w) ∘ (a ·)`, is `H_q(t) dt` beyond the height `T₀` of the end `q`, for a one-periodic
`C²` Hamiltonian `H_q`, and let the structures `J` be a continuous family `J_q(t)` there. Let `u`
be `C¹` on `U` and solve there the Floer equation of `K`, with `u` read in the moved chart
converging to a one-periodic orbit `x` of the end Hamiltonian `H'_q` in `C¹` at the exponential
rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_q, H'_q)`
converging to `x` at the same rate as `s → -∞`. Then for every exponent `p` and every large `R` the
Floer operator of the map `w_R = preglueAffineEnd c a q x u v R` pre-glued at the moved end,
measured in the metric `ρ (ds² + dt²)`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    (ω : SymplecticForm V) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ}
    (hρ : AEMeasurable ρ (volume.restrict U)) {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    (Φ : ConformalBandChart U) (hΦc : Φ.chart = realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    (hΦs : Φ.scale = fun ζ ↦ ‖a‖ * positiveEndChartScale q ζ)
    (hUq : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → Φ.chart ζ ∈ U)
    {m M : ℝ} (hm : 0 < m) (hρm : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hρM : ∀ ζ : ℝ × ℝ, 0 ≤ ζ.1 → Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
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
  have hUq' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U := by
    simpa only [hΦc, comp_apply] using hUq ζ hζ
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  -- On the part `s > 0` of the end, `û = u ∘ A` read in the end chart is `C¹`, and beyond the
  -- height `max T₀ 0` it solves the cylindrical equation of the end.
  have hU' (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) :
      ContDiffAt ℝ 1 ((u ∘ realChart (fun w ↦ c + a * w)) ∘ positiveEndChart q) ζ :=
    ((hu.contDiffAt (hU.mem_nhds (hUq' ζ hζ))).comp _
      (contDiff_realChart (f := fun w ↦ c + a * w) (by fun_prop)).contDiffAt).comp ζ
      (contDiff_positiveEndChart q 1).contDiffAt
  obtain ⟨c', hc'⟩ := ω.exists_eventually_continuousOn_and_norm_scaledEndError_preglueEnd_le q
    (u := u ∘ realChart (fun w ↦ c + a * w)) (T := max T₀ 0)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJc hx hxp hU'
    (fun ζ hζ ↦ by
      have hζ₀ : T₀ ≤ ζ.1 := (le_max_left T₀ 0).trans hζ.1.out.le
      have hS := hUq' ζ (lt_of_le_of_lt (le_max_right T₀ 0) hζ.1)
      exact floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero ω ha hKH hH hHd hζ₀
        (hJq ζ hζ₀) ((hu.differentiableOn one_ne_zero _ hS).differentiableAt (hU.mem_nhds hS))
        ((ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ hS)))
    hv hvp (fun z _ ↦ hvF z) hκ hux hdux hvx hdvx
  -- The structures along the neck are bounded.
  obtain ⟨M', hM'⟩ := exists_eventually_norm_le_preglueEnd_comp (q := q) hJc hx₁.continuous hxp hvp
    hκ (u := u ∘ realChart (fun w ↦ c + a * w)) hux hvx
  refine ⟨(2 * M ^ 2) ^ p.toReal⁻¹ * ((1 + max M' 0) * c' / m), ?_⟩
  filter_upwards [hc', hM', eventually_ge_atTop (max T₀ 1 + 2)] with R ⟨hcont, hbd⟩ hMR hRT
  have hR1 : 1 ≤ R := by linarith [le_max_right T₀ 1]
  -- Read in the moved chart, the pre-glued map is the pre-glued pair of pants of `û`.
  have hWw : preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q =
      preglueEnd q x (u ∘ realChart (fun w ↦ c + a * w)) v R ∘ positiveEndChart q := by
    rw [← preglueAffineEnd_comp_realChart_add_mul ha]
    rfl
  rw [← hWw] at hcont hbd hMR
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN0 (ζ : ℝ × ℝ) (hζ : ζ ∈ N) : 0 ≤ ζ.1 := by linarith [hζ.1.1, le_max_right T₀ 1]
  -- The scaled end error of the moved end is continuous on the neck.
  have hgc := continuousOn_affineScaledEndError ω q a hJc hcont
    ((continuousOn_preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart hU ha hUq' hx₁
      hxp hv hvp hR1 hu).mono fun ζ hζ ↦ (by linarith [hζ.1.1, le_max_right T₀ 1] : 0 < ζ.1))
  -- On `U`, the Floer operator of `w_R` is `(|a| λ)⁻¹ 1_N Ψ` read in the band coordinates.
  have hg := floerOperator_preglueAffineEnd_ae_eq_inv_smul_indicator_of_bandChart ω hU ha Φ hΦc hΦs
    hKH hH hHs hJq hx₁ hxp hu huF hv hvp hvF (R := R) (by linarith)
  -- The change of variables along the band chart, where `ρ r² ≤ M²`.
  obtain ⟨h₁, h₂⟩ := Φ.memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck hρ
    hm (fun ζ hζ ↦ hρm ζ (hN0 ζ hζ))
    (fun ζ hζ ↦ Φ.mul_sq_scale_le_sq_of_scale_mul_sqrt_le (hρM ζ (hN0 ζ hζ)))
    (hgc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))
    (fun ζ hζ ↦ (norm_affineScaledEndError_le ω q ha _ _ _
      ((hMR ζ hζ).trans (le_max_left M' 0))).trans
        (mul_le_mul_of_nonneg_left (hbd ζ hζ) (by positivity))) hg p
  exact ⟨h₁, h₂.trans_eq (by ring)⟩

end SymplecticForm

end TauCeti
