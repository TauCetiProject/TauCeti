/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Bounded difference quotients give weak derivatives

For a locally integrable `u : E → ℝ` on an open set `Ω`, a direction `v` and a real `t ≠ 0`, the
difference quotient of `u` is

`t⁻¹ * (u (x + t • v) - u x)`.

This file proves the `L²` form of the difference-quotient criterion for weak differentiability:
if the difference quotients of `u` in the direction `v` are bounded by `C` in `L²(K)` for
arbitrarily small `t`, on every compact `K ⊆ Ω`, then `u` has a weak derivative in the
direction `v` which lies in `L²(Ω)` with norm at most `C`.  This is the step of the
difference-quotient method that turns the uniform `L²` bounds on difference quotients of a weak
solution into membership of its derivatives in `L²`, as in the proof of interior `H²` regularity
for elliptic equations.

The criterion combines two results of independent use.

* The difference quotients of `u` converge to its distributional derivative: paired with a test
  function `φ`, they tend to `-∫ ∂_v φ * u` as `t → 0`.
* A distributional derivative that is bounded against the `L²` norm of test functions is an
  `L²` function: this is
  `TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le`, proved in
  `TauCeti.Analysis.Sobolev.TestFunctionLp`.

The criterion is stated for the exponent `2`, where every bounded functional on `L²(Ω)` is
represented by an element of `L²(Ω)`.

## Main declarations

* `TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul`: the difference
  quotients of a locally integrable function converge to its distributional derivative when
  paired with a test function.
* `MeasureTheory.LocallyIntegrableOn.eventually_integrable_inv_mul_sub_mul`: for small steps these
  pairings are integrable.
* `TauCeti.HasWeakLineDerivOn.integral_inv_mul_sub_mul_tendsto_integral_lineDerivOp_lineDerivOp_mul`
  — the difference quotients of a weak derivative converge to the second distributional derivative.
* `TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le`: the
  difference-quotient criterion.

The compact localization used here is
`MeasureTheory.LocallyIntegrableOn.exists_integrable_eqOn_add_of_isCompact`.

## References

* L. C. Evans, *Partial Differential Equations*, §5.8.2, Theorem 3.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.24.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped Distributions ENNReal InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure E} {Ω : Opens E}

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **Difference quotients converge to the distributional derivative.** If `u` is locally
integrable on `Ω` and `φ` is a test function on `Ω`, then as `t → 0` with `t ≠ 0`,

`∫ t⁻¹ * (u (x + t • v) - u x) * φ x → -∫ ∂_v φ * u`.

No differentiability of `u` is assumed: when `u` has a weak derivative `u'` in the direction `v`,
the limit is `∫ φ * u'`. -/
theorem integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, t⁻¹ * (u (x + t • v) - u x) * φ x ∂μ) (𝓝[≠] 0)
      (𝓝 (-∫ x, lineDeriv ℝ (φ : E → ℝ) x v * u x ∂μ)) := by
  obtain ⟨w, hw, hwadd⟩ := hu.exists_integrable_eqOn_add_of_isCompact Ω.isOpen
    φ.hasCompactSupport φ.tsupport_subset
  have hwS : EqOn w u (tsupport (φ : E → ℝ)) := fun x hx => by
    simpa using hwadd.self_of_nhds x hx
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v
  have hwt := htend.eventually hwadd
  have hφw : ∀ x, lineDeriv ℝ (φ : E → ℝ) x v * u x = lineDeriv ℝ (φ : E → ℝ) x v * w x := by
    intro x
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · rw [hwS hx]
    · simp [lineDeriv_of_notMem_tsupport hx]
  -- This is the case `X = ℝ` of the vector-valued limit, applied to the integrable `w`.
  have hlim := integral_smul_inv_smul_sub_tendsto_neg_integral_lineDeriv_smul (μ := μ)
    (φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) φ.hasCompactSupport hw.locallyIntegrable v
  simp_rw [smul_eq_mul, ← hφw] at hlim
  -- For small `t`, `u` and `w` agree where the integrand can be nonzero.
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hwt] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · simp only [ht x hx, hwS hx]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℝ E] in
/-- For small steps `t` the difference quotient of a function `u` locally integrable on `Ω`, times a
test function on `Ω`, is integrable. For large `t` this can fail, because `u` need not be integrable
near the translate of the support. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.eventually_integrable_inv_mul_sub_mul {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Integrable (fun x => t⁻¹ * (u (x + t • v) - u x) * φ x) μ := by
  obtain ⟨w, hw, hwadd⟩ := hu.exists_integrable_eqOn_add_of_isCompact Ω.isOpen
    φ.hasCompactSupport φ.tsupport_subset
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  filter_upwards [htend.eventually hwadd] with t ht
  refine ((((hw.comp_add_right (t • v)).sub hw).const_mul t⁻¹).mul_bdd
    φ.continuous.aestronglyMeasurable (Eventually.of_forall hM)).congr
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · have hwx : w x = u x := by simpa using hwadd.self_of_nhds x hx
    simp only [Pi.sub_apply, ht x hx, hwx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

open LineDeriv in
/-- **Difference quotients of a weak derivative.** If `g` is the weak derivative of `u` in the
direction `w` on `Ω` and `φ` is a test function on `Ω`, then as `t → 0` with `t ≠ 0`,

`∫ t⁻¹ * (g (x + t • v) - g x) * φ x → ∫ ∂_w ∂_v φ * u`.

The limit is the second distributional derivative of `u` in the directions `v` and `w`. -/
theorem HasWeakLineDerivOn.integral_inv_mul_sub_mul_tendsto_integral_lineDerivOp_lineDerivOp_mul
    {u g : E → ℝ} {w : E} (hg : HasWeakLineDerivOn μ Ω u g w) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Tendsto (fun t : ℝ => ∫ x, t⁻¹ * (g (x + t • v) - g x) * φ x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, ∂_{w} (∂_{v} φ) x * u x ∂μ)) := by
  have hparts := hg.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{v} φ)
  simp only [smul_eq_mul, ← TestFunction.lineDerivOp_apply] at hparts
  rw [hparts]
  simpa only [TestFunction.lineDerivOp_apply] using
    integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hg.locallyIntegrableOn_deriv φ v

/-- **The difference-quotient criterion for weak differentiability.** Let `u` be locally integrable
on `Ω` and `C ≥ 0`. Suppose that on every compact `K ⊆ Ω` the difference quotients of `u` in the
direction `v` satisfy

`‖t⁻¹ * (u (· + t • v) - u)‖_{L²(K)} ≤ C`

for arbitrarily small `t ≠ 0`. Then `u` has a weak derivative in the direction `v` on `Ω` that
lies in `L²(Ω)` and has norm at most `C`.

The hypothesis only asks for the bound frequently as `t → 0`; the usual hypothesis that it holds
for all sufficiently small `t ≠ 0` implies it by `Filter.Eventually.frequently`. -/
theorem exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      eLpNorm (fun x => t⁻¹ * (u (x + t • v) - u x)) 2 (μ.restrict K) ≤ ENNReal.ofReal C) :
    ∃ g : Lp ℝ 2 (μ.restrict Ω), ‖g‖ ≤ C ∧ HasWeakLineDerivOn μ Ω u g v := by
  refine exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le hu v hC fun φ => ?_
  set S := tsupport (φ : E → ℝ)
  have hS : IsCompact S := φ.hasCompactSupport
  obtain ⟨w, hw, hwadd⟩ := hu.exists_integrable_eqOn_add_of_isCompact Ω.isOpen
    hS φ.tsupport_subset
  have hwS : EqOn w u S := fun x hx => by simpa using hwadd.self_of_nhds x hx
  have htend : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v
  have hwt := htend.eventually hwadd
  have hlim := (integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hu φ v).abs
  rw [abs_neg] at hlim
  refine le_of_tendsto_of_frequently hlim
    (((hbound S φ.tsupport_subset hS).and_eventually (nhdsWithin_le_nhds hwt)).mono
      fun t ⟨ht, htw⟩ => ?_)
  -- On `S`, the difference quotient of `u` is that of the integrable function `w`.
  set D := fun x => t⁻¹ * (w (x + t • v) - w x)
  have hD : ∀ x ∈ S, t⁻¹ * (u (x + t • v) - u x) = D x := by
    intro x hx
    simp only [D, htw x hx, hwS hx]
  have hDmeas : AEStronglyMeasurable D μ :=
    aestronglyMeasurable_const.mul
      ((hw.comp_add_right (t • v)).aestronglyMeasurable.sub hw.aestronglyMeasurable)
  have hDbound : eLpNorm D 2 (μ.restrict S) ≤ ENNReal.ofReal C := by
    rw [← eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet hD)]
    exact ht
  have hint : ∫ x, t⁻¹ * (u (x + t • v) - u x) * φ x ∂μ = ∫ x in S, D x * φ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [hD x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hHolder : ‖∫ x in S, D x * φ x ∂μ‖ₑ ≤ ENNReal.ofReal C * eLpNorm (φ : E → ℝ) 2 μ := by
    let _ : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    calc ‖∫ x in S, D x * φ x ∂μ‖ₑ ≤ eLpNorm (fun x => D x * φ x) 1 (μ.restrict S) :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq
            (eLpNorm_one_eq_lintegral_eNorm (hDmeas.restrict.mul φ.aestronglyMeasurable)).symm
      _ ≤ eLpNorm D 2 (μ.restrict S) * eLpNorm (φ : E → ℝ) 2 (μ.restrict S) := by
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := 2) (q := 2) (r := 1)
            (· * ·) 1 continuous_mul hDmeas.restrict φ.aestronglyMeasurable
            (Eventually.of_forall fun _ => by simp [nnNorm_mul])
      _ ≤ ENNReal.ofReal C * eLpNorm (φ : E → ℝ) 2 μ :=
          mul_le_mul' hDbound (eLpNorm_restrict_le _ _ _ _)
  rw [hint, ← Real.norm_eq_abs, ← toReal_eNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top) hHolder

end TauCeti
