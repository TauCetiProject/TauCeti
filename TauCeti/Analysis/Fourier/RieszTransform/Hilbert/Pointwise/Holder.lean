/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Existence of the Hilbert transform at points of Hölder continuity

Folding the truncated integral of `TauCeti.hilbertTruncated` along `y = x ∓ t` writes it as an
integral of the odd difference of `f` around `x`:

`H^{(ε)} f (x) = π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t)) / t dt`

(`TauCeti.hilbertTruncated_eq_integral_Ioi`). When this odd difference, divided by `t`, is
integrable on `(0, ∞)`, the principal value exists and is the same integral from `0`
(`TauCeti.hasHilbertTransformAt_of_integrableOn_Ioi`). This is the case at a point near which
`f ∈ Lᵖ`, `1 ≤ p < ∞`, is Hölder continuous of positive order: near `0` the odd difference is
`O(t^r)`, and away from `0` it is integrable against `1 / t` by the absolute convergence of the
truncations (`TauCeti.hasHilbertTransformAt_of_holderOnWith`). Schwartz functions are Lipschitz,
so their principal value exists at every point (`SchwartzMap.hasHilbertTransformAt`).

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, §5.1.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {ε x : ℝ}

/-- The substitution `y = x - t` centres the truncated Hilbert integrand at `x`. -/
private theorem integrable_indicator_inv_smul_comp_sub
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    Integrable ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹ • f (x - t)) := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine (((integrable_indicator_iff hS).2 hf).comp_sub_left x).congr (.of_forall fun t ↦ ?_)
  by_cases ht : ε < |t|
  · simp [indicator_of_mem, ht]
  · simp [indicator_of_notMem, ht]

private theorem setIntegral_inv_sub_smul_eq_integral_indicator :
    ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y =
      ∫ t, ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹ • f (x - t)) t := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator hS, ← integral_sub_left_eq_self _ volume x]
  congr 1
  ext t
  by_cases ht : ε < |t|
  · simp [indicator_of_mem, ht]
  · simp [indicator_of_notMem, ht]

/-- Where `ε < |t|`, the centred truncated integrand plus its reflection is the odd difference of
`f` around `x`, divided by `t`. -/
private theorem indicator_inv_smul_comp_sub_add_comp_neg {t : ℝ} (ht : ε < |t|) :
    ({t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) t +
      {t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) (-t)) =
      t⁻¹ • (f (x - t) - f (x + t)) := by
  have h₂ : -t ∈ {t : ℝ | ε < |t|} := by simpa using ht
  rw [indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from ht), indicator_of_mem h₂,
    sub_neg_eq_add, inv_neg, neg_smul, smul_sub, ← sub_eq_add_neg]

/-- If the truncated integral at `x` converges absolutely, then the odd difference of `f` around
`x`, divided by `t`, is integrable on `(ε, ∞)`. -/
theorem integrableOn_Ioi_inv_smul_sub
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioi ε) := by
  have hG := integrable_indicator_inv_smul_comp_sub hf
  refine ((hG.add hG.comp_neg).integrableOn (s := Ioi ε)).congr_fun (fun t (ht : ε < t) ↦ ?_)
    measurableSet_Ioi
  rw [Pi.add_apply, indicator_inv_smul_comp_sub_add_comp_neg (ht.trans_le (le_abs_self t))]

/-- **The folded truncation.** If the truncated integral at `x` converges absolutely, then it is
the integral over `(ε, ∞)` of the odd difference of `f` around `x`, divided by `t`. -/
theorem hilbertTruncated_eq_integral_Ioi (hε : 0 ≤ ε)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated f ε x = Real.pi⁻¹ • ∫ t in Ioi ε, t⁻¹ • (f (x - t) - f (x + t)) := by
  rw [hilbertTruncated_def, setIntegral_inv_sub_smul_eq_integral_indicator,
    integral_eq_setIntegral_Ioi_add_comp_neg (integrable_indicator_inv_smul_comp_sub hf),
    setIntegral_congr_fun measurableSet_Ioi (g := (Ioi ε).indicator
      fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) fun t (ht : 0 < t) ↦ ?_,
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε]
  by_cases hεt : ε < t
  · rw [indicator_of_mem (show t ∈ Ioi ε from hεt),
      indicator_inv_smul_comp_sub_add_comp_neg (by rwa [abs_of_pos ht])]
  · have h₁ : t ∉ {t : ℝ | ε < |t|} := by simpa [abs_of_pos ht] using hεt
    have h₂ : -t ∉ {t : ℝ | ε < |t|} := by simpa [abs_of_pos ht] using hεt
    rw [indicator_of_notMem h₁, indicator_of_notMem h₂,
      indicator_of_notMem (show t ∉ Ioi ε from hεt), add_zero]

/-- **The principal value as an integral of the odd difference.** If the truncated integrals at
`x` converge absolutely for all small `ε > 0` and the odd difference of `f` around `x`, divided
by `t`, is integrable on `(0, ∞)`, then the principal value exists at `x` and is
`π⁻¹ ∫_0^∞ (f(x - t) - f(x + t)) / t dt`. -/
theorem hasHilbertTransformAt_of_integrableOn_Ioi
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0)) :
    HasHilbertTransformAt f
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (f (x - t) - f (x + t))) x := by
  have hcov : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] 0) fun ε ↦ Ioi ε :=
    aecover_Ioi_of_Ioi (a := id) (A := 0) (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [hasHilbertTransformAt_iff_tendsto]
  refine ((hcov.integral_tendsto_of_countably_generated hg).const_smul Real.pi⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf] with ε (hε : 0 < ε) hfε
  rw [hilbertTruncated_eq_integral_Ioi hε.le hfε,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hε.le]

/-- Near `0`, the odd difference of a function that is Hölder continuous of positive order on a
ball around `x`, divided by `t`, is dominated by an integrable power of `t`. -/
private theorem integrableOn_Ioo_inv_smul_sub_of_holderOnWith {δ : ℝ} (hδ : 0 < δ)
    {C r : ℝ≥0} (hr : 0 < r) (hH : HolderOnWith C r f (ball x δ)) :
    IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
  have hmem : ∀ t ∈ Ioo 0 δ, x - t ∈ ball x δ ∧ x + t ∈ ball x δ := fun t ht ↦ by
    simp only [mem_ball, Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg,
      abs_of_pos ht.1]
    exact ⟨ht.2, ht.2⟩
  have hcont : ContinuousOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
    refine (continuousOn_inv₀.mono fun t (ht : t ∈ Ioo 0 δ) ↦ ht.1.ne').smul
      ((?_ : ContinuousOn _ _).sub ?_)
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).1
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).2
  have hpow : IntegrableOn (fun t : ℝ ↦ ((C : ℝ) * 2 ^ (r : ℝ)) * t ^ ((r : ℝ) - 1))
      (Ioo 0 δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by linarith [NNReal.coe_pos.2 hr])
      ).const_mul _
  refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_))
  have ht0 : 0 < t := ht.1
  have hd := hH.dist_le (hmem t ht).1 (hmem t ht).2
  rw [Real.dist_eq, show x - t - (x + t) = -(2 * t) by ring, abs_neg,
    abs_of_pos (by positivity), Real.mul_rpow (by norm_num) ht0.le] at hd
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ← dist_eq_norm,
    Real.rpow_sub_one ht0.ne', mul_div_assoc', le_div_iff₀ ht0]
  calc t⁻¹ * dist (f (x - t)) (f (x + t)) * t = dist (f (x - t)) (f (x + t)) := by
        field_simp
    _ ≤ C * (2 ^ (r : ℝ) * t ^ (r : ℝ)) := hd
    _ = C * 2 ^ (r : ℝ) * t ^ (r : ℝ) := by ring

/-- **Existence at points of Hölder continuity.** If `f ∈ Lᵖ`, `1 ≤ p < ∞`, is Hölder continuous
of some positive order on a ball around `x`, then the principal value of its Hilbert transform
exists at `x` and equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t)) / t dt`. -/
theorem hasHilbertTransformAt_of_holderOnWith {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {δ : ℝ} (hδ : 0 < δ) {C r : ℝ≥0} (hr : 0 < r)
    (hH : HolderOnWith C r f (ball x δ)) :
    HasHilbertTransformAt f
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (f (x - t) - f (x + t))) x := by
  have hf' : ∀ ε > 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
    fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  refine hasHilbertTransformAt_of_integrableOn_Ioi
    (eventually_nhdsWithin_of_forall hf') ?_
  refine ((integrableOn_Ioo_inv_smul_sub_of_holderOnWith hδ hr hH).union
    (integrableOn_Ioi_inv_smul_sub (hf' _ (half_pos hδ)))).mono_set
    fun t (ht : 0 < t) ↦ ?_
  rcases lt_or_ge t δ with htδ | htδ
  · exact Or.inl ⟨ht, htδ⟩
  · exact Or.inr (show δ / 2 < t by linarith)

end TauCeti

/-- **The Hilbert transform of a Schwartz function.** The principal value of the Hilbert transform
of a Schwartz function exists at every point `x` and equals
`π⁻¹ ∫_0^∞ (φ(x - t) - φ(x + t)) / t dt`. -/
theorem SchwartzMap.hasHilbertTransformAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(ℝ, E)) (x : ℝ) :
    TauCeti.HasHilbertTransformAt φ
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (φ (x - t) - φ (x + t))) x := by
  have hL : LipschitzWith (SchwartzMap.seminorm ℝ 0 1 φ).toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) φ.differentiable fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (apply_nonneg _ _)]
      exact SchwartzMap.norm_fderiv_le_seminorm ℝ φ y
  exact TauCeti.hasHilbertTransformAt_of_holderOnWith le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 φ.integrable) one_pos one_pos
    (hL.holderWith.holderOnWith _)
