/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.Analysis.Convex.Minimax
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.EReal.BigOperators
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ENNReal
import TauCeti.MeasureTheory.Function.Lp.Integral.Caratheodory
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.LpSeminorm.ENNReal
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderExtremal
import TauCeti.MeasureTheory.Function.LpSeminorm.MixedNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.ENNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Add

/-!
# Weight selection by compact minimax

Let `a > 0`, let `μ` and `ν` be arbitrary measures, and let `f i` and `g i`, `i ∈ ι`, be almost
everywhere strongly measurable functions on the two measure spaces, for instance all pairs `f`,
`T f` for `T` in a family of operators and `f` in `Lᵖ(μ)`. This file characterizes the simultaneous
estimate

`‖(∑ i ∈ t, c i * ‖g i‖ ^ a) ^ (1/a)‖_{L^q(ν)} ≤ C ‖(∑ i ∈ t, c i * ‖f i‖ ^ a) ^ (1/a)‖_{Lᵖ(μ)}`

for all finite sets `t` and all coefficients `c i ≥ 0` by weighted `Lᵃ` estimates for the single
pairs `(f i, g i)`, in which one weight serves the whole family. The constant `C` is the same in
both conditions, and the exponents may be below one. Weights take values in `[0, ∞]`.

* **Exponents above `a`.** Let `p'` and `q'` be the conjugate exponents of `p / a` and `q / a`, so
  that `p, q ≥ a`. If `a < p < ∞` and `f i ∈ Lᵖ(μ)`, the simultaneous estimate gives, for every
  weight `w` in `L^{q'}(ν)`, a weight `v` with `‖v‖_{p'} ≤ ‖w‖_{q'}` and
  `‖g i‖_{Lᵃ(w dν)} ≤ C ‖f i‖_{Lᵃ(v dμ)}` for all `i`
  (`exists_weight_forall_eLpNorm_withDensity_le`). The converse holds if `q < ∞` and `g i ∈ L^q(ν)`
  (`eLpNorm_sum_le_of_forall_exists_weight`).
* **Exponents below `a`.** Let `1 + 1 / p' = a / p` and `1 + 1 / q' = a / q`, so that `p, q ≤ a`.
  If `q < a`, the simultaneous estimate gives, for every weight `v` in `L^{p'}(μ)`, a weight `w`
  with `‖w‖_{q'} ≤ ‖v‖_{p'}` and `‖g i‖_{Lᵃ(w⁻¹ dν)} ≤ C ‖f i‖_{Lᵃ(v⁻¹ dμ)}` for all `i`
  (`exists_weight_forall_eLpNorm_withDensity_inv_le`). The converse holds if `f i ∈ Lᵖ(μ)`, and it
  only needs the weighted estimates for those `i` for which `‖f i‖_{Lᵃ(v⁻¹ dμ)}` is finite
  (`eLpNorm_sum_le_of_forall_exists_weight_inv`).

If the family of pairs is closed under multiplication by nonnegative numbers, at least for the
norms, then the coefficients `c i` are not needed, and both directions combine to an equivalence
(`forall_eLpNorm_sum_le_iff_forall_exists_weight`,
`forall_eLpNorm_sum_le_iff_forall_exists_weight_inv`). For real exponents with `0 < a < min p q` or
`0 < p, q < a` this applies to a set `F` of maps on functions that send `Lᵖ(μ)` to `L^q(ν)` and are
positively homogeneous in norm. No linearity is needed
(`forall_eLpNorm_sum_apply_le_iff_forall_exists_weight`,
`forall_eLpNorm_sum_apply_le_iff_forall_exists_weight_inv`). Here `p' = p / (p - a)` for `a < p` and
`p' = p / (a - p)` for `p < a`.

## Proof

After taking `a`-th powers one may assume `a = 1` and that all functions have values in `[0, ∞]`.

For exponents above one, the weight `v` is sought in the closed ball of radius `‖w‖_{q'}` in
`L^{p'}`, which is weakly compact by reflexivity, as `1 < p < ∞`. The conditions
`∫ g i * w ≤ C * ∫ f i * v` are affine and weakly continuous in `v`. By Ky Fan's lemma
(`TauCeti.KyFan.exists_forall_le`) they have a common solution if every convex combination of them
has an approximate solution. For the combination with coefficients `c i` the solution is the
extremal weight in Hölder's inequality for `∑ i, c i * f i`, by the simultaneous estimate.

For exponents below one, the conditions `∫ g i / w ≤ C * ∫ f i / v` are convex in `w`, but the unit
ball of `L^{q'}` need not be convex, as `q' < 1` is possible. So one writes `w = (z⁺) ^ (2 / q')`
with `z` in a ball of the real space `L²` and `z⁺` its positive part, as a function with values in
`[0, ∞]`. The functionals `z ↦ ∫ g i * (z⁺) ^ (-2 / q')` have values in `[0, ∞]`, where negative
powers of `0` are `∞`. They are convex on all of `L²`, and weakly lower semicontinuous by Fatou's
lemma, so Ky Fan's lemma applies again. The extremal weight now comes from Hölder's inequality for
the exponents `1` and `q'`.

The converse statements use the same extremal weights
(`MeasureTheory.exists_eLpNorm_le_one_lintegral_enorm_mul_eq`,
`MeasureTheory.exists_eLpNorm_le_one_lintegral_enorm_mul_inv_eq`) and no compactness.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II.
  Probabilistic Methods and Operator Theory*, Springer, 2017, §8.2.b, 8.2.8–8.2.11, pp. 187–191.
* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. 106 (1984),
  533–547.
-/

public section

open MeasureTheory ENNReal Set
open scoped NNReal

namespace TauCeti

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-! ### Selection of an input weight -/

/-- The finite-combination step in the compactness argument for input weights, with real
coefficients. If a weight `v` with `‖v‖_{s'} ≤ R` solves a finite combination of the conditions
`A i ≤ C * ∫ h i * v`, then so does a point of the closed ball of radius `R` of the real space
`L^{s'}`. -/
private theorem exists_mem_closedBall_sum_mul_toReal_le {h : ι → α → ℝ≥0∞} {A : ι → ℝ≥0∞}
    {R s s' : ℝ≥0∞} [s.HolderConjugate s'] [Fact (1 ≤ s')] {C : ℝ≥0}
    (hh : ∀ i, eLpNorm (h i) s μ ≠ ∞) (hA : ∀ i, A i ≠ ∞) (hR : R ≠ ∞) {t : Finset ι} {c : ι → ℝ}
    (hc : ∀ i ∈ t, 0 ≤ c i) {v : α → ℝ≥0∞} (hv : eLpNorm v s' μ ≤ R)
    (hvt : ∑ i ∈ t, ((c i).toNNReal : ℝ≥0∞) * A i ≤
      C * ∑ i ∈ t, ((c i).toNNReal : ℝ≥0∞) * ∫⁻ x, h i x * v x ∂μ) :
    ∃ u ∈ Metric.closedBall (0 : Lp ℝ s' μ) R.toReal,
      ∑ i ∈ t, c i * (A i).toReal ≤ ∑ i ∈ t, c i * (C * ∫ x, (h i x).toReal * u x ∂μ) := by
  obtain ⟨u, hu, huv⟩ := Lp.exists_mem_closedBall_ae_eq_toReal hR hv
  have hvR := ne_top_of_le_ne_top hR hv
  have hB (i : ι) : ∫⁻ x, h i x * v x ∂μ ≠ ∞ := by
    simpa only [eNorm_eq_self] using lintegral_enorm_mul_enorm_ne_top (hh i) hvR
  have hu_eq (i : ι) : ∫ x, (h i x).toReal * u x ∂μ = (∫⁻ x, h i x * v x ∂μ).toReal := by
    rw [← integral_toReal_mul_toReal ((aestronglyMeasurable_of_eLpNorm_ne_top
      (hh i)).aemeasurable.mul (aestronglyMeasurable_of_eLpNorm_ne_top hvR).aemeasurable) (hB i)]
    exact integral_congr_ae (huv.mono fun x hx ↦ by simp only [hx])
  refine ⟨u, hu, ?_⟩
  have key := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hB i))) hvt
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hA i), ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hB i),
    Finset.mul_sum] at key
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
    (key.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_))
  · simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (hc i hi)]
  · simp only [hu_eq, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (hc i hi)]
    ring

/-- **Compactness for input weights.** Let `1 < s < ∞` and let `s'` be the conjugate exponent.
Suppose that for all finite combinations of the conditions `A i ≤ C * ∫ h i * v` with nonnegative
coefficients there is a solution `v` in the ball of radius `R` of `L^{s'}`. Then there is a common
solution of all conditions in this ball. -/
private theorem exists_forall_le_mul_lintegral_mul {h : ι → α → ℝ≥0∞} {A : ι → ℝ≥0∞}
    {R s s' : ℝ≥0∞} [s.HolderConjugate s'] {C : ℝ≥0} (hs₁ : 1 < s) (hs : s ≠ ∞)
    (hh : ∀ i, eLpNorm (h i) s μ ≠ ∞) (hA : ∀ i, A i ≠ ∞) (hR : R ≠ ∞)
    (H : ∀ (t : Finset ι) (d : ι → ℝ≥0), ∃ v : α → ℝ≥0∞, eLpNorm v s' μ ≤ R ∧
      ∑ i ∈ t, d i * A i ≤ C * ∑ i ∈ t, d i * ∫⁻ x, h i x * v x ∂μ) :
    ∃ v : α → ℝ≥0∞, eLpNorm v s' μ ≤ R ∧ ∀ i, A i ≤ C * ∫⁻ x, h i x * v x ∂μ := by
  have : Fact (1 ≤ s) := ⟨hs₁.le⟩
  have : Fact (1 ≤ s') := ⟨HolderConjugate.one_le s' s⟩
  have hs'₁ : 1 < s' := (HolderConjugate.lt_top_iff_one_lt s s').1 hs.lt_top
  have hs' : s' ≠ ∞ := ((HolderConjugate.lt_top_iff_one_lt s' s).2 hs₁).ne
  -- Integration against `h i` is a weakly continuous linear functional on `L^{s'}`.
  obtain ⟨L, hL⟩ : ∃ L : ι → Lp ℝ s' μ →L[ℝ] ℝ, ∀ i v, L i v = ∫ x, (h i x).toReal * v x ∂μ :=
    ⟨_, fun i ↦ ContinuousLinearMap.lpPairing_mul_toLp_left_eq_integral
      (memLp_toReal (HolderConjugate.ne_zero s s') (hh i))⟩
  have hLc (i : ι) : Continuous fun z : WeakSpace ℝ (Lp ℝ s' μ) ↦
      L i ((toWeakSpace ℝ (Lp ℝ s' μ)).symm z) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (Lp ℝ s' μ)) (L i)
  obtain ⟨_, ⟨v, hv, rfl⟩, hvL⟩ := KyFan.exists_forall_le
    (K := toWeakSpace ℝ (Lp ℝ s' μ) '' Metric.closedBall 0 R.toReal)
    (φ := fun i z ↦ ((-(C * L i ((toWeakSpace ℝ (Lp ℝ s' μ)).symm z)) : ℝ) : EReal))
    (b := fun i ↦ -(A i).toReal)
    ⟨_, mem_image_of_mem _ (Metric.mem_closedBall_self ENNReal.toReal_nonneg)⟩
    ((convex_closedBall _ _).linear_image (toWeakSpace ℝ (Lp ℝ s' μ)).toLinearMap)
    (isCompact_toWeakSpace_closedBall (Lp.surjective_inclusionInDoubleDual hs'₁ hs') _ _)
    (fun _ _ _ ↦ EReal.coe_ne_bot _)
    (fun i ↦ (continuous_coe_real_ereal.comp
      ((hLc i).const_mul (C : ℝ)).neg).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun i y _ z _ a b _ _ _ ↦ by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [map_add, map_smul, smul_eq_mul]
      exact le_of_eq (by ring))
    fun t c hc₀ _ ↦ by
      obtain ⟨v, hv, hvt⟩ := H t fun i ↦ (c i).toNNReal
      obtain ⟨u, hu, hut⟩ := exists_mem_closedBall_sum_mul_toReal_le hh hA hR
        (fun i hi ↦ (hc₀ i hi).le) hv hvt
      refine iInf₂_le_of_le _ (mem_image_of_mem _ hu) ?_
      simpa only [← EReal.coe_mul, ← EReal.coe_finsetSum, EReal.coe_le_coe_iff,
        LinearEquiv.symm_apply_apply, hL, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
        using hut
  refine ⟨fun x ↦ ENNReal.ofReal (v x), Lp.eLpNorm_ofReal_le_of_mem_closedBall hv, fun i ↦ ?_⟩
  have hvi := hvL i
  rw [EReal.coe_le_coe_iff, neg_le_neg_iff, LinearEquiv.symm_apply_apply, hL] at hvi
  calc A i = ENNReal.ofReal (A i).toReal := (ENNReal.ofReal_toReal (hA i)).symm
    _ ≤ ENNReal.ofReal (C * ∫ x, (h i x).toReal * v x ∂μ) := ENNReal.ofReal_le_ofReal hvi
    _ = C * ENNReal.ofReal (∫ x, (h i x).toReal * v x ∂μ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ C * ∫⁻ x, h i x * ENNReal.ofReal (v x) ∂μ := by
        gcongr
        exact ofReal_integral_toReal_mul_le _ _

/-- **Selection of an input weight**, for functions with values in `[0, ∞]`, an exponent
`1 < s < ∞` and any exponent `r ≥ 1`. For a finite combination the weight is the extremal weight in
Hölder's inequality. -/
private theorem exists_weight_forall_lintegral_mul_le {g : ι → β → ℝ≥0∞} {h : ι → α → ℝ≥0∞}
    {r r' s s' : ℝ≥0∞} [r.HolderConjugate r'] [s.HolderConjugate s'] {C : ℝ≥0}
    (hs₁ : 1 < s) (hs : s ≠ ∞) (hh : ∀ i, eLpNorm (h i) s μ ≠ ∞)
    (H : ∀ (t : Finset ι) (c : ι → ℝ≥0), eLpNorm (fun y ↦ ∑ i ∈ t, c i * g i y) r ν ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ t, c i * h i x) s μ)
    {w : β → ℝ≥0∞} (hw : eLpNorm w r' ν ≠ ∞) :
    ∃ v : α → ℝ≥0∞, eLpNorm v s' μ ≤ eLpNorm w r' ν ∧
      ∀ i, ∫⁻ y, g i y * w y ∂ν ≤ C * ∫⁻ x, h i x * v x ∂μ := by
  have hs'0 : s' ≠ 0 := HolderConjugate.ne_zero s' s
  have hg (i : ι) : eLpNorm (g i) r ν ≠ ∞ := by
    have h₁ : eLpNorm (g i) r ν ≤ C * eLpNorm (h i) s μ := by simpa using H {i} 1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hh i)) h₁
  have hgm (i : ι) : AEMeasurable (g i) ν :=
    (aestronglyMeasurable_of_eLpNorm_ne_top (hg i)).aemeasurable
  have hhm (i : ι) : AEMeasurable (h i) μ :=
    (aestronglyMeasurable_of_eLpNorm_ne_top (hh i)).aemeasurable
  refine exists_forall_le_mul_lintegral_mul hs₁ hs hh (fun i ↦ by
    simpa only [eNorm_eq_self] using lintegral_enorm_mul_enorm_ne_top (hg i) hw) hw fun t d ↦ ?_
  obtain ⟨v₀, hv₀, hv₀h⟩ := exists_eLpNorm_le_one_lintegral_enorm_mul_eq (q := s') hs
    (eLpNorm_finsetSum_const_mul_ne_top t d fun i _ ↦ hh i)
  simp only [eNorm_eq_self] at hv₀h
  refine ⟨fun x ↦ eLpNorm w r' ν * v₀ x, ?_, ?_⟩
  · rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hs'0)]
    exact mul_le_of_le_one_right' hv₀
  have h₁ : ∑ i ∈ t, d i * ∫⁻ x, h i x * (eLpNorm w r' ν * v₀ x) ∂μ =
      eLpNorm w r' ν * eLpNorm (fun x ↦ ∑ i ∈ t, d i * h i x) s μ := by
    rw [← hv₀h, ← lintegral_const_mul' _ _ hw]
    refine (lintegral_finsetSum_mul_mul _ (fun _ _ ↦ ENNReal.coe_ne_top) fun i _ ↦
      hhm i).symm.trans (lintegral_congr fun x ↦ ?_)
    ring
  calc ∑ i ∈ t, d i * ∫⁻ y, g i y * w y ∂ν
      = ∫⁻ y, (∑ i ∈ t, d i * g i y) * w y ∂ν :=
        (lintegral_finsetSum_mul_mul w (fun _ _ ↦ ENNReal.coe_ne_top) fun i _ ↦ hgm i).symm
    _ ≤ eLpNorm (fun y ↦ ∑ i ∈ t, d i * g i y) r ν * eLpNorm w r' ν := by
      simpa only [eNorm_eq_self] using
        lintegral_enorm_mul_enorm_le (p := r) (q := r') (fun y ↦ ∑ i ∈ t, d i * g i y) w
    _ ≤ C * eLpNorm (fun x ↦ ∑ i ∈ t, d i * h i x) s μ * eLpNorm w r' ν := by gcongr; exact H t d
    _ = _ := by rw [h₁]; ring

/-! ### Selection of an output weight -/

/-- The functional `z ↦ ∫ k * (z⁺) ^ (-κ)` on `L²`, with `z⁺` the positive part of `z`, as an
integral for the measure with density `k`. -/
private theorem lintegral_mul_ofReal_rpow_neg {k : β → ℝ≥0∞} (hk : AEMeasurable k ν) (κ : ℝ)
    (z : Lp ℝ 2 ν) : ∫⁻ y, k y * ENNReal.ofReal (z y) ^ (-κ) ∂ν =
      ∫⁻ y, ENNReal.ofReal (z y) ^ (-κ) ∂(ν.withDensity k) :=
  (lintegral_withDensity_eq_lintegral_mul₀ hk
    ((Lp.aestronglyMeasurable z).aemeasurable.ennreal_ofReal.pow_const _)).symm

/-- For `κ ≥ 0` the functional `z ↦ ∫ k * (z⁺) ^ (-κ)`, with `z⁺` the positive part of `z`, is
convex on `L²`, along segments with positive coefficients and with values in the extended reals. -/
private theorem lintegral_mul_ofReal_rpow_neg_add_le {k : β → ℝ≥0∞} (hk : AEMeasurable k ν) {κ : ℝ}
    (hκ : 0 ≤ κ) (y z : Lp ℝ 2 ν) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ((∫⁻ x, k x * ENNReal.ofReal ((a • y + b • z : Lp ℝ 2 ν) x) ^ (-κ) ∂ν : ℝ≥0∞) : EReal) ≤
      a * ((∫⁻ x, k x * ENNReal.ofReal (y x) ^ (-κ) ∂ν : ℝ≥0∞) : EReal) +
        b * ((∫⁻ x, k x * ENNReal.ofReal (z x) ^ (-κ) ∂ν : ℝ≥0∞) : EReal) := by
  lift a to ℝ≥0 using ha.le
  lift b to ℝ≥0 using hb.le
  simp only [lintegral_mul_ofReal_rpow_neg hk]
  have hac := withDensity_absolutelyContinuous ν k
  rw [← EReal.nnreal_smul_def, ← EReal.nnreal_smul_def, ← EReal.coe_ennreal_nnreal_smul,
    ← EReal.coe_ennreal_nnreal_smul, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact (hac.convexOn_lintegral_apply_Lp (Ψ := fun _ x ↦ ENNReal.ofReal x ^ (-κ))
    (fun z ↦ ((Lp.aestronglyMeasurable z).aemeasurable.ennreal_ofReal.pow_const _).mono_ac hac)
    (.of_forall fun _ ↦ Real.convexOn_ennreal_ofReal_rpow_of_nonpos (neg_nonpos.2 hκ))).2
    (mem_univ y) (mem_univ z) zero_le zero_le (by exact_mod_cast hab)

/-- For `κ ≥ 0` the functional `z ↦ ∫ k * (z⁺) ^ (-κ)`, with `z⁺` the positive part of `z`, is
weakly lower semicontinuous on `L²`. -/
private theorem lowerSemicontinuous_lintegral_mul_ofReal_rpow_neg {k : β → ℝ≥0∞}
    (hk : AEMeasurable k ν) {κ : ℝ} (hκ : 0 ≤ κ) :
    LowerSemicontinuous fun z : WeakSpace ℝ (Lp ℝ 2 ν) ↦
      ∫⁻ y, k y * ENNReal.ofReal ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm z y) ^ (-κ) ∂ν := by
  simp only [lintegral_mul_ofReal_rpow_neg hk]
  have hac := withDensity_absolutelyContinuous ν k
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal x ^ (-κ) :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
  exact hac.lowerSemicontinuous_lintegral_apply_toWeakSpace_symm
    (Ψ := fun _ x ↦ ENNReal.ofReal x ^ (-κ))
    (fun z ↦ ((Lp.aestronglyMeasurable z).aemeasurable.ennreal_ofReal.pow_const _).mono_ac hac)
    (.of_forall fun _ ↦ hcont.lowerSemicontinuous)
    (.of_forall fun _ ↦ Real.convexOn_ennreal_ofReal_rpow_of_nonpos (neg_nonpos.2 hκ))

/-- For `0 < r < ∞` the power `κ = 2 / r` maps `L²` to `Lʳ`, and its inverse maps `Lʳ` to `L²`. -/
private theorem exists_pos_mul_ofReal_eq_two {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    ∃ κ : ℝ, 0 < κ ∧ r * ENNReal.ofReal κ = 2 ∧ 2 * ENNReal.ofReal κ⁻¹ = r := by
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hκ : 0 < 2 / r.toReal := by positivity
  have h₁ : r * ENNReal.ofReal (2 / r.toReal) = 2 := by
    nth_rw 1 [← ENNReal.ofReal_toReal hr]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hr'.ne']
    simp
  refine ⟨2 / r.toReal, hκ, h₁, ?_⟩
  rw [← h₁, mul_assoc, ← ENNReal.ofReal_mul hκ.le, mul_inv_cancel₀ hκ.ne', ENNReal.ofReal_one,
    mul_one]

/-- **Compactness for output weights.** Let `0 < r' < ∞`. Suppose that for all finite combinations
of the conditions `∫ g i / w ≤ B i` with nonnegative coefficients there is a solution `w` with
`‖w‖_{r'} ≤ R`. Then there is a common solution of all conditions with `‖w‖_{r'} ≤ R`. The solution
is `w = (z⁺) ^ (2 / r')` for the positive part `z⁺` of a point `z` of a ball of `L²`. -/
private theorem exists_forall_lintegral_mul_inv_le {g : ι → β → ℝ≥0∞} {B : ι → ℝ≥0∞} {R r' : ℝ≥0∞}
    (hr0 : r' ≠ 0) (hr : r' ≠ ∞) (hg : ∀ i, AEMeasurable (g i) ν) (hB : ∀ i, B i ≠ ∞) (hR : R ≠ ∞)
    (H : ∀ (t : Finset ι) (d : ι → ℝ≥0), ∃ w : β → ℝ≥0∞, eLpNorm w r' ν ≤ R ∧
      ∑ i ∈ t, d i * ∫⁻ y, g i y * (w y)⁻¹ ∂ν ≤ ∑ i ∈ t, d i * B i) :
    ∃ w : β → ℝ≥0∞, eLpNorm w r' ν ≤ R ∧ ∀ i, ∫⁻ y, g i y * (w y)⁻¹ ∂ν ≤ B i := by
  obtain ⟨κ, hκ, hr'κ, h2κ⟩ := exists_pos_mul_ofReal_eq_two hr0 hr
  have hRκ : R ^ κ⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hκ.le) hR
  obtain ⟨_, ⟨z, hz, rfl⟩, hzB⟩ := KyFan.exists_forall_le
    (K := toWeakSpace ℝ (Lp ℝ 2 ν) '' Metric.closedBall 0 (R ^ κ⁻¹).toReal)
    (φ := fun i z ↦ ((∫⁻ y, g i y *
      ENNReal.ofReal ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm z y) ^ (-κ) ∂ν : ℝ≥0∞) : EReal))
    (b := fun i ↦ (B i).toReal)
    ⟨_, mem_image_of_mem _ (Metric.mem_closedBall_self ENNReal.toReal_nonneg)⟩
    ((convex_closedBall _ _).linear_image (toWeakSpace ℝ (Lp ℝ 2 ν)).toLinearMap)
    (isCompact_toWeakSpace_closedBall
      (Lp.surjective_inclusionInDoubleDual one_lt_two ENNReal.ofNat_ne_top) _ _)
    (fun _ _ _ ↦ EReal.coe_ennreal_ne_bot _)
    (fun i ↦ (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_lintegral_mul_ofReal_rpow_neg (hg i) hκ.le)
      fun _ _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2).lowerSemicontinuousOn _)
    (fun i y _ z _ a b ha hb hab ↦ by
      simpa only [map_add, map_smul] using lintegral_mul_ofReal_rpow_neg_add_le (hg i) hκ.le
        ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm y) ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm z) ha hb hab)
    fun t c hc₀ _ ↦ by
      obtain ⟨w, hw, hwt⟩ := H t fun i ↦ (c i).toNNReal
      have hz : eLpNorm (fun y ↦ w y ^ κ⁻¹) 2 ν ≤ R ^ κ⁻¹ := by
        rw [eLpNorm_ennreal_rpow _ (inv_pos.2 hκ), h2κ]
        exact ENNReal.rpow_le_rpow hw (inv_nonneg.2 hκ.le)
      obtain ⟨u, hu, huw⟩ := Lp.exists_mem_closedBall_ae_eq_toReal hRκ hz
      have hΦ (i : ι) : ∫⁻ y, g i y * ENNReal.ofReal (u y) ^ (-κ) ∂ν =
          ∫⁻ y, g i y * (w y)⁻¹ ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [huw, ae_lt_top_of_eLpNorm_ne_top two_ne_zero
          (ne_top_of_le_ne_top hRκ hz)] with y hy hfin
        rw [hy, ENNReal.ofReal_toReal hfin.ne, ENNReal.rpow_neg, ENNReal.rpow_inv_rpow hκ.ne']
      refine iInf₂_le_of_le _ (mem_image_of_mem _ hu) ?_
      have hcB : ((∑ i ∈ t, c i * (B i).toReal : ℝ) : EReal) = ∑ i ∈ t, (c i : EReal) * B i := by
        simp only [EReal.coe_finsetSum, EReal.coe_mul, EReal.coe_ennreal_toReal (hB _)]
      simp only [ENNReal.ofNNReal_toNNReal] at hwt
      simp only [LinearEquiv.symm_apply_apply, hΦ]
      rw [hcB, ← EReal.coe_ennreal_finsetSum_ofReal_mul fun i hi ↦ (hc₀ i hi).le,
        ← EReal.coe_ennreal_finsetSum_ofReal_mul fun i hi ↦ (hc₀ i hi).le]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hwt
  refine ⟨fun y ↦ ENNReal.ofReal (z y) ^ κ, ?_, fun i ↦ ?_⟩
  · rw [eLpNorm_ennreal_rpow _ hκ, hr'κ, ← ENNReal.rpow_inv_rpow hκ.ne' R]
    exact ENNReal.rpow_le_rpow (Lp.eLpNorm_ofReal_le_of_mem_closedBall hz) hκ.le
  · have h₁ := hzB i
    rw [LinearEquiv.symm_apply_apply, EReal.coe_ennreal_toReal (hB i),
      EReal.coe_ennreal_le_coe_ennreal_iff] at h₁
    simpa only [ENNReal.rpow_neg] using h₁

/-- **Selection of an output weight**, for functions with values in `[0, ∞]`, exponents `r < 1` and
`s ≤ 1`, and finite integrals `∫ h i / v`. For a finite combination the weight is the extremal
weight in Hölder's inequality below one. -/
private theorem exists_weight_forall_lintegral_mul_inv_le_of_ne_top {g : ι → β → ℝ≥0∞}
    {h : ι → α → ℝ≥0∞} {r r' s s' : ℝ≥0∞} [HolderTriple 1 r' r] [HolderTriple 1 s' s] {C : ℝ≥0}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hh : ∀ i, AEMeasurable (h i) μ)
    (H : ∀ (t : Finset ι) (c : ι → ℝ≥0), eLpNorm (fun y ↦ ∑ i ∈ t, c i * g i y) r ν ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ t, c i * h i x) s μ)
    {v : α → ℝ≥0∞} (hv : eLpNorm v s' μ ≠ ∞) (hB : ∀ i, ∫⁻ x, h i x * (v x)⁻¹ ∂μ ≠ ∞) :
    ∃ w : β → ℝ≥0∞, eLpNorm w r' ν ≤ eLpNorm v s' μ ∧
      ∀ i, ∫⁻ y, g i y * (w y)⁻¹ ∂ν ≤ C * ∫⁻ x, h i x * (v x)⁻¹ ∂μ := by
  obtain ⟨hr'0, hr'⟩ := HolderTriple.ne_zero_and_ne_top_of_ne (q := r') hr0 hr1
  set R := eLpNorm v s' μ
  set B : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x, h i x * (v x)⁻¹ ∂μ
  have hDtop (t : Finset ι) (d : ι → ℝ≥0) : ∑ i ∈ t, d i * B i ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hB i)
  -- The simultaneous estimate and Hölder's inequality below one for the functions `h i`.
  have hG (t : Finset ι) (d : ι → ℝ≥0) : eLpNorm (fun y ↦ ∑ i ∈ t, d i * g i y) r ν ≤
      C * ((∑ i ∈ t, d i * B i) * R) := by
    refine (H t d).trans ?_
    gcongr
    have hm : AEMeasurable (fun x ↦ ∑ i ∈ t, d i * h i x) μ :=
      Finset.aemeasurable_fun_sum t fun i _ ↦ (hh i).const_mul _
    have h₁ := eLpNorm_le_lintegral_enorm_mul_inv_mul (p := s) hm.aestronglyMeasurable hv
    simp only [eNorm_eq_self] at h₁
    rw [lintegral_finsetSum_mul_mul _ (fun _ _ ↦ ENNReal.coe_ne_top) fun i _ ↦ hh i] at h₁
    exact h₁ (hDtop t d)
  have hGtop (t : Finset ι) (d : ι → ℝ≥0) :
      eLpNorm (fun y ↦ ∑ i ∈ t, d i * g i y) r ν ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (hDtop t d) hv)) (hG t d)
  have hgm (i : ι) : AEMeasurable (g i) ν :=
    (aestronglyMeasurable_of_eLpNorm_ne_top (by simpa using hGtop {i} 1)).aemeasurable
  refine exists_forall_lintegral_mul_inv_le hr'0 hr' hgm
    (fun i ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (hB i)) hv fun t d ↦ ?_
  obtain ⟨w₀, hw₀, hw₀g⟩ :=
    exists_eLpNorm_le_one_lintegral_enorm_mul_inv_eq (q := r') (hGtop t d)
  simp only [eNorm_eq_self] at hw₀g
  refine ⟨fun y ↦ R * w₀ y, ?_, ?_⟩
  · rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hr'0)]
    exact mul_le_of_le_one_right' hw₀
  refine (lintegral_finsetSum_mul_mul _ (fun _ _ ↦ ENNReal.coe_ne_top) fun i _ ↦
    hgm i).symm.trans_le ?_
  simp only [mul_left_comm _ (C : ℝ≥0∞), ← Finset.mul_sum]
  rcases eq_or_ne R 0 with hR | hR
  · have h₂ : eLpNorm (fun y ↦ ∑ i ∈ t, d i * g i y) r ν = 0 := by simpa [hR] using hG t d
    rw [lintegral_eq_zero_of_ae_eq_zero (((eLpNorm_eq_zero_iff hr0).1 h₂).mono
      fun y hy ↦ by simp only [Pi.zero_apply] at hy; simp [hy])]
    exact zero_le
  · have h₂ (y : β) : (∑ i ∈ t, d i * g i y) * (R * w₀ y)⁻¹ =
        R⁻¹ * ((∑ i ∈ t, d i * g i y) * (w₀ y)⁻¹) := by
      rw [ENNReal.mul_inv (.inl hR) (.inl hv)]
      ring
    simp only [h₂]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hR), hw₀g]
    calc _ ≤ R⁻¹ * (C * ((∑ i ∈ t, d i * B i) * R)) := by gcongr; exact hG t d
      _ = C * (∑ i ∈ t, d i * B i) * (R * R⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hR hv, mul_one]

/-- **Selection of an output weight**, for functions with values in `[0, ∞]` and exponents `r < 1`
and `s ≤ 1`. The integrals `∫ h i / v` may be infinite. -/
private theorem exists_weight_forall_lintegral_mul_inv_le {g : ι → β → ℝ≥0∞}
    {h : ι → α → ℝ≥0∞} {r r' s s' : ℝ≥0∞} [HolderTriple 1 r' r] [HolderTriple 1 s' s] {C : ℝ≥0}
    (hr1 : r ≠ 1) (hh : ∀ i, AEMeasurable (h i) μ)
    (H : ∀ (t : Finset ι) (c : ι → ℝ≥0), eLpNorm (fun y ↦ ∑ i ∈ t, c i * g i y) r ν ≤
      C * eLpNorm (fun x ↦ ∑ i ∈ t, c i * h i x) s μ)
    {v : α → ℝ≥0∞} (hv : eLpNorm v s' μ ≠ ∞) :
    ∃ w : β → ℝ≥0∞, eLpNorm w r' ν ≤ eLpNorm v s' μ ∧
      ∀ i, ∫⁻ y, g i y * (w y)⁻¹ ∂ν ≤ C * ∫⁻ x, h i x * (v x)⁻¹ ∂μ := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · -- Here `r' = 0`, so there is no restriction on the size of `w`.
    obtain rfl : r' = 0 := by simpa using HolderTriple.zero_iff.1 ‹HolderTriple 1 r' 0›
    exact ⟨fun _ ↦ ∞, (eLpNorm_exponent_zero aestronglyMeasurable_const).trans_le zero_le,
      fun i ↦ by simp⟩
  rcases eq_or_ne C 0 with rfl | hC
  · -- Here every `g i` vanishes almost everywhere.
    refine ⟨0, by simp, fun i ↦ ?_⟩
    have h₁ : eLpNorm (g i) r ν = 0 := by simpa using H {i} 1
    rw [lintegral_eq_zero_of_ae_eq_zero (((eLpNorm_eq_zero_iff hr0).1 h₁).mono
      fun y hy ↦ by simp only [Pi.zero_apply] at hy; simp [hy])]
    exact zero_le
  -- Only the indices with finite integral `∫ h i / v` matter.
  let J := {i // ∫⁻ x, h i x * (v x)⁻¹ ∂μ ≠ ∞}
  obtain ⟨w, hw, hwJ⟩ := exists_weight_forall_lintegral_mul_inv_le_of_ne_top
    (g := fun i : J ↦ g i) (h := fun i : J ↦ h i) (r' := r') (s := s) hr0 hr1 (fun i ↦ hh i)
    (fun t c ↦ by
      have h₁ := H (t.map (Function.Embedding.subtype _)) (Function.extend Subtype.val c 0)
      simpa only [Finset.sum_map, Function.Embedding.subtype_apply,
        Subtype.val_injective.extend_apply] using h₁) hv fun i ↦ i.property
  refine ⟨w, hw, fun i ↦ ?_⟩
  by_cases hi : ∫⁻ x, h i x * (v x)⁻¹ ∂μ = ∞
  · rw [hi, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC)]
    exact le_top
  · exact hwJ ⟨i, hi⟩

/-! ### Families of pairs of functions -/

variable {E G : Type*} [TopologicalSpace E] [ContinuousENorm E] [TopologicalSpace G]
  [ContinuousENorm G] {f : ι → α → E} {g : ι → β → G} {a : ℝ} {p p' q q' : ℝ≥0∞} {C : ℝ≥0}

/-- **Weight selection, exponents above `a`.** Let `0 < a < p < ∞`, and let `p'` and `q'` be
conjugate to `p / a` and `q / a`. Suppose that `f i ∈ Lᵖ(μ)` and `g i` satisfy the simultaneous
estimate `‖(∑ i ∈ t, c i * ‖g i‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i ∈ t, c i * ‖f i‖ ^ a) ^ (1/a)‖_p` for all
finite sets `t` and all `c i ≥ 0`. Then for every weight `w` with `‖w‖_{q'} < ∞` there is one weight
`v` with `‖v‖_{p'} ≤ ‖w‖_{q'}` and `‖g i‖_{Lᵃ(w dν)} ≤ C ‖f i‖_{Lᵃ(v dμ)}` for all `i`. -/
theorem exists_weight_forall_eLpNorm_withDensity_le (ha : 0 < a)
    [(p / .ofReal a).HolderConjugate p'] [(q / .ofReal a).HolderConjugate q']
    (hp : .ofReal a < p) (hp_top : p ≠ ∞) (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    (H : ∀ (t : Finset ι) (c : ι → ℝ≥0),
      eLpNorm (fun y ↦ (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) ^ a⁻¹) q ν ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) ^ a⁻¹) p μ)
    {w : β → ℝ≥0∞} (hw : eLpNorm w q' ν ≠ ∞) :
    ∃ v : α → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧
      ∀ i, eLpNorm (g i) (.ofReal a) (ν.withDensity w) ≤
        C * eLpNorm (f i) (.ofReal a) (μ.withDensity v) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  obtain ⟨v, hv, hvi⟩ := exists_weight_forall_lintegral_mul_le (ν := ν) (r := q / .ofReal a)
    (s := p / .ofReal a) (r' := q') (s' := p') (g := fun i y ↦ ‖g i y‖ₑ ^ a)
    (h := fun i x ↦ ‖f i x‖ₑ ^ a) (C := C ^ a)
    ((ENNReal.lt_div_iff_mul_lt (.inl ha0) (.inl ENNReal.ofReal_ne_top)).2 (by rwa [one_mul]))
    (ENNReal.div_ne_top hp_top ha0) (fun i ↦ (hf i).eLpNorm_rpow_enorm_ne_top ha)
    (fun t c ↦ by
      simpa only [ENNReal.coe_rpow_of_nonneg _ ha.le] using
        (eLpNorm_rpow_inv_le_mul_iff ha).1 (H t c)) hw
  refine ⟨v, hv, fun i ↦ (eLpNorm_withDensity_le_mul_iff_lintegral_rpow
    (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hw hv)).aemeasurable
    (aestronglyMeasurable_of_eLpNorm_ne_top hw).aemeasurable
    ((hf i).aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ v))
    ((hg i).mono_ac (withDensity_absolutelyContinuous ν w)) ha).2 ?_⟩
  simpa only [ENNReal.coe_rpow_of_nonneg _ ha.le] using hvi i

/-- **Weight selection, exponents below `a`.** Let `1 + 1 / p' = a / p` and `1 + 1 / q' = a / q`
with `q < a`; then `p ≤ a`. Suppose that `f i` and `g i` satisfy the simultaneous estimate
`‖(∑ i ∈ t, c i * ‖g i‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i ∈ t, c i * ‖f i‖ ^ a) ^ (1/a)‖_p` for all finite
sets `t` and all `c i ≥ 0`. Then for every weight `v` with `‖v‖_{p'} < ∞` there is one weight `w`
with `‖w‖_{q'} ≤ ‖v‖_{p'}` and `‖g i‖_{Lᵃ(w⁻¹ dν)} ≤ C ‖f i‖_{Lᵃ(v⁻¹ dμ)}` for all `i`. The
functions `f i` need not be in `Lᵖ(μ)`, and the norms in the conclusion may be infinite. -/
theorem exists_weight_forall_eLpNorm_withDensity_inv_le (ha : 0 < a)
    [HolderTriple 1 p' (p / .ofReal a)] [HolderTriple 1 q' (q / .ofReal a)]
    (hq : q ≠ .ofReal a) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    (H : ∀ (t : Finset ι) (c : ι → ℝ≥0),
      eLpNorm (fun y ↦ (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) ^ a⁻¹) q ν ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) ^ a⁻¹) p μ)
    {v : α → ℝ≥0∞} (hv : eLpNorm v p' μ ≠ ∞) :
    ∃ w : β → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧
      ∀ i, eLpNorm (g i) (.ofReal a) (ν.withDensity w⁻¹) ≤
        C * eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  obtain ⟨w, hw, hwi⟩ := exists_weight_forall_lintegral_mul_inv_le (ν := ν) (r := q / .ofReal a)
    (s := p / .ofReal a) (r' := q') (s' := p') (g := fun i y ↦ ‖g i y‖ₑ ^ a)
    (h := fun i x ↦ ‖f i x‖ₑ ^ a) (C := C ^ a)
    (fun h ↦ hq (by rwa [ENNReal.div_eq_one_iff ha0 ENNReal.ofReal_ne_top] at h))
    (fun i ↦ (hf i).eNorm.pow_const a) (fun t c ↦ by
      simpa only [ENNReal.coe_rpow_of_nonneg _ ha.le] using
        (eLpNorm_rpow_inv_le_mul_iff ha).1 (H t c)) hv
  refine ⟨w, hw, fun i ↦ (eLpNorm_withDensity_le_mul_iff_lintegral_rpow
    (aestronglyMeasurable_of_eLpNorm_ne_top hv).aemeasurable.inv
    (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hv hw)).aemeasurable.inv
    ((hf i).mono_ac (withDensity_absolutelyContinuous μ v⁻¹))
    ((hg i).mono_ac (withDensity_absolutelyContinuous ν w⁻¹)) ha).2 ?_⟩
  simpa only [ENNReal.coe_rpow_of_nonneg _ ha.le, Pi.inv_apply] using hwi i

/-- Weighted `Lᵃ` estimates for the single pairs `(f i, g i)`, with one density on each side, give
the estimate between the weighted integrals of finite sums with nonnegative coefficients. The
estimate is only needed for the pairs with nonzero coefficient. -/
private theorem lintegral_finsetSum_rpow_mul_le (ha : 0 < a)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    {v : α → ℝ≥0∞} {w : β → ℝ≥0∞} (hv : AEMeasurable v μ) (hw : AEMeasurable w ν)
    {t : Finset ι} {c : ι → ℝ≥0} (H : ∀ i ∈ t, c i ≠ 0 →
      eLpNorm (g i) (.ofReal a) (ν.withDensity w) ≤
        C * eLpNorm (f i) (.ofReal a) (μ.withDensity v)) :
    ∫⁻ y, (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) * w y ∂ν ≤
      C ^ a * ∫⁻ x, (∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) * v x ∂μ := by
  rw [lintegral_finsetSum_mul_mul w (fun _ _ ↦ ENNReal.coe_ne_top)
      fun i _ ↦ (hg i).eNorm.pow_const a,
    lintegral_finsetSum_mul_mul v (fun _ _ ↦ ENNReal.coe_ne_top)
      fun i _ ↦ (hf i).eNorm.pow_const a, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases eq_or_ne (c i) 0 with hci | hci
  · simp [hci]
  rw [mul_left_comm]
  gcongr
  exact (eLpNorm_withDensity_le_mul_iff_lintegral_rpow hv hw
    ((hf i).mono_ac (withDensity_absolutelyContinuous μ v))
    ((hg i).mono_ac (withDensity_absolutelyContinuous ν w)) ha).1 (H i hi hci)

/-- **Weighted estimates give the simultaneous estimate, exponents at least `a`.** Let `a > 0`, let
`p'` and `q'` be conjugate to `p / a` and `q / a`, and let `q < ∞` and `g i ∈ L^q(ν)`. If for every
weight `w` with `‖w‖_{q'} ≤ 1` there is a weight `v` with `‖v‖_{p'} ≤ 1` and
`‖g i‖_{Lᵃ(w dν)} ≤ C ‖f i‖_{Lᵃ(v dμ)}` for all `i`, then
`‖(∑ i ∈ t, c i * ‖g i‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i ∈ t, c i * ‖f i‖ ^ a) ^ (1/a)‖_p` for all finite
sets `t` and all `c i ≥ 0`. This is a converse of `exists_weight_forall_eLpNorm_withDensity_le`. -/
theorem eLpNorm_sum_le_of_forall_exists_weight (ha : 0 < a)
    [(p / .ofReal a).HolderConjugate p'] [(q / .ofReal a).HolderConjugate q'] (hq : q ≠ ∞)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, MemLp (g i) q ν)
    (H : ∀ w : β → ℝ≥0∞, eLpNorm w q' ν ≤ 1 → ∃ v : α → ℝ≥0∞, eLpNorm v p' μ ≤ 1 ∧
      ∀ i, eLpNorm (g i) (.ofReal a) (ν.withDensity w) ≤
        C * eLpNorm (f i) (.ofReal a) (μ.withDensity v)) (t : Finset ι) (c : ι → ℝ≥0) :
    eLpNorm (fun y ↦ (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) ^ a⁻¹) q ν ≤
      C * eLpNorm (fun x ↦ (∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) ^ a⁻¹) p μ := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  rw [eLpNorm_rpow_inv_le_mul_iff ha]
  obtain ⟨w, hw, hwg⟩ := exists_eLpNorm_le_one_lintegral_enorm_mul_eq (q := q')
    (ENNReal.div_ne_top hq ha0) (eLpNorm_finsetSum_const_mul_ne_top (μ := ν) t c fun i _ ↦
      (hg i).eLpNorm_rpow_enorm_ne_top ha)
  obtain ⟨v, hv, hvi⟩ := H w hw
  have hwm := (aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hw)).aemeasurable
  have hvm := (aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hv)).aemeasurable
  simp only [eNorm_eq_self] at hwg
  rw [← hwg]
  refine (lintegral_finsetSum_rpow_mul_le ha hf (fun i ↦ (hg i).aestronglyMeasurable) hvm hwm
    fun i _ _ ↦ hvi i).trans ?_
  gcongr
  refine le_trans ?_ (mul_le_of_le_one_right' hv)
  simpa only [eNorm_eq_self] using lintegral_enorm_mul_enorm_le (p := p / .ofReal a) (q := p')
    (fun x ↦ ∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) v

/-- **Weighted estimates give the simultaneous estimate, exponents at most `a`.** Let `a > 0`, let
`1 + 1 / p' = a / p` and `1 + 1 / q' = a / q`, and let `f i ∈ Lᵖ(μ)`. If for every weight `v` with
`‖v‖_{p'} ≤ 1` there is a weight `w` with `‖w‖_{q'} ≤ 1` and
`‖g i‖_{Lᵃ(w⁻¹ dν)} ≤ C ‖f i‖_{Lᵃ(v⁻¹ dμ)}` for all `i` for which the norm of `f i` is finite, then
`‖(∑ i ∈ t, c i * ‖g i‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i ∈ t, c i * ‖f i‖ ^ a) ^ (1/a)‖_p` for all finite
sets `t` and all `c i ≥ 0`. This is a converse of `exists_weight_forall_eLpNorm_withDensity_inv_le`.
-/
theorem eLpNorm_sum_le_of_forall_exists_weight_inv (ha : 0 < a)
    [HolderTriple 1 p' (p / .ofReal a)] [HolderTriple 1 q' (q / .ofReal a)]
    (hf : ∀ i, MemLp (f i) p μ) (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    (H : ∀ v : α → ℝ≥0∞, eLpNorm v p' μ ≤ 1 → ∃ w : β → ℝ≥0∞, eLpNorm w q' ν ≤ 1 ∧
      ∀ i, eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹) ≠ ∞ →
        eLpNorm (g i) (.ofReal a) (ν.withDensity w⁻¹) ≤
          C * eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹)) (t : Finset ι) (c : ι → ℝ≥0) :
    eLpNorm (fun y ↦ (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) ^ a⁻¹) q ν ≤
      C * eLpNorm (fun x ↦ (∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) ^ a⁻¹) p μ := by
  rw [eLpNorm_rpow_inv_le_mul_iff ha]
  have hF := eLpNorm_finsetSum_const_mul_ne_top t c fun i _ ↦
    (hf i).eLpNorm_rpow_enorm_ne_top ha
  obtain ⟨v, hv, hvf⟩ := exists_eLpNorm_le_one_lintegral_enorm_mul_inv_eq (q := p') hF
  obtain ⟨w, hw, hwi⟩ := H v hv
  have hwt := ne_top_of_le_ne_top ENNReal.one_ne_top hw
  have hvm : AEMeasurable v⁻¹ μ := (aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hv)).aemeasurable.inv
  have hwm : AEMeasurable w⁻¹ ν := (aestronglyMeasurable_of_eLpNorm_ne_top hwt).aemeasurable.inv
  simp only [eNorm_eq_self, ← Pi.inv_apply] at hvf
  -- For the extremal weight `v`, the weighted norms of all `f i` with `c i ≠ 0` are finite.
  have hsum : ∑ i ∈ t, c i * ∫⁻ x, ‖f i x‖ₑ ^ a * v⁻¹ x ∂μ ≠ ∞ := by
    rwa [← lintegral_finsetSum_mul_mul v⁻¹ (fun _ _ ↦ ENNReal.coe_ne_top)
      fun i _ ↦ (hf i).aestronglyMeasurable.eNorm.pow_const a, hvf]
  have hfin (i : ι) (hi : i ∈ t) (hci : c i ≠ 0) :
      eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹) ≠ ∞ := fun h ↦
    ENNReal.sum_ne_top.1 hsum i hi <| by
      rw [lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hvm ((hf i).aestronglyMeasurable
        |>.mono_ac (withDensity_absolutelyContinuous μ v⁻¹)) ha, h, ENNReal.top_rpow_of_pos ha,
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 hci)]
  have h₁ : ∫⁻ y, (∑ i ∈ t, c i * ‖g i y‖ₑ ^ a) * w⁻¹ y ∂ν ≤
      C ^ a * eLpNorm (fun x ↦ ∑ i ∈ t, c i * ‖f i x‖ₑ ^ a) (p / .ofReal a) μ := by
    rw [← hvf]
    exact lintegral_finsetSum_rpow_mul_le ha (fun i ↦ (hf i).aestronglyMeasurable) hg hvm hwm
      fun i hi hci ↦ hwi i (hfin i hi hci)
  have h₂ := eLpNorm_le_lintegral_enorm_mul_inv_mul (p := q / .ofReal a) (q := q')
    (Finset.aemeasurable_fun_sum t fun i _ ↦
      ((hg i).eNorm.pow_const a).const_mul (c i : ℝ≥0∞)).aestronglyMeasurable hwt (by
        simp only [eNorm_eq_self]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.coe_ne_top) hF) h₁)
  simp only [eNorm_eq_self] at h₂
  exact h₂.trans ((mul_le_of_le_one_right' hw).trans h₁)

/-! ### Families closed under nonnegative multiples -/

/-- **Weight selection for families closed under nonnegative multiples, exponents above `a`.** Let
`0 < a < p < ∞` and `q < ∞`, and let `p'` and `q'` be conjugate to `p / a` and `q / a`. Let
`f i ∈ Lᵖ(μ)` and `g i ∈ L^q(ν)` be a family of pairs that contains, for every `i` and `c ≥ 0`, a
pair with norms `c ‖f i‖` and `c ‖g i‖` almost everywhere. Then the estimate
`‖(∑ j, ‖g (σ j)‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ j, ‖f (σ j)‖ ^ a) ^ (1/a)‖_p` for all finite tuples `σ` of
indices is equivalent to the following condition: for every weight `w` with `‖w‖_{q'} < ∞` there is
one weight `v` with `‖v‖_{p'} ≤ ‖w‖_{q'}` and `‖g i‖_{Lᵃ(w dν)} ≤ C ‖f i‖_{Lᵃ(v dμ)}` for all `i`.
-/
theorem forall_eLpNorm_sum_le_iff_forall_exists_weight (ha : 0 < a)
    [(p / .ofReal a).HolderConjugate p'] [(q / .ofReal a).HolderConjugate q']
    (hp : .ofReal a < p) (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, MemLp (g i) q ν)
    (hsmul : ∀ i (c : ℝ≥0), ∃ j, (∀ᵐ x ∂μ, ‖f j x‖ₑ = c * ‖f i x‖ₑ) ∧
      ∀ᵐ y ∂ν, ‖g j y‖ₑ = c * ‖g i y‖ₑ) :
    (∀ (k : ℕ) (σ : Fin k → ι), eLpNorm (fun y ↦ (∑ j, ‖g (σ j) y‖ₑ ^ a) ^ a⁻¹) q ν ≤
      C * eLpNorm (fun x ↦ (∑ j, ‖f (σ j) x‖ₑ ^ a) ^ a⁻¹) p μ) ↔
    ∀ w : β → ℝ≥0∞, eLpNorm w q' ν ≠ ∞ → ∃ v : α → ℝ≥0∞, eLpNorm v p' μ ≤ eLpNorm w q' ν ∧
      ∀ i, eLpNorm (g i) (.ofReal a) (ν.withDensity w) ≤
        C * eLpNorm (f i) (.ofReal a) (μ.withDensity v) := by
  refine ⟨fun H w hw ↦ exists_weight_forall_eLpNorm_withDensity_le ha hp hp_top hf
    (fun i ↦ (hg i).aestronglyMeasurable)
    (eLpNorm_rpow_sum_mul_rpow_le_of_forall_fin ha hsmul H) hw,
    fun H k σ ↦ ?_⟩
  simpa using eLpNorm_sum_le_of_forall_exists_weight (p' := p') (q' := q') ha hq_top
    (fun j ↦ (hf (σ j)).aestronglyMeasurable) (fun j ↦ hg (σ j)) (fun w hw ↦ by
      obtain ⟨v, hv, hvi⟩ := H w (ne_top_of_le_ne_top ENNReal.one_ne_top hw)
      exact ⟨v, hv.trans hw, fun j ↦ hvi (σ j)⟩) Finset.univ 1

/-- **Weight selection for families closed under nonnegative multiples, exponents below `a`.** Let
`1 + 1 / p' = a / p` and `1 + 1 / q' = a / q` with `a > 0` and `q < a`; then `p ≤ a`. Let
`f i ∈ Lᵖ(μ)` and `g i` be a family of pairs that contains, for every `i` and `c ≥ 0`, a pair with
norms `c ‖f i‖` and `c ‖g i‖` almost everywhere. Then the estimate
`‖(∑ j, ‖g (σ j)‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ j, ‖f (σ j)‖ ^ a) ^ (1/a)‖_p` for all finite tuples `σ` of
indices is equivalent to the following condition: for every weight `v` with `‖v‖_{p'} < ∞` there is
one weight `w` with `‖w‖_{q'} ≤ ‖v‖_{p'}` and `‖g i‖_{Lᵃ(w⁻¹ dν)} ≤ C ‖f i‖_{Lᵃ(v⁻¹ dμ)}` for all
`i` for which the norm of `f i` is finite. By `exists_weight_forall_eLpNorm_withDensity_inv_le` the
weight `w` can be chosen such that this holds for all `i`. -/
theorem forall_eLpNorm_sum_le_iff_forall_exists_weight_inv (ha : 0 < a)
    [HolderTriple 1 p' (p / .ofReal a)] [HolderTriple 1 q' (q / .ofReal a)]
    (hq : q ≠ .ofReal a) (hf : ∀ i, MemLp (f i) p μ) (hg : ∀ i, AEStronglyMeasurable (g i) ν)
    (hsmul : ∀ i (c : ℝ≥0), ∃ j, (∀ᵐ x ∂μ, ‖f j x‖ₑ = c * ‖f i x‖ₑ) ∧
      ∀ᵐ y ∂ν, ‖g j y‖ₑ = c * ‖g i y‖ₑ) :
    (∀ (k : ℕ) (σ : Fin k → ι), eLpNorm (fun y ↦ (∑ j, ‖g (σ j) y‖ₑ ^ a) ^ a⁻¹) q ν ≤
      C * eLpNorm (fun x ↦ (∑ j, ‖f (σ j) x‖ₑ ^ a) ^ a⁻¹) p μ) ↔
    ∀ v : α → ℝ≥0∞, eLpNorm v p' μ ≠ ∞ → ∃ w : β → ℝ≥0∞, eLpNorm w q' ν ≤ eLpNorm v p' μ ∧
      ∀ i, eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹) ≠ ∞ →
        eLpNorm (g i) (.ofReal a) (ν.withDensity w⁻¹) ≤
          C * eLpNorm (f i) (.ofReal a) (μ.withDensity v⁻¹) := by
  refine ⟨fun H v hv ↦ ?_, fun H k σ ↦ ?_⟩
  · obtain ⟨w, hw, hwi⟩ := exists_weight_forall_eLpNorm_withDensity_inv_le (p' := p') (q' := q')
      ha hq (fun i ↦ (hf i).aestronglyMeasurable) hg
      (eLpNorm_rpow_sum_mul_rpow_le_of_forall_fin ha hsmul H) hv
    exact ⟨w, hw, fun i _ ↦ hwi i⟩
  · simpa using eLpNorm_sum_le_of_forall_exists_weight_inv (p' := p') (q' := q') ha
      (fun j ↦ hf (σ j)) (fun j ↦ hg (σ j)) (fun v hv ↦ by
        obtain ⟨w, hw, hwi⟩ := H v (ne_top_of_le_ne_top ENNReal.one_ne_top hv)
        exact ⟨w, hw.trans hv, fun j ↦ hwi (σ j)⟩) Finset.univ 1

/-! ### Families of homogeneous maps -/

section Maps

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  [ContinuousENorm G] {F : Set ((α → E) → β → G)} {a p q : ℝ} {C : ℝ≥0}

/-- The pairs `(f, T f)`, `T ∈ F` and `f ∈ Lᵖ`, are closed under nonnegative multiples if every
`T ∈ F` is positively homogeneous in norm on `Lᵖ`. -/
private theorem exists_enorm_eq_mul_of_forall_mem {p : ℝ≥0∞}
    (hsmul : ∀ T ∈ F, ∀ f, MemLp f p μ → ∀ c : ℝ≥0, ∀ᵐ y ∂ν, ‖T (c • f) y‖ₑ = c * ‖T f y‖ₑ)
    (z : {z : ((α → E) → β → G) × (α → E) // z.fst ∈ F ∧ MemLp z.snd p μ}) (c : ℝ≥0) :
    ∃ z' : {z : ((α → E) → β → G) × (α → E) // z.fst ∈ F ∧ MemLp z.snd p μ},
      (∀ᵐ x ∂μ, ‖z'.val.snd x‖ₑ = c * ‖z.val.snd x‖ₑ) ∧
      ∀ᵐ y ∂ν, ‖z'.val.fst z'.val.snd y‖ₑ = c * ‖z.val.fst z.val.snd y‖ₑ := by
  obtain ⟨⟨T, f⟩, hT, hf⟩ := z
  refine ⟨⟨(T, c • f), hT, hf.const_smul (c : ℝ)⟩, .of_forall fun x ↦ ?_, hsmul T hT f hf c⟩
  simp [NNReal.smul_def, eNorm_smul]

/-- **Weight selection for homogeneous maps, exponents above `a`.** Let `0 < a < min p q`, and let
`F` be a set of maps on functions that send `Lᵖ(μ)` to `L^q(ν)` and are positively homogeneous in
norm: `‖T (c f)‖ = c ‖T f‖` almost everywhere for `c ≥ 0` and `f ∈ Lᵖ(μ)`. Then the estimate
`‖(∑ i, ‖T i (f i)‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i, ‖f i‖ ^ a) ^ (1/a)‖_p` for all finite tuples of
`T i ∈ F` and `f i ∈ Lᵖ(μ)` is equivalent to the following condition: for every weight `w` in
`L^{q/(q-a)}(ν)` there is one weight `v` with `‖v‖_{p/(p-a)} ≤ ‖w‖_{q/(q-a)}` and
`‖T f‖_{Lᵃ(w dν)} ≤ C ‖f‖_{Lᵃ(v dμ)}` for all `T ∈ F` and `f ∈ Lᵖ(μ)`. -/
theorem forall_eLpNorm_sum_apply_le_iff_forall_exists_weight (ha : 0 < a) (hp : a < p) (hq : a < q)
    (hF : ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ → MemLp (T f) (.ofReal q) ν)
    (hsmul : ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ → ∀ c : ℝ≥0,
      ∀ᵐ y ∂ν, ‖T (c • f) y‖ₑ = c * ‖T f y‖ₑ) :
    (∀ (k : ℕ) (T : Fin k → (α → E) → β → G), (∀ i, T i ∈ F) →
      ∀ f : Fin k → α → E, (∀ i, MemLp (f i) (.ofReal p) μ) →
        eLpNorm (fun y ↦ (∑ i, ‖T i (f i) y‖ₑ ^ a) ^ a⁻¹) (.ofReal q) ν ≤
          C * eLpNorm (fun x ↦ (∑ i, ‖f i x‖ₑ ^ a) ^ a⁻¹) (.ofReal p) μ) ↔
    ∀ w : β → ℝ≥0∞, eLpNorm w (.ofReal (q / (q - a))) ν ≠ ∞ →
      ∃ v : α → ℝ≥0∞, eLpNorm v (.ofReal (p / (p - a))) μ ≤ eLpNorm w (.ofReal (q / (q - a))) ν ∧
        ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ →
          eLpNorm (T f) (.ofReal a) (ν.withDensity w) ≤
            C * eLpNorm f (.ofReal a) (μ.withDensity v) := by
  have hpa : (ENNReal.ofReal p / ENNReal.ofReal a).HolderConjugate (.ofReal (p / (p - a))) := by
    rw [← ENNReal.ofReal_div_of_pos ha]
    exact (Real.HolderConjugate.div_div_sub ha hp).ennrealOfReal
  have hqa : (ENNReal.ofReal q / ENNReal.ofReal a).HolderConjugate (.ofReal (q / (q - a))) := by
    rw [← ENNReal.ofReal_div_of_pos ha]
    exact (Real.HolderConjugate.div_div_sub ha hq).ennrealOfReal
  have h := forall_eLpNorm_sum_le_iff_forall_exists_weight (C := C)
    (ι := {z : ((α → E) → β → G) × (α → E) // z.fst ∈ F ∧ MemLp z.snd (.ofReal p) μ})
    (f := fun z ↦ z.val.snd) (g := fun z ↦ z.val.fst z.val.snd) (p' := .ofReal (p / (p - a)))
    (q' := .ofReal (q / (q - a))) ha ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hp)).2 hp)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (fun z ↦ z.property.right)
    (fun z ↦ hF _ z.property.left _ z.property.right) (exists_enorm_eq_mul_of_forall_mem hsmul)
  refine Iff.trans ⟨fun H k σ ↦ ?_, fun H k T hT f hf ↦ ?_⟩ (h.trans ?_)
  · exact H k _ (fun i ↦ (σ i).property.left) _ fun i ↦ (σ i).property.right
  · exact H k fun i ↦ ⟨(T i, f i), hT i, hf i⟩
  · exact forall₂_congr fun w _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      ⟨fun h T hT f hf ↦ h ⟨(T, f), hT, hf⟩, fun h z ↦ h _ z.property.left _ z.property.right⟩

/-- **Weight selection for homogeneous maps, exponents below `a`.** Let `p, q > 0` and
`max p q < a`, and let `F` be a set of maps on functions that send `Lᵖ(μ)` to almost everywhere
strongly measurable functions and are positively homogeneous in norm: `‖T (c f)‖ = c ‖T f‖` almost
everywhere for `c ≥ 0` and `f ∈ Lᵖ(μ)`. Then the estimate
`‖(∑ i, ‖T i (f i)‖ ^ a) ^ (1/a)‖_q ≤ C ‖(∑ i, ‖f i‖ ^ a) ^ (1/a)‖_p` for all finite tuples of
`T i ∈ F` and `f i ∈ Lᵖ(μ)` is equivalent to the following condition: for every weight `v` in
`L^{p/(a-p)}(μ)` there is one weight `w` with `‖w‖_{q/(a-q)} ≤ ‖v‖_{p/(a-p)}` and
`‖T f‖_{Lᵃ(w⁻¹ dν)} ≤ C ‖f‖_{Lᵃ(v⁻¹ dμ)}` for all `T ∈ F` and all `f ∈ Lᵖ(μ)` for which the norm on
the right is finite. -/
theorem forall_eLpNorm_sum_apply_le_iff_forall_exists_weight_inv (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hp : p < a) (hq : q < a)
    (hF : ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ → AEStronglyMeasurable (T f) ν)
    (hsmul : ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ → ∀ c : ℝ≥0,
      ∀ᵐ y ∂ν, ‖T (c • f) y‖ₑ = c * ‖T f y‖ₑ) :
    (∀ (k : ℕ) (T : Fin k → (α → E) → β → G), (∀ i, T i ∈ F) →
      ∀ f : Fin k → α → E, (∀ i, MemLp (f i) (.ofReal p) μ) →
        eLpNorm (fun y ↦ (∑ i, ‖T i (f i) y‖ₑ ^ a) ^ a⁻¹) (.ofReal q) ν ≤
          C * eLpNorm (fun x ↦ (∑ i, ‖f i x‖ₑ ^ a) ^ a⁻¹) (.ofReal p) μ) ↔
    ∀ v : α → ℝ≥0∞, eLpNorm v (.ofReal (p / (a - p))) μ ≠ ∞ →
      ∃ w : β → ℝ≥0∞, eLpNorm w (.ofReal (q / (a - q))) ν ≤ eLpNorm v (.ofReal (p / (a - p))) μ ∧
        ∀ T ∈ F, ∀ f, MemLp f (.ofReal p) μ → eLpNorm f (.ofReal a) (μ.withDensity v⁻¹) ≠ ∞ →
          eLpNorm (T f) (.ofReal a) (ν.withDensity w⁻¹) ≤
            C * eLpNorm f (.ofReal a) (μ.withDensity v⁻¹) := by
  have ha : 0 < a := hp₀.trans hp
  have hpa : HolderTriple 1 (.ofReal (p / (a - p))) (ENNReal.ofReal p / ENNReal.ofReal a) := by
    rw [← ENNReal.ofReal_div_of_pos ha, ← ENNReal.ofReal_one]
    exact (Real.HolderTriple.one_div_sub_div hp₀ hp).ennrealOfReal
  have hqa : HolderTriple 1 (.ofReal (q / (a - q))) (ENNReal.ofReal q / ENNReal.ofReal a) := by
    rw [← ENNReal.ofReal_div_of_pos ha, ← ENNReal.ofReal_one]
    exact (Real.HolderTriple.one_div_sub_div hq₀ hq).ennrealOfReal
  have h := forall_eLpNorm_sum_le_iff_forall_exists_weight_inv (C := C)
    (ι := {z : ((α → E) → β → G) × (α → E) // z.fst ∈ F ∧ MemLp z.snd (.ofReal p) μ})
    (f := fun z ↦ z.val.snd) (g := fun z ↦ z.val.fst z.val.snd) (p' := .ofReal (p / (a - p)))
    (q' := .ofReal (q / (a - q))) ha ((ENNReal.ofReal_lt_ofReal_iff ha).2 hq).ne
    (fun z ↦ z.property.right)
    (fun z ↦ hF _ z.property.left _ z.property.right) (exists_enorm_eq_mul_of_forall_mem hsmul)
  refine Iff.trans ⟨fun H k σ ↦ ?_, fun H k T hT f hf ↦ ?_⟩ (h.trans ?_)
  · exact H k _ (fun i ↦ (σ i).property.left) _ fun i ↦ (σ i).property.right
  · exact H k fun i ↦ ⟨(T i, f i), hT i, hf i⟩
  · exact forall₂_congr fun v _ ↦ exists_congr fun w ↦ and_congr_right fun _ ↦
      ⟨fun h T hT f hf ↦ h ⟨(T, f), hT, hf⟩, fun h z ↦ h _ z.property.left _ z.property.right⟩

end Maps

end TauCeti
