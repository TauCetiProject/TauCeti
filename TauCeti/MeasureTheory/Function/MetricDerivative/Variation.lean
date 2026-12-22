/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Total variation, metric speed, and Tonelli's characterization of absolute continuity

The total variation of an absolutely continuous metric-valued curve equals the integral of its
metric derivative. For curves in finite-dimensional real normed spaces this identifies total
variation with the integral of the norm of the canonical derivative.

A curve of bounded variation is absolutely continuous exactly when its variation clock
`t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)` is
(`BoundedVariationOn.absolutelyContinuousOnInterval_iff_variationOnFromTo_add_sub`). Since the
clock has a 1-Lipschitz inverse along which the curve is 1-Lipschitz, every absolutely continuous
curve is a Lipschitz curve composed with an absolutely continuous increasing change of parameter.

For every function `f : ℝ → E` into a real normed space and all `a, b`, the integral of the norm
of its derivative over `[a, b]` is at most its variation there
(`TauCeti.lintegral_enorm_deriv_le_eVariationOn`). Here `deriv f x` is Mathlib's, with the value
`0` where `f` is not differentiable, which only lowers the integrand. The proof compares `f` with
its variation function `V`, which is monotone: at almost every point the metric speed of `f` is at
most `V'`, and the integral of the derivative of a monotone function over `[a, b]` is at most its
increment.

Tonelli's characterization of absolute continuity is the case of equality: a function of bounded
variation on `[a, b]`, with values in a finite-dimensional real normed space, is absolutely
continuous on `[a, b]` exactly when `eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ`
(`TauCeti.absolutelyContinuousOnInterval_iff_eVariationOn_eq_lintegral`). The forward direction is
`AbsolutelyContinuousOnInterval.eVariationOn_eq_lintegral_enorm_deriv`. Conversely, the
inequality on the three pieces `[a, s]`, `[s, u]`, `[u, b]` and additivity force equality on each
piece (`TauCeti.eVariationOn_Icc_eq_lintegral_of_eq`), so `‖f u - f s‖` is at most the integral of
`‖f'‖` over `[s, u]`.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS Graduate Studies in Mathematics 181
  (2017), Theorem 3.25, p. 80.
* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Birkhäuser (2009),
  Theorem 4.5.6(a), p. 192.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace eVariationOn

/-- An integral density with respect to any measure that controls distances along a curve also
controls its total variation. -/
theorem le_lintegral_of_edist_le_lintegral {X : Type*} [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] {γ : ℝ → X} {m : ℝ → ℝ≥0∞} {a b : ℝ} {μ : Measure ℝ}
    (h : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b, edist (γ s) (γ u) ≤ ∫⁻ t in uIoc s u, m t ∂μ) :
    eVariationOn γ (Icc a b) ≤ ∫⁻ t in Ioc a b, m t ∂μ := by
  let L (s u : ℝ) := ∫⁻ t in Ioc s u, m t ∂μ
  have hadd {s u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) : L s u + L u v = L s v := by
    dsimp [L]
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hsu huv]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  have hsegment (i : ℕ) : edist (γ (u (i + 1))) (γ (u i)) ≤ L (u i) (u (i + 1)) := by
    rw [edist_comm]
    simpa only [L, uIoc_of_le (hu (Nat.le_succ i))] using h _ (hus i) _ (hus (i + 1))
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, L (u i) (u (i + 1)) = L (u 0) (u k) := by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hadd (hu (Nat.zero_le k)) (hu (Nat.le_succ k))]
  calc
    ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) ≤
        ∑ i ∈ Finset.range n, L (u i) (u (i + 1)) := Finset.sum_le_sum fun i _ ↦ hsegment i
    _ = L (u 0) (u n) := hsum n
    _ ≤ ∫⁻ t in Ioc a b, m t ∂μ := lintegral_mono_set (Ioc_subset_Ioc (hus 0).1 (hus n).2)

end eVariationOn

namespace AbsolutelyContinuousOnInterval

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- The integrated metric derivative of an absolutely continuous curve bounds its total
variation from above. -/
theorem eVariationOn_le_lintegral_metricDerivative (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) ≤ ∫⁻ t in uIoc a b, TauCeti.metricDerivative γ t := by
  rw [uIcc, uIoc]
  apply eVariationOn.le_lintegral_of_edist_le_lintegral
  exact fun s hs u hu ↦ hγ.edist_le_lintegral_metricDerivative hs hu

/-- The cumulative total variation of an absolutely continuous metric-valued curve is an
absolutely continuous real function. -/
theorem absolutelyContinuousOnInterval_variationOnFromTo
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (variationOnFromTo γ (uIcc a b) a) a b := by
  have hBV := hγ.boundedVariationOn'
  have hcontrol {s u : ℝ} (hs : s ∈ uIcc a b) (hu : u ∈ uIcc a b) (hsu : s ≤ u) :
      edist (variationOnFromTo γ (uIcc a b) a s) (variationOnFromTo γ (uIcc a b) a u) ≤
        ∫⁻ t in uIoc s u, TauCeti.metricDerivative γ t := by
    rw [edist_comm, eDist_eq_eNorm_sub,
      variationOnFromTo.sub_right hBV.locallyBoundedVariationOn left_mem_uIcc hu hs,
      variationOnFromTo.eq_of_le _ _ hsu, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((eVariationOn.mono _ inter_subset_left).trans_lt hBV.lt_top).ne]
    refine (eVariationOn.mono _ inter_subset_right).trans ?_
    simpa only [uIcc_of_le hsu] using
      (hγ.mono (uIcc_subset_uIcc hs hu)).eVariationOn_le_lintegral_metricDerivative
  apply TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
    hγ.lintegral_metricDerivative_lt_top.ne
  intro s hs u hu
  rcases le_total s u with hsu | hus
  · exact hcontrol hs hu hsu
  · rw [edist_comm, uIoc_comm]
    exact hcontrol hu hs hus

/-- The cumulative total variation `variationOnFromTo γ (Icc a b) a` of an absolutely continuous
metric-valued curve is an absolutely continuous real function on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_variationOnFromTo_Icc
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b := by
  rcases le_or_gt a b with hab | hba
  · simpa only [uIcc_of_le hab] using hγ.absolutelyContinuousOnInterval_variationOnFromTo
  · rw [Icc_eq_empty_of_lt hba,
      funext (variationOnFromTo.eq_zero_of_subsingleton γ subsingleton_empty a)]
    exact (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Total variation of an absolutely continuous metric-valued curve is its integrated metric
speed, for either orientation of the parameter interval. -/
theorem eVariationOn_eq_lintegral_metricDerivative (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) = ∫⁻ t in uIoc a b, TauCeti.metricDerivative γ t := by
  wlog hab : a ≤ b
  · rw [uIcc_comm a b, uIoc_comm a b]
    exact this hγ.symm (le_of_not_ge hab)
  have hBV := hγ.boundedVariationOn'
  let V := variationOnFromTo γ (uIcc a b) a
  have hV : AbsolutelyContinuousOnInterval V a b :=
    hγ.absolutelyContinuousOnInterval_variationOnFromTo
  have hVmono : MonotoneOn V (uIcc a b) :=
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn left_mem_uIcc
  have hnonneg : ∀ᵐ t, t ∈ uIcc a b → 0 ≤ deriv V t := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
    rw [← derivWithin_of_mem_nhds (TauCeti.uIcc_mem_nhds_of_ne ht hta htb)]
    exact hVmono.derivWithin_nonneg
  have hnonneg' : ∀ᵐ t ∂volume.restrict (uIoc a b), 0 ≤ deriv V t := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hnonneg] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem)
  have hchange : V b - V a = (eVariationOn γ (uIcc a b)).toReal := by
    dsimp [V]
    rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab]
    simp only [uIcc_of_le hab, inter_self]
  have hnormIntegral : (∫⁻ t in uIoc a b, ‖deriv V t‖ₑ) = eVariationOn γ (uIcc a b) := by
    calc
      ∫⁻ t in uIoc a b, ‖deriv V t‖ₑ = ∫⁻ t in uIoc a b, ENNReal.ofReal (deriv V t) := by
        apply lintegral_congr_ae
        filter_upwards [hnonneg'] with t ht
        exact Real.eNorm_eq_ofReal ht
      _ = ENNReal.ofReal (∫ t in a..b, deriv V t) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hV.intervalIntegrable_deriv.def' hnonneg',
          uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
      _ = eVariationOn γ (uIcc a b) := by
        rw [hV.integral_deriv_eq_sub, hchange, ENNReal.ofReal_toReal hBV]
  refine le_antisymm hγ.eVariationOn_le_lintegral_metricDerivative ?_
  rw [← hnormIntegral]
  apply lintegral_mono_ae
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hBV.ae_metricDerivative_le_enorm_deriv_variationOnFromTo] with t ht hmem
  exact ht (uIoc_subset_uIcc hmem)

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {γ : ℝ → F}

/-- In a finite-dimensional real normed space, the total variation of an absolutely continuous
curve equals the integral of the norm of its canonical derivative. -/
theorem eVariationOn_eq_lintegral_enorm_deriv (hγ : AbsolutelyContinuousOnInterval γ a b) :
    eVariationOn γ (uIcc a b) = ∫⁻ t in uIoc a b, ‖deriv γ t‖ₑ := by
  rw [hγ.eVariationOn_eq_lintegral_metricDerivative]
  apply lintegral_congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hγ.boundedVariationOn.ae_metricDerivative_eq_enorm_deriv] with t ht hmem
  exact ht (uIoc_subset_uIcc hmem)

/-- The real integrated speed of an absolutely continuous finite-dimensional curve is its total
variation converted to `ℝ`, on a nonnegative oriented parameter interval. -/
theorem integral_norm_deriv_eq_eVariationOn_toReal
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hab : a ≤ b) :
    ∫ t in a..b, ‖deriv γ t‖ = (eVariationOn γ (uIcc a b)).toReal := by
  calc
    ∫ t in a..b, ‖deriv γ t‖ = ∫ t in uIoc a b, ‖deriv γ t‖ := by
      rw [uIoc_of_le hab, intervalIntegral.integral_of_le hab]
    _ = (∫⁻ t in uIoc a b, ‖deriv γ t‖ₑ).toReal :=
      integral_norm_eq_lintegral_eNorm
        hγ.intervalIntegrable_deriv_of_finiteDimensional.def'.aestronglyMeasurable
    _ = (eVariationOn γ (uIcc a b)).toReal :=
      congrArg ENNReal.toReal hγ.eVariationOn_eq_lintegral_enorm_deriv.symm

end NormedSpace

end AbsolutelyContinuousOnInterval

namespace BoundedVariationOn

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- A curve of bounded variation on `[a, b]` is absolutely continuous there exactly when its
variation clock `t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)` is. By
`BoundedVariationOn.exists_lipschitzOnWith_one_comp_inverse_variationOnFromTo_add_sub`, an
absolutely continuous curve is therefore a 1-Lipschitz curve composed with an absolutely
continuous, strictly increasing change of parameter. -/
theorem absolutelyContinuousOnInterval_iff_variationOnFromTo_add_sub
    (hγ : BoundedVariationOn γ (Icc a b)) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval γ a b ↔
      AbsolutelyContinuousOnInterval (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)) a b := by
  have hshift : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t - a) a b :=
    (LipschitzOnWith.mk_one fun x _ y _ ↦ (dist_sub_right x y a).le).absolutelyContinuousOnInterval
  refine ⟨fun h ↦ h.absolutelyContinuousOnInterval_variationOnFromTo_Icc.fun_add hshift,
    fun h ↦ ?_⟩
  have hτ : ContinuousOn (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)) (Icc a b) := by
    simpa only [uIcc_of_le hab] using h.continuousOn
  -- Continuity of the clock gives continuity of cumulative variation, hence of the curve.
  have hV : ContinuousOn (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a) - (t - a))
      (Icc a b) := hτ.sub (continuousOn_id.sub continuousOn_const)
  simp only [add_sub_cancel_right] at hV
  have hcont : ContinuousOn γ (Icc a b) := fun t ht ↦
    (hγ.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.mpr hab) ht).mp (hV t ht)
  obtain ⟨σ, -, hστ, -, -, hLip⟩ :=
    hγ.exists_lipschitzOnWith_one_comp_inverse_variationOnFromTo_add_sub hcont
  refine (hLip.comp_absolutelyContinuousOnInterval ?_ h).congr fun t ht ↦ ?_
  · rw [uIcc_of_le hab, ← hγ.image_variationOnFromTo_add_sub_Icc hcont]
    exact mapsTo_image _ _
  · rw [uIcc_of_le hab] at ht
    exact congrArg γ (hστ ht)

end BoundedVariationOn

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integral of the derivative is at most the variation.** For every function `f` into a
real normed space and all `a, b`, `∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc a b)`. -/
theorem lintegral_enorm_deriv_le_eVariationOn (f : ℝ → E) (a b : ℝ) :
    ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ eVariationOn f (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  rcases eq_top_or_lt_top (eVariationOn f (Icc a b)) with htop | hlt
  · exact htop ▸ le_top
  have hf : BoundedVariationOn f (uIcc a b) := by rw [uIcc_of_le hab]; exact hlt.ne
  set V := variationOnFromTo f (uIcc a b) a
  have hV : MonotoneOn V (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn left_mem_uIcc
  -- Almost everywhere on `[a, b]` the speed of `f` is at most the derivative of `V`.
  have hae : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv f x‖ₑ ≤ ‖deriv V x‖ₑ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ae_metricDerivative_le_enorm_deriv_variationOnFromTo] with x hx hmem
    by_cases hd : DifferentiableAt ℝ f x
    · rw [← hd.hasDerivAt.metricDerivative_eq]
      exact hx (by rwa [uIcc_of_le hab])
    · rw [deriv_zero_of_not_differentiableAt hd, eNorm_zero]
      exact zero_le
  have hVab : V b - V a = (eVariationOn f (Icc a b)).toReal := by
    dsimp only [V]
    rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, uIcc_of_le hab,
      inter_self]
  calc ∫⁻ x in Icc a b, ‖deriv f x‖ₑ ≤ ∫⁻ x in Icc a b, ‖deriv V x‖ₑ := lintegral_mono_ae hae
    _ ≤ ENNReal.ofReal (V b - V a) := hV.lintegral_enorm_deriv_le
    _ = eVariationOn f (Icc a b) := by rw [hVab, ENNReal.ofReal_toReal hlt.ne]

/-- The integral over the line of the norm of the derivative is at most the variation. -/
theorem lintegral_enorm_deriv_le_eVariationOn_univ (g : ℝ → E) :
    ∫⁻ x, ‖deriv g x‖ₑ ≤ eVariationOn g univ := by
  have hU : (univ : Set ℝ) = ⋃ k : ℕ, Icc (-(k : ℝ)) k := by
    refine (iUnion_eq_univ_iff.2 fun x ↦ ?_).symm
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, abs_le.1 hk⟩
  rw [← setLIntegral_univ, hU, setLIntegral_iUnion_of_directed _ (Monotone.directed_le
    fun i j hij ↦ Icc_subset_Icc (by gcongr) (by gcongr)), ← hU]
  exact iSup_le fun k ↦ (lintegral_enorm_deriv_le_eVariationOn _ _ _).trans
    (eVariationOn.mono _ (subset_univ _))

/-- **Equality passes to subintervals.** If the variation of `f` on `[a, b]` is finite and equals
the integral of `‖f'‖` there, then the same equality holds on every `[s, u]` with `a ≤ s` and
`u ≤ b`. -/
theorem eVariationOn_Icc_eq_lintegral_of_eq {f : ℝ → E} {a b s u : ℝ}
    (hfin : eVariationOn f (Icc a b) ≠ ∞)
    (h : eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ) (has : a ≤ s) (hub : u ≤ b) :
    eVariationOn f (Icc s u) = ∫⁻ x in Icc s u, ‖deriv f x‖ₑ := by
  rcases lt_or_ge u s with hus | hsu
  · simp [Icc_eq_empty_of_lt hus]
  -- Both sides are additive over `[a, s]`, `[s, u]`, `[u, b]`, and each piece of the integral is
  -- at most the corresponding piece of the variation.
  have hvar {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
      eVariationOn f (Icc x y) + eVariationOn f (Icc y z) = eVariationOn f (Icc x z) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hxy hyz (mem_univ y)
  have hint {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
      (∫⁻ t in Icc x y, ‖deriv f t‖ₑ) + ∫⁻ t in Icc y z, ‖deriv f t‖ₑ =
        ∫⁻ t in Icc x z, ‖deriv f t‖ₑ := by
    simp only [← restrict_Ioc_eq_restrict_Icc]
    rw [← Ioc_union_Ioc_eq_Ioc hxy hyz,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hle (x y : ℝ) := lintegral_enorm_deriv_le_eVariationOn f x y
  have hne {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) : eVariationOn f (Icc x y) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono f (Icc_subset_Icc hx hy))
  refine le_antisymm ?_ (hle s u)
  have hsum := h
  rw [← hvar has (hsu.trans hub), ← hvar hsu hub, ← hint has (hsu.trans hub), ← hint hsu hub]
    at hsum
  refine (ENNReal.add_le_add_iff_left (hne le_rfl (hsu.trans hub))).1 <|
    (ENNReal.add_le_add_iff_right (hne (has.trans hsu) le_rfl)).1 ?_
  calc eVariationOn f (Icc a s) + eVariationOn f (Icc s u) + eVariationOn f (Icc u b)
      = (∫⁻ t in Icc a s, ‖deriv f t‖ₑ) + (∫⁻ t in Icc s u, ‖deriv f t‖ₑ) +
          ∫⁻ t in Icc u b, ‖deriv f t‖ₑ := by rw [add_assoc, add_assoc]; exact hsum
    _ ≤ eVariationOn f (Icc a s) + (∫⁻ t in Icc s u, ‖deriv f t‖ₑ) + eVariationOn f (Icc u b) :=
        add_le_add (add_le_add_left (hle a s) _) (hle u b)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Tonelli's characterization of absolute continuity.** A function of bounded variation on
`[a, b]`, `a ≤ b`, with values in a finite-dimensional real normed space, is absolutely continuous
on `[a, b]` exactly when its variation there equals the integral of the norm of its
derivative. -/
theorem absolutelyContinuousOnInterval_iff_eVariationOn_eq_lintegral {f : ℝ → F} {a b : ℝ}
    (hab : a ≤ b) (hf : BoundedVariationOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b ↔
      eVariationOn f (Icc a b) = ∫⁻ x in Icc a b, ‖deriv f x‖ₑ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← uIcc_of_le hab, h.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hab,
      restrict_Ioc_eq_restrict_Icc, uIcc_of_le hab]
  refine absolutelyContinuousOnInterval_of_edist_le_lintegral
    (m := fun x ↦ ‖deriv f x‖ₑ) ?_ fun s hs u hu ↦ ?_
  · rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc, ← h]
    exact hf
  -- On `[s, u]` the distance is at most the variation, which equals the integral.
  wlog hsu : s ≤ u generalizing s u
  · rw [edist_comm, uIoc_comm]
    exact this u hu s hs (le_of_not_ge hsu)
  rw [uIcc_of_le hab] at hs hu
  rw [uIoc_of_le hsu, restrict_Ioc_eq_restrict_Icc,
    ← eVariationOn_Icc_eq_lintegral_of_eq hf h hs.1 hu.2]
  exact eVariationOn.edist_le f (left_mem_Icc.2 hsu) (right_mem_Icc.2 hsu)

end TauCeti
