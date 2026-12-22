/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.OrientedReparametrization
public import TauCeti.Geometry.Manifold.LipschitzCurve.Metric
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Basic

/-!
# Lorentzian length

The *Lorentzian length* of a curve `γ` on `[a, b]` for a Lorentzian metric `g` is

  `L(γ) = ∫_a^b √(-g(γ'(t), γ'(t))) dt`.

It is meant for causal curves. With the convention `√x = 0` for `x ≤ 0`, the definition ignores the
spacelike part of an arbitrary curve.

The metric may be of any class `C^k`, continuous metrics included. The integrand is integrable for
every locally Lipschitz curve, so that the length is finite and additive under concatenation. The
length is invariant under all oriented changes of parameter, in particular under increasing
bi-Lipschitz ones and under increasing piecewise `C¹` ones with positive one-sided derivatives. The
length of a causal curve vanishes exactly when almost all its velocities are null, and the length of
a timelike curve is positive.

## Main definitions

* `TauCeti.Manifold.lorentzianLength g γ a b`: the Lorentzian length of `γ` on `[a, b]`.

## Main results

* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.intervalIntegrable_sqrt_neg_apply_curveVelocity`:
  integrability of the integrand.
* `TauCeti.Manifold.lorentzianLength_add_adjacent` and `TauCeti.Manifold.lorentzianLength_if_le`:
  additivity and concatenation.
* `TauCeti.Manifold.lorentzianLength_comp` and
  `TauCeti.IsOrientedReparametrization.lorentzianLength_eq`: invariance under oriented changes of
  parameter.
* `TauCeti.Manifold.lorentzianLength_comp_const_sub` and
  `TauCeti.Manifold.lorentzianLength_comp_neg`: reversal.
* `lorentzianLength_eq_zero_iff` and `lorentzianLength_pos`, in the namespaces
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeLipschitzCurve`: vanishing and
  positivity.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §2.9.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {γ δ : ℝ → M} {φ : ℝ → ℝ} {a b c d : ℝ}

/-- The *Lorentzian length* `∫_a^b √(-g(γ', γ')) dt` of a curve `γ` on `[a, b]`. -/
noncomputable def lorentzianLength (g : LorentzianMetric I M k) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))

/-- The Lorentzian length as an integral. -/
theorem lorentzianLength_def (g : LorentzianMetric I M k) (γ : ℝ → M) (a b : ℝ) :
    lorentzianLength g γ a b =
      ∫ t in a..b, √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) :=
  (rfl)

/-- The Lorentzian length over a degenerate interval is `0`. -/
@[simp]
theorem lorentzianLength_same (g : LorentzianMetric I M k) (γ : ℝ → M) (a : ℝ) :
    lorentzianLength g γ a a = 0 :=
  intervalIntegral.integral_same

/-- The Lorentzian length is nonnegative. -/
theorem lorentzianLength_nonneg (g : LorentzianMetric I M k) (γ : ℝ → M) (hab : a ≤ b) :
    0 ≤ lorentzianLength g γ a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

/-- The integrand of the Lorentzian length only depends on the germ of the curve. -/
private theorem sqrt_neg_apply_curveVelocity_congr (g : LorentzianMetric I M k)
    (h : EqOn γ δ (uIoo a b)) :
    EqOn (fun t ↦ √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      (fun t ↦ √(-g (δ t) (curveVelocity I δ t) (curveVelocity I δ t))) (uIoo a b) := by
  intro t ht
  have hlift : curveVelocityLift I γ t = curveVelocityLift I δ t := by
    have hev := h.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
    rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
    exact (hev.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hev.eq_of_nhds
  -- The integrand is a function of the velocity as a point of the tangent bundle.
  let f (p : TangentBundle I M) : ℝ := √(-g p.proj p.snd p.snd)
  have key (η : ℝ → M) : √(-g (η t) (curveVelocity I η t) (curveVelocity I η t)) =
      f (curveVelocityLift I η t) := by
    rw [curveVelocityLift_apply]
  exact (key γ).trans ((congrArg f hlift).trans (key δ).symm)

/-- The Lorentzian length on `[a, b]` only depends on the values of the curve on `(a, b)`. -/
theorem lorentzianLength_congr (g : LorentzianMetric I M k) (h : EqOn γ δ (uIoo a b)) :
    lorentzianLength g γ a b = lorentzianLength g δ a b :=
  intervalIntegral.integral_congr_uIoo (sqrt_neg_apply_curveVelocity_congr g h)

/-- **Reversal** preserves the Lorentzian length: reflecting the parameter interval at `d / 2` does
not change the length. -/
@[simp]
theorem lorentzianLength_comp_const_sub (g : LorentzianMetric I M k) (γ : ℝ → M) (a b d : ℝ) :
    lorentzianLength g (fun t ↦ γ (d - t)) a b = lorentzianLength g γ (d - b) (d - a) := by
  rw [lorentzianLength_def, lorentzianLength_def, ← intervalIntegral.integral_comp_sub_left
    fun t ↦ √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [curveVelocity_comp_const_sub, map_neg, neg_apply, neg_neg]

/-- **Reversal** preserves the Lorentzian length. -/
@[simp]
theorem lorentzianLength_comp_neg (g : LorentzianMetric I M k) (γ : ℝ → M) (a b : ℝ) :
    lorentzianLength g (fun t ↦ γ (-t)) a b = lorentzianLength g γ (-b) (-a) := by
  simpa only [zero_sub] using lorentzianLength_comp_const_sub g γ a b 0

/-! ### Integrability and additivity -/

section Integrable

variable [CompleteSpace E]

/-- **Finiteness of the Lorentzian length**: for a locally Lipschitz curve on a compact interval the
integrand `√(-g(γ', γ'))` is integrable. -/
theorem IsLocallyLipschitzCurveOn.intervalIntegrable_sqrt_neg_apply_curveVelocity
    (h : IsLocallyLipschitzCurveOn I γ (uIcc a b)) (g : LorentzianMetric I M k) :
    IntervalIntegrable (fun t ↦ √(-g (γ t) (curveVelocity I γ t) (curveVelocity I γ t)))
      volume a b := by
  have hf := h.intervalIntegrable_apply_curveVelocity g.val
  simp only [LorentzianMetric.val_apply] at hf
  refine (hf.norm.add (intervalIntegrable_const (c := 1))).mono_fun
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (intervalIntegrable_iff.1 hf.neg).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  have key (x : ℝ) : ‖√(-x)‖ ≤ ‖‖x‖ + 1‖ := by
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [neg_abs_le x, abs_nonneg x]⟩
  exact key _

/-- **Additivity**: for a curve that is locally Lipschitz on `[a, b]` and on `[b, c]`, the
Lorentzian lengths over the two intervals add up to the one over `[a, c]`. -/
theorem lorentzianLength_add_adjacent (g : LorentzianMetric I M k)
    (hab : IsLocallyLipschitzCurveOn I γ (uIcc a b))
    (hbc : IsLocallyLipschitzCurveOn I γ (uIcc b c)) :
    lorentzianLength g γ a b + lorentzianLength g γ b c = lorentzianLength g γ a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (hab.intervalIntegrable_sqrt_neg_apply_curveVelocity g)
    (hbc.intervalIntegrable_sqrt_neg_apply_curveVelocity g)

/-- **Additivity under concatenation**: the length of the concatenation of two locally Lipschitz
curves is the sum of their lengths. The curves are usually assumed to satisfy `γ b = δ b`, but a
jump does not contribute to the length. -/
theorem lorentzianLength_if_le (g : LorentzianMetric I M k) (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hδ : IsLocallyLipschitzCurveOn I δ (Icc b c)) :
    lorentzianLength g (fun t ↦ if t ≤ b then γ t else δ t) a c =
      lorentzianLength g γ a b + lorentzianLength g δ b c := by
  have h₁ : EqOn (fun t ↦ if t ≤ b then γ t else δ t) γ (uIoo a b) := fun t ht ↦
    ite_eq_left (uIoo_of_le hab ▸ ht).2.le
  have h₂ : EqOn (fun t ↦ if t ≤ b then γ t else δ t) δ (uIoo b c) := fun t ht ↦
    ite_eq_right (uIoo_of_le hbc ▸ ht).1.not_ge
  rw [← lorentzianLength_congr g h₁, ← lorentzianLength_congr g h₂]
  rw [← uIcc_of_le hab] at hγ
  rw [← uIcc_of_le hbc] at hδ
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((hγ.intervalIntegrable_sqrt_neg_apply_curveVelocity g).congr_uIoo
      (sqrt_neg_apply_curveVelocity_congr g h₁).symm)
    ((hδ.intervalIntegrable_sqrt_neg_apply_curveVelocity g).congr_uIoo
      (sqrt_neg_apply_curveVelocity_congr g h₂).symm)).symm

end Integrable

/-! ### Changes of parameter -/

/-- **Invariance under changes of parameter**: for an oriented change of parameter `φ` from `[c, d]`
onto `[φ c, φ d]`, the length of `γ ∘ φ` on `[c, d]` is the length of `γ` on `[φ c, φ d]`. For an
increasing bi-Lipschitz `φ` use `TauCeti.IsIncreasingBiLipschitzOn.isOrientedChangeOfParameter`, and
for an increasing piecewise `C¹` one with positive one-sided derivatives use
`TauCeti.Manifold.IsPiecewiseC1Reparam.isOrientedChangeOfParameter`. -/
theorem lorentzianLength_comp (g : LorentzianMetric I M k) (γ : ℝ → M) (hcd : c ≤ d)
    (hφ : IsOrientedChangeOfParameter φ (Icc c d) (Icc (φ c) (φ d))) :
    lorentzianLength g (γ ∘ φ) c d = lorentzianLength g γ (φ c) (φ d) := by
  have hle := hφ.strictMonoOn.monotoneOn (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  rw [lorentzianLength_def, lorentzianLength_def, intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, ← hφ.setIntegral_deriv_smul_comp]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [hφ.ae_curveVelocity_comp_eq_smul (I := I) γ, hφ.ae_deriv_pos] with t hv hpos ht
  rw [hv ht, Function.comp_apply, map_smul, map_smul, smul_apply, smul_smul, ← smul_neg,
    smul_eq_mul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hpos ht).le, smul_eq_mul]

end Manifold

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {γ δ : ℝ → M} {a b c d : ℝ}

/-- **Invariance under oriented reparametrization**: oriented reparametrizations of a curve on
a compact interval have the same Lorentzian length. -/
theorem IsOrientedReparametrization.lorentzianLength_eq
    (h : IsOrientedReparametrization γ (Icc a b) δ (Icc c d)) (g : LorentzianMetric I M k)
    (hab : a ≤ b) :
    lorentzianLength g γ a b = lorentzianLength g δ c d := by
  obtain ⟨φ, hφ, heq⟩ := isOrientedReparametrization_iff.1 h
  have hmono := hφ.strictMonoOn.monotoneOn
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hcd : c ≤ d := (hφ.mapsTo ha).1.trans (hφ.mapsTo ha).2
  obtain ⟨x, hx, rfl⟩ := hφ.image_eq ▸ left_mem_Icc.2 hcd
  obtain ⟨y, hy, rfl⟩ := hφ.image_eq ▸ right_mem_Icc.2 hcd
  have hxa : φ x = φ a := le_antisymm (hφ.mapsTo ha).1 (hmono ha hx hx.1)
  have hyb : φ y = φ b := le_antisymm (hmono hy hb hy.2) (hφ.mapsTo hb).2
  rw [hxa, hyb] at hφ ⊢
  rw [← lorentzianLength_comp g δ hab hφ]
  exact lorentzianLength_congr g (heq.mono (uIoo_of_le hab ▸ Ioo_subset_Icc_self))

/-! ### Causal and timelike curves -/

namespace Manifold.LorentzianMetric.TimeOrientation

variable [CompleteSpace E] {g : LorentzianMetric I M k} {τ : g.TimeOrientation}

/-- The length of a future-directed causal curve vanishes iff almost all its velocities are null. -/
theorem IsFutureCausalCurve.lorentzianLength_eq_zero_iff (h : τ.IsFutureCausalCurve γ a b) :
    lorentzianLength g γ a b = 0 ↔
      ∀ᵐ t ∂volume.restrict (Icc a b), (g (γ t)).toBilinForm.IsNull (curveVelocity I γ t) := by
  have hint := (uIcc_of_le h.lt.le ▸ h.isLocallyLipschitzCurveOn :
    IsLocallyLipschitzCurveOn I γ (uIcc a b)).intervalIntegrable_sqrt_neg_apply_curveVelocity g
  rw [lorentzianLength_def, intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae h.lt.le
    (.of_forall fun _ ↦ Real.sqrt_nonneg _) hint, restrict_Ioc_eq_restrict_Icc]
  refine Filter.eventually_congr ?_
  filter_upwards [(isFutureCausalCurve_iff.1 h).2.2] with t ht
  have hle := (LinearMap.BilinForm.isCausal_iff.1 ht.isCausal).1
  rw [ContinuousLinearMap.toBilinForm_apply] at hle
  rw [Pi.zero_apply, Real.sqrt_eq_zero (neg_nonneg.2 hle), neg_eq_zero,
    LinearMap.BilinForm.isNull_iff, ContinuousLinearMap.toBilinForm_apply]
  exact (and_iff_left ht.ne_zero).symm

/-- **The length of a future-directed timelike Lipschitz curve is positive.** This includes the
piecewise `C¹` timelike curves, by `IsFutureTimelikeCurve.isFutureTimelikeLipschitzCurve`. -/
theorem IsFutureTimelikeLipschitzCurve.lorentzianLength_pos
    (h : τ.IsFutureTimelikeLipschitzCurve γ a b) : 0 < lorentzianLength g γ a b := by
  refine (lorentzianLength_nonneg g γ h.lt.le).lt_of_ne' fun h0 ↦ ?_
  have hnull := h.isFutureCausalCurve.lorentzianLength_eq_zero_iff.1 h0
  have : NeZero (volume.restrict (Icc a b)) := ⟨by simp [Measure.restrict_eq_zero, h.lt]⟩
  obtain ⟨t, ht, ht'⟩ := (hnull.and (isFutureTimelikeLipschitzCurve_iff.1 h).2.2).exists
  exact (LinearMap.BilinForm.isTimelike_iff.1 ht'.isTimelike).ne
    (LinearMap.BilinForm.isNull_iff.1 ht).1

/-- **The length of a future-directed timelike piecewise `C¹` curve is positive.** -/
theorem IsFutureTimelikeCurve.lorentzianLength_pos (h : τ.IsFutureTimelikeCurve γ a b) :
    0 < lorentzianLength g γ a b :=
  h.isFutureTimelikeLipschitzCurve.lorentzianLength_pos

end Manifold.LorentzianMetric.TimeOrientation

end TauCeti
