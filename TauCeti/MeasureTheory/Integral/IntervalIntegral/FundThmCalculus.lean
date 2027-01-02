/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Supplements to the fundamental theorem of calculus

Mathlib's `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` evaluates `∫ x in a..b, f x` as
`F b - F a` for an antiderivative `F` that is continuous on `[a, b]`, provided `f` is interval
integrable. When `f` is nonnegative on `(a, b)` the integrability is automatic
(`intervalIntegral.integrableOn_deriv_of_nonneg`), which matters for integrands that are unbounded
at an endpoint, such as `1 / √(x - a)`. This file records the combined statement.
It also records the form of FTC-2 for an antiderivative on `(a, b]` that has a limit, and not
necessarily a value, at the left endpoint.

In the converse direction, FTC-1 recovers the derivative of a `T`-periodic function `x` from the
integral equation `x(t) - x(0) = ∫₀ᵗ Y` over a single period `[0, T]`, when `Y` is continuous and
`T`-periodic: FTC-1 gives the derivative within `[0, T]`, and periodicity extends it to all of `ℝ`
(`TauCeti.hasDerivAt_of_periodic_of_hasDerivWithinAt`).

It also records the slope form of FTC-1 at a point of right continuity: the right integral
averages `(t - a)⁻¹ • ∫ u in a..t, g u` tend to `g a` as `t → a⁺`.

An integral upper bound on the right derivatives of continuous regularizations passes to their
pointwise limit when the approximation error is bounded by a vanishing multiple of an integrable
function (`TauCeti.intervalIntegral.sub_le_integral_of_regularized_deriv_le`).

It also records that the integral of `B (f x) (f' x)` for a continuous bilinear map `B` is
unchanged by subtracting a constant `m` from `f` when `B m (f a) = B m (f b)`, because
`∫ B m f' = B m (f b - f a)`. This holds along a loop (`f a = f b`) for every `m`, and along an
arc with endpoints in a subspace isotropic for `B` for every `m` in that subspace.

For a Banach-valued integrand `f`, the primitive `u ↦ ∫ t in a..u, f t` has derivative
`f x` when `f` is continuous on a set containing both the segment from `a` to `x` and a
neighbourhood of `x`. In particular, if `f` is continuous on `[a, b]`, then a constant plus
this primitive has derivative `f x` on `(a, b)`.
On any interval `s`, a primitive based in `s` has derivative `f x` within `s` at every `x ∈ s`
when `f` is continuous on `s`. This includes both endpoints of a closed interval.
Integrating once more, if `g` is a primitive of `v ↦ v • f v` within `[a, x]` for `f`
continuous there, the repeated integral `∫_a^x ∫_a^v f` is `x • ∫_a^x f - g x + g a`.
FTC-2 also holds for an antiderivative with derivatives within `[[a, b]]` at every point of
`[[a, b]]`, since these are derivatives at the interior points.

## Main declarations

* `TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg`
* `TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto_nhdsGT`
* `TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivWithinAt_uIcc`
* `TauCeti.intervalIntegral.tendsto_sub_inv_smul_integral_nhdsGT`
* `ContinuousOn.hasDerivAt_primitive`
* `ContinuousOn.hasDerivWithinAt_integral`
* `TauCeti.intervalIntegral.integral_integral_eq_smul_integral_sub_add`
* `TauCeti.intervalIntegral.sub_le_integral_of_regularized_deriv_le`
* `ContinuousOn.integral_hasDerivAt_of_mem_Ioo`
* `ContinuousOn.hasDerivAt_of_eq_add_integral`
* `TauCeti.hasDerivAt_of_periodic_of_sub_eq_integral`
* `ContinuousLinearMap.intervalIntegral_apply_apply_eq_sub_const`

## References

* The regularization comparison follows J. Morgan and G. Tian, *Correction to Section 19.2 of
  Ricci Flow and the Poincaré Conjecture*, Lemma 0.4, <https://arxiv.org/abs/1512.00699>.
* Lean source formalizations for the comparison: <https://github.com/frenzymath/lean-eval-submissions>
  and <https://github.com/frenzymath/PoincareConjecture>.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace TauCeti

namespace intervalIntegral

open Filter in
/-- **FTC-2 with a limit at the left endpoint.** If `G` has derivative `g` on `(a, b]`, where `g` is
interval integrable on `[a, b]`, and `G` tends to `m` at `a` from the right, then
`∫ t in a..b, g t = G b - m`. The value of `G` at `a` does not matter. -/
theorem integral_eq_sub_of_hasDerivAt_of_tendsto_nhdsGT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G g : ℝ → E} {a b : ℝ} {m : E} (hab : a < b)
    (hd : ∀ t ∈ Ioc a b, HasDerivAt G (g t) t) (hi : IntervalIntegrable g volume a b)
    (ha : Tendsto G (𝓝[>] a) (𝓝 m)) : ∫ t in a..b, g t = G b - m :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (fun t ht => hd t ⟨ht.1, ht.2.le⟩) hi ha
    ((hd b ⟨hab, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- **FTC-2 for a nonnegative derivative.** If `F` is continuous on `[a, b]` and has derivative
`f x ≥ 0` at every `x ∈ (a, b)`, then `∫ x in a..b, f x = F b - F a`; the integrability of `f`
is a consequence rather than a hypothesis. -/
theorem integral_eq_sub_of_hasDerivAt_of_le_of_nonneg {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) : ∫ x in a..b, f x = F b - F a :=
  _root_.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (_root_.intervalIntegral.integrableOn_deriv_of_nonneg hF hd hf))

/-- **Right integral averages at a point of right continuity.** If `g` is strongly measurable
near `a` from the right and continuous at `a` from the right, then the integral averages
`(t - a)⁻¹ • ∫ u in a..t, g u` tend to `g a` as `t → a⁺`. This is the slope form of FTC-1
(`intervalIntegral.integral_hasDerivWithinAt_right`). -/
theorem tendsto_sub_inv_smul_integral_nhdsGT {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a : ℝ}
    (hmeas : StronglyMeasurableAtFilter g (𝓝[>] a) volume)
    (hg : ContinuousWithinAt g (Ioi a) a) :
    Filter.Tendsto (fun t ↦ (t - a)⁻¹ • ∫ u in a..t, g u) (𝓝[>] a) (𝓝 (g a)) := by
  have h : HasDerivWithinAt (fun t ↦ ∫ u in a..t, g u) (g a) (Ioi a) a :=
    (_root_.intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hmeas
      hg).Ioi_of_Ici
  refine ((hasDerivWithinAt_iff_tendsto_slope' (by simp : a ∉ Ioi a)).mp h).congr fun t ↦ ?_
  rw [slope_def_module, _root_.intervalIntegral.integral_same, sub_zero]

/-- **Differentiating a primitive.** It suffices for the Banach-valued integrand to be
continuous on a set containing the integration segment and a neighbourhood of its moving end. -/
theorem _root_.ContinuousOn.hasDerivAt_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : ℝ → E} {s : Set ℝ} {a t : ℝ}
    (hw : ContinuousOn w s) (ht : s ∈ 𝓝 t) (hseg : uIcc a t ⊆ s) :
    HasDerivAt (fun b ↦ ∫ r in a..b, w r) (w t) t :=
  _root_.intervalIntegral.integral_hasDerivAt_right (hw.mono hseg).intervalIntegrable
    ((hw.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t
      (mem_interior_iff_mem_nhds.mpr ht)) (hw.continuousAt ht)

/-- **Differentiating a primitive within an interval.** A continuous Banach-valued integrand
on an interval is the derivative within that interval of its primitive based at any point
of the interval. -/
theorem _root_.ContinuousOn.hasDerivWithinAt_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {s : Set ℝ} [hs : s.OrdConnected] {a t : ℝ}
    (hf : ContinuousOn f s) (ha : a ∈ s) (ht : t ∈ s) :
    HasDerivWithinAt (fun b ↦ ∫ r in a..b, f r) (f t) s t := by
  have : TendstoIxxClass Ioc (𝓝[s] t) (𝓝[s] t) :=
    tendstoIxxClass_of_subset fun _ _ ↦ Ioc_subset_Icc_self
  have : _root_.intervalIntegral.FTCFilter t (𝓝[s] t) (𝓝[s] t) :=
    { pure_le := pure_le_nhdsWithin ht
      le_nhds := nhdsWithin_le_nhds
      meas_gen := hs.measurableSet.nhdsWithin_isMeasurablyGenerated t }
  exact _root_.intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (hs.uIcc_subset ha ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin hs.measurableSet t) (hf t ht)

/-- **Repeated integration on an interval.** If the Banach-valued integrand `f` is continuous
between `a` and `x` (in either order) and `g` is a primitive of `v ↦ v • f v` within that
closed interval, then
`∫_a^x ∫_a^v f(t) dt dv = x • ∫_a^x f - g x + g a`. -/
theorem integral_integral_eq_smul_integral_sub_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a x : ℝ} (hf : ContinuousOn f [[a, x]])
    (hg : ∀ v ∈ [[a, x]], HasDerivWithinAt g (v • f v) [[a, x]] v) :
    ∫ v in a..x, ∫ t in a..v, f t = x • (∫ t in a..x, f t) - g x + g a := by
  -- `v ↦ ∫_a^v f` has derivative `f v` within `[a, x]`
  have hF (v : ℝ) (hv : v ∈ [[a, x]]) :
      HasDerivWithinAt (fun v ↦ ∫ t in a..v, f t) (f v) [[a, x]] v :=
    hf.hasDerivWithinAt_integral left_mem_uIcc hv
  -- so `v ↦ v • ∫_a^v f - g v` has derivative `∫_a^v f` within `[a, x]`
  have hH (v : ℝ) (hv : v ∈ [[a, x]]) :
      HasDerivWithinAt (fun v ↦ v • (∫ t in a..v, f t) - g v) (∫ t in a..v, f t) [[a, x]] v :=
    (((hasDerivWithinAt_id v _).smul (hF v hv)).sub (hg v hv)).congr_deriv (by simp)
  rw [_root_.intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun v hv ↦ (hH v hv).continuousWithinAt)
    (fun v hv ↦ ((hH v (Ioo_subset_Icc_self hv)).hasDerivAt
      (Icc_mem_nhds hv.1 hv.2)).hasDerivWithinAt)
    (ContinuousOn.intervalIntegrable fun v hv ↦ (hF v hv).continuousWithinAt)]
  simp only [_root_.intervalIntegral.integral_same, smul_zero, zero_sub, sub_neg_eq_add]

private theorem integrableOn_of_regularized_bounds {T L : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {s t : ℝ}
    (hL : IntegrableOn L (Icc s t))
    (hR : ∀ ε : ℝ, 0 < ε → ContinuousOn (R ε) (Icc s t))
    (herror : ∀ ε : ℝ, 0 < ε → ∀ r ∈ Icc s t, T r ≤ R ε r ∧ R ε r ≤ T r + ε * L r) :
    IntegrableOn T (Icc s t) := by
  have hR₁ := (hR 1 one_pos).integrableOn_Icc (μ := volume)
  refine (hR₁.abs.add hL.abs).mono' ?_ ?_
  · apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n : ℕ ↦ R (1 / ((n : ℝ) + 1)))
    · exact fun n ↦ ((hR _ (by positivity)).integrableOn_Icc).aestronglyMeasurable
    · apply ae_restrict_of_forall_mem measurableSet_Icc
      intro r hr
      have hlim : Tendsto (fun n : ℕ ↦ T r + (1 / ((n : ℝ) + 1)) * L r) atTop (𝓝 (T r)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (L r))
      exact tendsto_const_nhds.squeeze hlim
        (fun n ↦ (herror _ (by positivity) r hr).1)
        (fun n ↦ (herror _ (by positivity) r hr).2)
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro r hr
    obtain ⟨hle, hupper⟩ := herror 1 one_pos r hr
    rw [Real.norm_eq_abs]
    -- Evaluate the pointwise sum defining the integrable majorant.
    change |T r| ≤ |R 1 r| + |L r|
    rw [abs_le]
    constructor <;> linarith [le_abs_self (R 1 r), neg_abs_le (R 1 r), le_abs_self (L r)]

/-- An upper bound on the right derivatives of continuous regularizations `R ε` bounds the
increment of their limit `T`. The approximation error is bounded by `ε * L` pointwise,
and derivatives are required only in the interior of the interval. -/
theorem sub_le_integral_of_regularized_deriv_le {T L : ℝ → ℝ} {R D : ℝ → ℝ → ℝ}
    {A B s t : ℝ} (hst : s ≤ t)
    (hL : IntegrableOn L (Icc s t))
    (hR : ∀ ε : ℝ, 0 < ε → ContinuousOn (R ε) (Icc s t))
    (herror : ∀ ε : ℝ, 0 < ε → ∀ r ∈ Icc s t, T r ≤ R ε r ∧ R ε r ≤ T r + ε * L r)
    (hderiv : ∀ ε : ℝ, 0 < ε → ∀ r ∈ Ioo s t,
      HasDerivWithinAt (R ε) (D ε r) (Ioi r) r ∧ D ε r ≤ A * R ε r + B * L r) :
    T t - T s ≤ ∫ r in s..t, A * T r + B * L r := by
  have hT := integrableOn_of_regularized_bounds hL hR herror
  have hTi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 hT
  have hLi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 hL
  let I : ℝ := ∫ r in s..t, A * T r + B * L r
  let C : ℝ := L s + |A| * ∫ r in s..t, L r
  have happrox (ε : ℝ) (hε : 0 < ε) : T t - T s ≤ I + ε * C := by
    have hRc := hR ε hε
    have hRi := hRc.intervalIntegrable_of_Icc (μ := volume) hst
    have hb := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hRc
      (fun r hr ↦ (hderiv ε hε r hr).1)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).1
        ((hRi.const_mul A).add (hLi.const_mul B))) (fun r hr ↦ (hderiv ε hε r hr).2)
    have hi : (∫ r in s..t, A * R ε r + B * L r) ≤ I + (|A| * ε) * ∫ r in s..t, L r := by
      calc
        _ ≤ ∫ r in s..t, (A * T r + B * L r) + (|A| * ε) * L r := by
          apply intervalIntegral.integral_mono_on hst ((hRi.const_mul A).add (hLi.const_mul B))
            (((hTi.const_mul A).add (hLi.const_mul B)).add (hLi.const_mul (|A| * ε)))
          intro r hr
          obtain ⟨hle, hupper⟩ := herror ε hε r hr
          have he : A * (R ε r - T r) ≤ |A| * (ε * L r) :=
            (mul_le_mul_of_nonneg_right (le_abs_self A) (sub_nonneg.mpr hle)).trans
              (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hupper) (abs_nonneg A))
          linarith only [he]
        _ = I + (|A| * ε) * ∫ r in s..t, L r := by
          rw [intervalIntegral.integral_add ((hTi.const_mul A).add (hLi.const_mul B))
            (hLi.const_mul (|A| * ε)), intervalIntegral.integral_const_mul]
    have hs' := (herror ε hε s ⟨le_rfl, hst⟩).2
    have ht' := (herror ε hε t ⟨hst, le_rfl⟩).1
    dsimp only [C]
    nlinarith only [hi, hb, hs', ht']
  exact TauCeti.le_of_forall_pos_mul_le happrox

/-- **FTC-2 for derivatives within `[[a, b]]`.** If `F` has derivative `f x` within the unordered
interval `[[a, b]]` at every `x ∈ [[a, b]]`, and `f` is interval integrable on `[a, b]`, then
`∫ x in a..b, f x = F b - F a`. -/
theorem integral_eq_sub_of_hasDerivWithinAt_uIcc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F f : ℝ → E} {a b : ℝ}
    (hF : ∀ x ∈ uIcc a b, HasDerivWithinAt F (f x) (uIcc a b) x)
    (hf : IntervalIntegrable f volume a b) : ∫ x in a..b, f x = F b - F a :=
  _root_.intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hF x hx).continuousWithinAt)
    (fun x hx ↦ ((hF x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt) hf

end intervalIntegral

/-- **FTC-1 on an open interval.** If a Banach-valued `f` is continuous on `[a, b]`, its primitive
`u ↦ ∫ t in a..u, f t` has derivative `f x` at every interior point `x ∈ (a, b)`. -/
theorem _root_.ContinuousOn.integral_hasDerivAt_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b x : ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ioo a b) : HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f x) x :=
  hf.hasDerivAt_primitive (Icc_mem_nhds hx.1 hx.2)
    (uIcc_subset_Icc (left_mem_Icc.mpr (hx.1.trans hx.2).le) (Ioo_subset_Icc_self hx))

/-- If a Banach-valued `g` is continuous on `[a, b]` and `f t = f a + ∫ s in a..t, g s` for
`t ∈ (a, b)`, then `f` has derivative `g x` at every `x ∈ (a, b)`. -/
theorem _root_.ContinuousOn.hasDerivAt_of_eq_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a b x : ℝ} (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Ioo a b) (heq : ∀ t ∈ Ioo a b, f t = f a + ∫ s in a..t, g s) :
    HasDerivAt f (g x) x :=
  ((hg.integral_hasDerivAt_of_mem_Ioo hx).const_add (f a)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) heq)

/-- **Periodic solutions of an integral equation.** Let `x` and a continuous `Y` be `T`-periodic,
with `T > 0`. If `x t - x 0 = ∫₀ᵗ Y` for every `t ∈ [0, T]`, then `x` has derivative `Y t` at every
`t`. -/
theorem hasDerivAt_of_periodic_of_sub_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x Y : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hxper : Function.Periodic x T) (hY : Continuous Y) (hYper : Function.Periodic Y T)
    (hint : ∀ t ∈ Icc 0 T, x t - x 0 = ∫ τ in 0..t, Y τ) (t : ℝ) : HasDerivAt x (Y t) t := by
  refine hasDerivAt_of_periodic_of_hasDerivWithinAt hT hxper hYper 0 (fun s hs ↦ ?_) t
  rw [zero_add] at hs ⊢
  -- On `[0, T]`, `x` agrees with `x 0 + ∫₀ᵗ Y`, which has derivative `Y` by FTC-1.
  exact ((_root_.intervalIntegral.integral_hasDerivAt_right (hY.intervalIntegrable 0 s)
    (hY.stronglyMeasurableAtFilter _ _) hY.continuousAt).const_add (x 0)).hasDerivWithinAt
    |>.congr_of_mem (fun r hr ↦ by rw [← hint r hr, add_sub_cancel]) hs

end TauCeti

namespace ContinuousLinearMap

/-- For `f` continuous on `[a, b]` with derivative `f'` in the interior, subtracting a constant `m`
from the first argument does not change the integral of `B (f x) (f' x)` when
`B m (f a) = B m (f b)`, since `∫ B m f' = B m (f b) - B m (f a)`. This holds for every `m` along
a loop, `f a = f b`. -/
theorem intervalIntegral_apply_apply_eq_sub_const {V G : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : V →L[ℝ] V →L[ℝ] G) {a b : ℝ}
    {f f' : ℝ → V}
    (hfc : ContinuousOn f [[a, b]])
    (hf : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x) {m : V}
    (hm : B m (f a) = B m (f b)) (hf'ii : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, B (f x) (f' x) = ∫ x in a..b, B (f x - m) (f' x) := by
  have hBm : IntervalIntegrable (fun x => B m (f' x)) volume a b :=
    ⟨(B m).integrable_comp hf'ii.1, (B m).integrable_comp hf'ii.2⟩
  -- Without completeness of `G` every integral in `G` vanishes.
  by_cases hG : CompleteSpace G
  swap
  · simp [intervalIntegral, integral_of_not_completeSpace hG]
  have hmean : ∫ x in a..b, B m (f' x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right ((B m).continuous.comp_continuousOn hfc)
      (fun x hx => ((B m).hasFDerivAt.comp_hasDerivAt x (hf x hx)).hasDerivWithinAt) hBm]
    simp [hm]
  by_cases hint : IntervalIntegrable (fun x => B (f x - m) (f' x)) volume a b
  · rw [← add_zero (∫ x in a..b, B (f x - m) (f' x)), ← hmean,
      ← intervalIntegral.integral_add hint hBm]
    simp [map_sub]
  · -- if `B (f x - m) (f' x)` is not integrable then neither is `B (f x) (f' x)`, as `B m (f' x)`
    -- is, and both integrals vanish
    have hfint : ¬ IntervalIntegrable (fun x => B (f x) (f' x)) volume a b := fun h =>
      hint (by simpa [map_sub] using h.sub hBm)
    rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_undef hfint]

end ContinuousLinearMap
