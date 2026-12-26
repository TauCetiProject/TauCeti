/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Section.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Vitali
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.LowerBound
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.WeakDeriv
import TauCeti.Analysis.Convex.Section.Dilation
import TauCeti.Analysis.Convex.Section.Stopping
import TauCeti.MeasureTheory.Integral.SelfImprovement

/-!
# The interior `W^{2,1+ε}` estimate on sections

Let `u` be convex on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ`. This file proves the interior estimate
of De Philippis, Figalli and Savin on a section `S(x, h)`: for some `ε > 0` the average of
`‖D(∇ u)‖ ^ (1 + ε)` over `S(x, h)` is at most a constant times `(h ‖T.linear‖²) ^ (1 + ε)`, where
`T` is an affine map that expands `S(x, h)` over the unit ball. The number `h ‖T.linear‖²` is the
size of the second derivatives that the shape of the section predicts; if the section is comparable
with a ball of radius `ρ`, it is comparable with `h / ρ ^ 2`. Both `ε` and the constant depend only
on the space, the Haar measure and an upper bound for `Λ / λ`.

The integral of `‖D(∇ u)‖` itself over `S(x, 2h)` is bounded by the estimate
`TauCeti.exists_forall_lintegral_enorm_hessian_le_and_totalVariationOn_le`. The gain of the power
`ε` comes from a level-set estimate and the self-improvement lemma
`TauCeti.exists_lintegral_rpow_le_of_setLIntegral_lt_le_mul_measure_lt`. To prove the level-set
estimate, the set `{‖D(∇ u)‖ > M}` is covered by sections `S(y, k)` on which the second derivatives
have size comparable with `M`; they are found by a stopping argument in the height
(`TauCeti.exists_stopping_height`). Engulfing compares sections at `x` and at `y`, which gives the
threshold for `M`, and small sections at `y` shrink geometrically, which keeps the covering inside a
slightly larger section at `x`. The local estimates are added up by
`TauCeti.exists_forall_measure_le_mul_of_forall_convexSection`.

## Main statements

* `TauCeti.exists_forall_setLIntegral_hessian_lt_le`: the level-set estimate for the Hessian;
* `TauCeti.exists_forall_lintegral_hessian_rpow_le`: the `W^{2,1+ε}` estimate on sections.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, §2.
-/

public section

namespace TauCeti

open MeasureTheory Set Filter Metric InnerProductSpace TopologicalSpace Asymptotics
open scoped ENNReal NNReal Topology Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Engulfing in both directions, for the section `S(x, 2h)` and a section of comparable height at
one of its points. -/
private theorem exists_forall_convexSection_subset_and_subset (κ : ℝ≥0) :
    ∃ θ : ℝ, 1 ≤ θ ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x y : E)
      (ℓ m : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0), 0 < h → IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) → (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) →
      (Bornology.IsBounded (convexSection Ω u x ℓ (4 * h)) ∧
        closure (convexSection Ω u x ℓ (4 * h)) ⊆ Ω) →
      (Bornology.IsBounded (convexSection Ω u y m (4 * θ * h)) ∧
        closure (convexSection Ω u y m (4 * θ * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      y ∈ convexSection Ω u x ℓ (2 * h) →
      convexSection Ω u x ℓ (2 * h) ⊆ convexSection Ω u y m (2 * θ * h) ∧
        convexSection Ω u y m (2 * θ * h) ⊆ convexSection Ω u x ℓ (2 * θ ^ 2 * h) := by
  obtain ⟨C, hC⟩ := exists_convexSection_subset_convexSection μ (E := E)
  refine ⟨1 + C * κ, le_add_of_nonneg_right (by positivity), fun Ω _ u x y ℓ m h lam Lam hh hΩ hu hx
    hℓ hm hSx hSy hlam hκ hlo hhi hy => ?_⟩
  set θ : ℝ := 1 + C * κ
  have hθ : 1 + C * Lam / lam ≤ θ := by
    have hκ' : (Lam : ℝ) ≤ κ * lam := by exact_mod_cast hκ
    have : C * Lam / lam ≤ C * (κ : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hlam), mul_assoc]
      gcongr
    linarith
  have h4 : 2 * (2 * h) = 4 * h := by ring
  have h5 : 2 * (2 * θ * h) = 4 * θ * h := by ring
  have h1 : convexSection Ω u x ℓ (2 * h) ⊆ convexSection Ω u y m (2 * θ * h) :=
    (hC Ω u x ℓ (2 * h) lam Lam hΩ hu hℓ (h4 ▸ hSx.1) (h4 ▸ hSx.2) hlam hlo hhi y hy m hm).trans
      (convexSection_mono_height (by nlinarith))
  refine ⟨h1, (hC Ω u y m (2 * θ * h) lam Lam hΩ hu hm (h5 ▸ hSy.1) (h5 ▸ hSy.2) hlam hlo hhi x
    (h1 (mem_convexSection_iff.2 ⟨hx, by simpa using hh⟩)) ℓ hℓ).trans
      (convexSection_mono_height ?_)⟩
  calc (1 + C * Lam / lam) * (2 * θ * h) ≤ θ * (2 * θ * h) := by gcongr
    _ = 2 * θ ^ 2 * h := by ring

/-- The sections at one point `y`: chords through `y` extend by a fixed proportion, dilations about
`y` by a fixed factor double the height at most, small sections shrink to `y`, and all sections can
be normalized. -/
private theorem exists_forall_convexSection_center (κ : ℝ≥0) :
    ∃ t r : ℝ, 0 < t ∧ 0 < r ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E)
      (m : E →ₗ[ℝ] ℝ) (H : ℝ) (lam Lam : ℝ≥0), 0 < H → IsOpen Ω → ConvexOn ℝ Ω u → y ∈ Ω →
      (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) →
      (Bornology.IsBounded (convexSection Ω u y m H) ∧ closure (convexSection Ω u y m H) ⊆ Ω) →
      0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      (∀ k, 0 < k → k ≤ H → ∀ z ∈ convexSection Ω u y m k,
        y + t • (y - z) ∈ convexSection Ω u y m k) ∧
      (∀ k ≤ H, ∀ z ∈ convexSection Ω u y m (k / 2), z + t • (z - y) ∈ convexSection Ω u y m k) ∧
      (∀ η > 0, ∀ᶠ k in 𝓝[>] 0, convexSection Ω u y m k ⊆ ball y η) ∧
      ∀ k, 0 < k → k ≤ H → ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' convexSection Ω u y m k ∧
        T '' convexSection Ω u y m k ⊆ ball 0 1 := by
  obtain ⟨t, ht, -, hchord⟩ := exists_forall_add_smul_sub_mem_convexSection_two_mul μ (E := E) κ
  obtain ⟨r, hr, hT⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  refine ⟨t, r, ht, hr, fun Ω _ u y m H lam Lam hH hΩ hu hy hm hSy hlam hκ hlo hhi => ?_⟩
  have hyk (k : ℝ) (hk : k ≤ H) := isBounded_convexSection_and_closure_subset_of_le hk hSy
  have hmem (k : ℝ) (hk : 0 < k) : y ∈ convexSection Ω u y m k :=
    mem_convexSection_iff.2 ⟨hy, by simpa using hk⟩
  have hc (k : ℝ) (hk : k ≤ H) : ∀ z ∈ convexSection Ω u y m (k / 2), ∀ w ∈ convexSection Ω u y m k,
      z + t • (z - w) ∈ convexSection Ω u y m k := by
    have h2 : 2 * (k / 2) = k := mul_div_cancel₀ _ two_ne_zero
    have := hchord Ω u y m (k / 2) lam Lam hΩ hu hm (h2.symm ▸ (hyk k hk).1)
      (h2.symm ▸ (hyk k hk).2) hlam hκ hlo hhi
    rwa [h2] at this
  refine ⟨fun k hk hkH => hc k hkH y (hmem _ (half_pos hk)), fun k hk z hz => ?_, fun η hη => ?_,
    fun k hk hkH => ?_⟩
  · have := pos_of_mem_convexSection (hm z (convexSection_subset hz)) hz
    exact hc k hk z hz y (hmem k (by linarith))
  · exact nhdsWithin_le_nhds (eventually_convexSection_subset_ball_of_mongeAmpereMeasure_bounds hΩ
      hu hy hm hH hSy.1 hSy.2 hlam hlo hhi hη)
  · refine hT _ (convex_convexSection hu) (hyk k hkH).1 ?_
    rw [(isOpen_convexSection hΩ (hu.continuousOn hΩ)
      m.continuous_of_finiteDimensional).interior_eq]
    exact ⟨y, hmem k hk⟩

/-- **The stopping section at a point.** At a point `y` of `S(x, ρ h)` where `u` has a second order
expansion with Hessian `A` and `M < ‖A‖`, with `M` above the threshold, there is a section
`S(y, 2 k)` inside `S(x, (ρ + d) h)` whose normalizing map `T` has `k ‖T.linear‖²` comparable with
`M`. -/
private theorem exists_forall_stopping_section (κ : ℝ≥0) :
    ∃ (Θ γ C c r : ℝ), 4 ≤ Θ ∧ 0 ≤ C ∧ 0 < c ∧ 0 < r ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)]
      (u : E → ℝ) (x y : E) (ℓ m : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T₀ : E ≃ᵃ[ℝ] E)
      (A : E →L[ℝ] E) (ρ d M : ℝ), 0 < h → IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω →
      (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) → (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) →
      (Bornology.IsBounded (convexSection Ω u x ℓ (4 * h)) ∧
        closure (convexSection Ω u x ℓ (4 * h)) ⊆ Ω) →
      (Bornology.IsBounded (convexSection Ω u y m (Θ * h)) ∧
        closure (convexSection Ω u y m (Θ * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ball 0 1 ⊆ T₀ '' convexSection Ω u x ℓ h → A.IsPositive →
      ((fun z => u z - u y - m (z - y) - inner ℝ (A (z - y)) (z - y) / 2)
        =o[𝓝 y] fun z => ‖z - y‖ ^ 2) →
      0 ≤ ρ → 0 < d → d ≤ 1 → ρ + d ≤ 2 → y ∈ convexSection Ω u x ℓ (ρ * h) → 0 < M → M < ‖A‖ →
      C * (h * ‖(T₀.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) * d ^ (-γ) ≤ M →
      ∃ (j : ℕ) (T : E ≃ᵃ[ℝ] E),
        convexSection Ω u y m (2 * (h / 2 ^ j)) ⊆ convexSection Ω u x ℓ ((ρ + d) * h) ∧
        ball 0 r ⊆ T '' convexSection Ω u y m (2 * (h / 2 ^ j)) ∧
        T '' convexSection Ω u y m (2 * (h / 2 ^ j)) ⊆ ball 0 1 ∧
        c * M < h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ∧
        h / 2 ^ j * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 ≤ 8 / r ^ 2 * (c * M) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_forall_convexSection_subset_and_subset μ (E := E) κ
  obtain ⟨t, r, ht, hr, hcen⟩ := exists_forall_convexSection_center μ (E := E) κ
  have h1t : 1 < 1 + t := by linarith
  set γ := Real.logb (1 + t) 2
  have hγ : 0 ≤ γ := (Real.logb_pos h1t one_lt_two).le
  have htγ : (1 + t) ^ γ = 2 := Real.rpow_logb (by linarith) h1t.ne' two_pos
  set c := (t * r / (1 + t)) ^ 2 / 64
  have hc : 0 < c := by positivity
  refine ⟨4 * θ, γ, 4 * θ ^ 2 * (2 * θ ^ 2) ^ γ / c, c, r, by linarith, by positivity, hc, hr,
    fun Ω _ u x y ℓ m h lam Lam T₀ A ρ d M hh hΩ hu hx hℓ hm hSx hSy hlam hκ hlo hhi hT₀ hA hexp hρ
    hd hd1 hρd hy hM0 hMA hM => ?_⟩
  have hyΩ : y ∈ Ω := convexSection_subset hy
  obtain ⟨hxy, hyx⟩ := hθ' Ω u x y ℓ m h lam Lam hh hΩ hu hx hℓ hm hSx hSy hlam hκ hlo hhi
    (convexSection_mono_height (by gcongr; linarith) hy)
  have h2h : 2 * h ≤ 4 * θ * h := by nlinarith
  obtain ⟨hdeep, hdil, hshrink, hnorm⟩ := hcen Ω u y m (2 * h) lam Lam (by positivity) hΩ hu hyΩ hm
    (isBounded_convexSection_and_closure_subset_of_le h2h hSy) hlam hκ hlo hhi
  have hnorm' (j : ℕ) := hnorm (2 * h / 2 ^ j) (by positivity)
    (div_le_self (by positivity) (one_le_pow₀ one_le_two))
  have hθ2 : 1 < 2 * θ ^ 2 := by nlinarith
  have hM' : 4 * θ ^ 2 * (2 * θ ^ 2 / d) ^ γ *
      (h * ‖(T₀.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) ≤ c * M := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hM hc.le)
    rw [Real.div_rpow (by positivity) hd.le, Real.rpow_neg hd.le]
    field_simp
  obtain ⟨j, T, hj, hrT, hT1, hlow, hupp⟩ := exists_stopping_height hu hyΩ hh hr hθ ht hγ htγ hd hd1
    hθ2 hnorm' (exists_lt_mul_norm_sq_of_isLittleO hu hh hr hA hexp hshrink ht hdeep hnorm' hM0 hMA)
    ((convexSection_mono_height (by linarith)).trans hxy) hT₀ hM'
  rw [mul_div_assoc] at hrT hT1
  refine ⟨j, T, ?_, hrT, hT1, hlow, hupp⟩
  -- The dilation by `(1 + t) ^ j` maps the section into a multiple of the original one.
  refine convexSection_subset_convexSection_of_add_smul_sub_mem hu hy (by positivity)
    (one_le_pow₀ h1t.le (n := j)) (K := 2 * θ ^ 2 * h) (fun z hz => hyx ?_) ?_
  · rw [← mul_div_assoc] at hz
    exact convexSection_mono_height (by nlinarith) (add_pow_smul_sub_mem_convexSection
      (by positivity) hdil j hz)
  · have : 2 * θ ^ 2 * h / (1 + t) ^ j ≤ d * h := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- If the size `a` of the second derivatives on a section is comparable with `M`, then bounds in
terms of `a` are bounds in terms of `M`. -/
private theorem mul_measure_inter_le {F : Type*} [NormedAddCommGroup F] {S : Set E} {f : E → F}
    {a R : ℝ} {B c c' M : ℝ≥0} (hc' : 0 < c') (hR : 0 ≤ R) (hlow : c * M < a)
    (hupp : a ≤ R * (c * M)) :
    B * ENNReal.ofReal a * μ (S ∩ {z | c' * a ≤ ‖f z‖}) ≤ (B * (R.toNNReal * c) : ℝ≥0) * M *
      μ (S ∩ {z | ((c' * c : ℝ≥0) * M : ℝ≥0∞) < ‖f z‖ₑ}) := by
  gcongr ?_ * μ (_ ∩ ?_)
  · rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hupp).trans_eq ?_) _
    rw [ENNReal.ofReal_mul hR, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
    rfl
  · intro z hz
    have h2 : ((c' * c : ℝ≥0) : ℝ) * M < ‖f z‖ := by
      rw [NNReal.coe_mul, mul_assoc]
      exact (mul_lt_mul_of_pos_left hlow (NNReal.coe_pos.2 hc')).trans_le hz
    rw [mem_ofPred_eq, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) ≤ _).trans_lt h2)).2 h2

/-- At almost every point of `S(x, ρh)` where the Hessian is larger than `M` there is a section that
satisfies the hypothesis of the covering argument. -/
private theorem exists_forall_ae_exists_convexSection (κ : ℝ≥0) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∃ (Θ γ : ℝ) (C B c : ℝ≥0), 4 ≤ Θ ∧ 0 < c ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)]
      (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < h →
      IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω → (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) →
      (∀ z ∈ convexSection Ω u x ℓ (4 * h), ∀ n : E →ₗ[ℝ] ℝ,
        (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
        Bornology.IsBounded (convexSection Ω u z n (Θ * h)) ∧
          closure (convexSection Ω u z n (Θ * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ball 0 1 ⊆ T '' convexSection Ω u x ℓ h →
      ∀ (ρ s : ℝ) (M : ℝ≥0), 1 ≤ ρ → ρ < s → s ≤ 2 → 0 < M →
      C * (h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) * (s - ρ) ^ (-γ) ≤ M →
      ∀ᵐ y ∂μ, y ∈ convexSection Ω u x ℓ (ρ * h) → (M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) y‖ₑ →
        ∃ (m : E →ₗ[ℝ] ℝ) (k : ℝ), (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) ∧ 0 < k ∧ k ≤ h ∧
          convexSection Ω u y m (k / q) ⊆ convexSection Ω u x ℓ (s * h) ∧
          ∫⁻ z in convexSection Ω u y m k, ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≤ B * M *
            μ (convexSection Ω u y m (k / q) ∩ {z | (c * M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) z‖ₑ}) := by
  obtain ⟨Θ, γ, C, c, r, hΘ, hC, hc, hr, hstop⟩ := exists_forall_stopping_section μ (E := E) κ
  obtain ⟨B, c', hc', hB⟩ := exists_forall_lintegral_enorm_hessian_le_and_totalVariationOn_le μ κ hr
    (K := 2 * q) (le_mul_of_one_le_right zero_le hq)
  lift C to ℝ≥0 using hC
  lift c to ℝ≥0 using hc.le
  lift c' to ℝ≥0 using hc'.le
  rw [NNReal.coe_pos] at hc hc'
  refine ⟨Θ, γ, C, B * ((8 / r ^ 2).toNNReal * c), c' * c, hΘ, mul_pos hc' hc, fun Ω _ u x ℓ h lam
    Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi hT ρ s M hρ hρs hs hM0 hM => ?_⟩
  have hopen (y : E) (m : E →ₗ[ℝ] ℝ) (a : ℝ) : IsOpen (convexSection Ω u y m a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) m.continuous_of_finiteDimensional
  have hd := differentiableOn_of_forall_isBounded_convexSection hΩ hu (hopen x ℓ (4 * h))
    convexSection_subset (by positivity : 0 < Θ * h) hloc hlam hlo hhi
  have hSx := isBounded_convexSection_and_closure_subset_of_le (h := 4 * h) (by gcongr)
    (hloc x (mem_convexSection_iff.2 ⟨hx, by simpa using hh⟩) ℓ hℓ)
  filter_upwards [ae_isPositive_fderiv_gradient_and_le_det hΩ hu (hopen x ℓ (4 * h))
    convexSection_subset hd hlo] with y hy hyρ hyM
  have hy4 : y ∈ convexSection Ω u x ℓ (4 * h) :=
    convexSection_mono_height (by gcongr; linarith) hyρ
  obtain ⟨hA, -, -, hexp⟩ := hy hy4
  set m := (fderiv ℝ u y).toLinearMap
  have hm : ∀ w ∈ Ω, u y + (m w - m y) ≤ u w := fun w hw => by
    rw [← map_sub]
    exact hu.add_le_of_hasFDerivWithinAt (convexSection_subset hyρ) hw
      (hd.differentiableAt ((hopen _ _ _).mem_nhds hy4)).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨j, T', hsub, hrT, hT1, hlow, hupp⟩ := hstop Ω u x y ℓ m h lam Lam T (fderiv ℝ (∇ u) y) ρ
    (s - ρ) M hh hΩ hu hx hℓ hm hSx (hloc y hy4 _ hm) hlam hκ hlo hhi hT hA
    (by simpa [m] using hexp) (by linarith) (by linarith) (by linarith) (by linarith) hyρ
    (by exact_mod_cast hM0) (by simpa [enorm, ← NNReal.coe_lt_coe] using hyM) hM
  have hk : 0 < h / 2 ^ j := by positivity
  have hkh : h / 2 ^ j ≤ h := div_le_self hh.le (one_le_pow₀ one_le_two)
  rw [add_sub_cancel] at hsub
  set k := h / 2 ^ j
  have h2k := isBounded_convexSection_and_closure_subset_of_le (show 2 * k ≤ Θ * h by nlinarith)
    (hloc y hy4 _ hm)
  have hest := (hB Ω u y m k lam Lam T' ⟨_, hopen y m k⟩ hk hΩ hu (convexSection_subset hyρ) hm
    h2k.1 h2k.2 hlam hκ hlo hhi (hd.mono (hsub.trans (convexSection_mono_height (by nlinarith))))
    hrT hT1 rfl _ rfl).1
  rw [NNReal.coe_mul, NNReal.coe_ofNat, mul_div_mul_left k (q : ℝ) two_ne_zero] at hest
  have hqk : k / q ≤ 2 * k := (div_le_self hk.le (by exact_mod_cast hq)).trans (by linarith)
  exact ⟨m, k, hm, hk, hkh, (convexSection_mono_height hqk).trans hsub,
    hest.trans (mul_measure_inter_le μ hc' (by positivity) hlow hupp)⟩

/-- **Level-set estimate for the Hessian.** For every `κ` there are constants `Θ ≥ 4`, `γ`, `C`, `B`
and `c > 0`, depending only on `E`, `μ` and `κ`, with the following property. Let `u` be convex on
an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤`
off `Ω`, where `0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope of `u` at `x ∈ Ω` and `h > 0`,
and suppose that every section of height `Θ h` centred at a point of `S(x, 4h)`, with any supporting
slope, is bounded with closure inside `Ω`. Let the affine equivalence `T` satisfy
`B(0, 1) ⊆ T '' S(x, h)`. If `1 ≤ ρ < s ≤ 2` and `M > 0` satisfies
`C (h ‖T.linear‖²) (s - ρ) ^ (-γ) ≤ M`, then the integral of `‖D(∇ u)‖` over the part of `S(x, ρ h)`
where it exceeds `M` is at most `B M` times the measure of the part of `S(x, s h)` where `‖D(∇ u)‖`
exceeds `c M`. -/
theorem exists_forall_setLIntegral_hessian_lt_le (κ : ℝ≥0) :
    ∃ (Θ γ : ℝ) (C B c : ℝ≥0), 4 ≤ Θ ∧ 0 < c ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)]
      (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < h →
      IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω → (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) →
      (∀ z ∈ convexSection Ω u x ℓ (4 * h), ∀ n : E →ₗ[ℝ] ℝ,
        (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
        Bornology.IsBounded (convexSection Ω u z n (Θ * h)) ∧
          closure (convexSection Ω u z n (Θ * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ball 0 1 ⊆ T '' convexSection Ω u x ℓ h →
      ∀ (ρ s : ℝ) (M : ℝ≥0), 1 ≤ ρ → ρ < s → s ≤ 2 → 0 < M →
      C * (h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) * (s - ρ) ^ (-γ) ≤ M →
      ∫⁻ z in convexSection Ω u x ℓ (ρ * h) ∩ {z | (M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) z‖ₑ},
          ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≤ B * M *
        μ (convexSection Ω u x ℓ (s * h) ∩ {z | (c * M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) z‖ₑ}) := by
  obtain ⟨q, hq, hcover⟩ := exists_forall_measure_le_mul_of_forall_convexSection μ (E := E) κ
  obtain ⟨Θ, γ, C, B, c, hΘ, hc, hpt⟩ := exists_forall_ae_exists_convexSection μ (E := E) κ hq
  refine ⟨Θ, γ, C, B, c, hΘ, hc, fun Ω _ u x ℓ h lam Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi hT
    ρ s M hρ hρs hs hM0 hM => ?_⟩
  have hpt' := hpt Ω u x ℓ h lam Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi hT ρ s M hρ hρs hs hM0 hM
  have hopen (y : E) (m : E →ₗ[ℝ] ℝ) (a : ℝ) : IsOpen (convexSection Ω u y m a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) m.continuous_of_finiteDimensional
  have hw : Measurable fun z => ‖fderiv ℝ (∇ u) z‖ₑ := (measurable_fderiv ℝ (∇ u)).eNorm
  set P := convexSection Ω u x ℓ (ρ * h) ∩ {z | (M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) z‖ₑ}
  set N := {z | (c * M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) z‖ₑ}
  set ν := μ.withDensity fun z => ‖fderiv ℝ (∇ u) z‖ₑ
  have hPm : MeasurableSet P :=
    (hopen _ _ _).measurableSet.inter (measurableSet_lt measurable_const hw)
  -- The points of `P` without a section as above form a null set `Gᶜ`.
  set G := {y | y ∈ convexSection Ω u x ℓ (ρ * h) → (M : ℝ≥0∞) < ‖fderiv ℝ (∇ u) y‖ₑ →
    ∃ (m : E →ₗ[ℝ] ℝ) (k : ℝ), (∀ w ∈ Ω, u y + (m w - m y) ≤ u w) ∧ 0 < k ∧ k ≤ h ∧
      convexSection Ω u y m (k / q) ⊆ convexSection Ω u x ℓ (s * h) ∧
      ∫⁻ z in convexSection Ω u y m k, ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≤
        B * M * μ (convexSection Ω u y m (k / q) ∩ N)}
  have hPG : ν P ≤ ν (P ∩ G) := measure_mono_ae ((withDensity_absolutelyContinuous μ _).ae_le
    (hpt'.mono fun y hy hyP => ⟨hyP, hy⟩))
  have hmain : ν (P ∩ G) ≤ B * M * μ.restrict N (convexSection Ω u x ℓ (s * h)) := by
    refine hcover Ω u h lam Lam (P ∩ G) _ ν _ _ hΩ hu convexSection_subset (fun z hz n hn =>
      isBounded_convexSection_and_closure_subset_of_le (by nlinarith) (hloc z
        (convexSection_mono_height (by nlinarith) hz) n hn)) hlam hκ hlo hhi
      (fun y hy => convexSection_mono_height (by gcongr) hy.1.1) fun y hy => ?_
    obtain ⟨m, k, hm, hk, hkh, hks, hint⟩ := hy.2 hy.1.1 hy.1.2
    refine ⟨m, k, hm, hk, hkh, hks, ?_⟩
    rwa [withDensity_apply _ (hopen _ _ _).measurableSet,
      Measure.restrict_apply (hopen _ _ _).measurableSet]
  rw [← withDensity_apply _ hPm]
  refine hPG.trans (hmain.trans_eq ?_)
  rw [Measure.restrict_apply (hopen _ _ _).measurableSet]

/-- The integral of the Hessian over `S(x, 2h)` is at most a multiple of `h ‖T.linear‖² μ(S(x, h))`,
where `T` maps `S(x, h)` onto a set containing the unit ball. -/
private theorem exists_forall_lintegral_convexSection_two_mul_le (κ : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)]
      (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < h →
      IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω → (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) →
      (∀ z ∈ convexSection Ω u x ℓ (4 * h), ∀ n : E →ₗ[ℝ] ℝ,
        (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
        Bornology.IsBounded (convexSection Ω u z n (4 * h)) ∧
          closure (convexSection Ω u z n (4 * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ball 0 1 ⊆ T '' convexSection Ω u x ℓ h →
      ∫⁻ z in convexSection Ω u x ℓ (2 * h), ‖fderiv ℝ (∇ u) z‖ₑ ∂μ ≤
        B * ENNReal.ofReal (h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) *
          μ (convexSection Ω u x ℓ h) := by
  obtain ⟨r, hr, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  obtain ⟨B, c, -, hB⟩ := exists_forall_lintegral_enorm_hessian_le_and_totalVariationOn_le μ κ hr
    (K := 4) (by norm_num)
  refine ⟨B * 8, fun Ω _ u x ℓ h lam Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi hT => ?_⟩
  have hopen (a : ℝ) : IsOpen (convexSection Ω u x ℓ a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  have hx4 : x ∈ convexSection Ω u x ℓ (4 * h) :=
    mem_convexSection_iff.2 ⟨hx, by simpa using hh⟩
  have hd := differentiableOn_of_forall_isBounded_convexSection hΩ hu (hopen (4 * h))
    convexSection_subset (by positivity) hloc hlam hlo hhi
  have hS := hloc x hx4 ℓ hℓ
  have h4 : 4 * h = 2 * (2 * h) := by ring
  obtain ⟨T', hrT', hT1'⟩ := hnorm _ (convex_convexSection hu) hS.1
    ((hopen (4 * h)).interior_eq.symm ▸ ⟨x, hx4⟩)
  rw [h4] at hS hd hrT' hT1'
  have hest := (hB Ω u x ℓ (2 * h) lam Lam T' ⟨_, hopen (2 * h)⟩ (by positivity) hΩ hu hx hℓ hS.1
    hS.2 hlam hκ hlo hhi hd hrT' hT1' rfl _ rfl).1
  set L := (T.linear.toContinuousLinearEquiv : E →L[ℝ] E)
  set L' := (T'.linear.toContinuousLinearEquiv : E →L[ℝ] E)
  have hL : ‖L'‖ ≤ 2 * ‖L‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
    have := AffineEquiv.mul_norm_linear_apply_le_of_forall_add_smul_sub_mem (x := x) one_pos
      zero_le_one hT hT1' (fun z hz => by
        rw [one_smul, add_sub_cancel]
        exact convexSection_mono_height (by linarith) hz) w
    rw [one_mul, one_mul, mul_one] at this
    exact this.trans (by rw [mul_assoc]; gcongr; exact L.le_opNorm w)
  refine hest.trans ?_
  have ha : ENNReal.ofReal (2 * h * ‖L'‖ ^ 2) ≤ 8 * ENNReal.ofReal (h * ‖L‖ ^ 2) := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * h * ‖L'‖ ^ 2 ≤ 2 * h * (2 * ‖L‖) ^ 2 := by gcongr
      _ = 8 * (h * ‖L‖ ^ 2) := by ring
  have hsub : convexSection Ω u x ℓ (2 * (2 * h) / (4 : ℝ≥0)) ⊆ convexSection Ω u x ℓ h :=
    convexSection_mono_height (by rw [NNReal.coe_ofNat]; linarith)
  calc B * ENNReal.ofReal (2 * h * ‖L'‖ ^ 2) * μ _
      ≤ B * (8 * ENNReal.ofReal (h * ‖L‖ ^ 2)) * μ (convexSection Ω u x ℓ h) := by
        gcongr
        exact inter_subset_left.trans hsub
    _ = _ := by push_cast; ring

/-- **The interior `W^{2,1+ε}` estimate on sections** (De Philippis–Figalli–Savin). For every `κ`
there are constants `Θ ≥ 4`, `ε > 0` and `K`, depending only on `E`, `μ` and `κ`, with the following
property. Let `u` be convex on an open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère
measure of `u` extended by `⊤` off `Ω`, where `0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope
of `u` at `x ∈ Ω` and `h > 0`, and suppose that every section of height `Θ h` centred at a point of
`S(x, 4h)`, with any supporting slope, is bounded with closure inside `Ω`. Let the affine
equivalence `T` satisfy `B(0, 1) ⊆ T '' S(x, h)`. Then the pointwise derivative `D(∇ u)` of the
gradient is its weak derivative on `S(x, h)`, and
`∫_{S(x, h)} ‖D(∇ u)‖ ^ (1 + ε) dμ ≤ K (h ‖T.linear‖²) ^ (1 + ε) μ(S(x, h))`. -/
theorem exists_forall_lintegral_hessian_rpow_le (κ : ℝ≥0) :
    ∃ (Θ ε : ℝ) (K : ℝ≥0), 4 ≤ Θ ∧ 0 < ε ∧ ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)]
      (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ) (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E), 0 < h →
      IsOpen Ω → ConvexOn ℝ Ω u → x ∈ Ω → (∀ w ∈ Ω, u x + (ℓ w - ℓ x) ≤ u w) →
      (∀ z ∈ convexSection Ω u x ℓ (4 * h), ∀ n : E →ₗ[ℝ] ℝ,
        (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
        Bornology.IsBounded (convexSection Ω u z n (Θ * h)) ∧
          closure (convexSection Ω u z n (Θ * h)) ⊆ Ω) → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      ball 0 1 ⊆ T '' convexSection Ω u x ℓ h →
      (∀ W : Opens E, (W : Set E) = convexSection Ω u x ℓ h →
        HasWeakFDerivOn μ W (∇ u) (fderiv ℝ (∇ u))) ∧
      ∫⁻ z in convexSection Ω u x ℓ h, ‖fderiv ℝ (∇ u) z‖ₑ ^ (1 + ε) ∂μ ≤ K *
        ENNReal.ofReal (h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) ^ (1 + ε) *
          μ (convexSection Ω u x ℓ h) := by
  obtain ⟨B, hB⟩ := exists_forall_lintegral_convexSection_two_mul_le μ (E := E) κ
  obtain ⟨Θ, γ, C, A, c, hΘ, hc, hlevel⟩ := exists_forall_setLIntegral_hessian_lt_le μ (E := E) κ
  obtain ⟨ε, hε, K, hK⟩ := exists_lintegral_rpow_le_of_setLIntegral_lt_le_mul_measure_lt
    (A := A) (c := c) ENNReal.coe_ne_top (ENNReal.coe_ne_zero.2 hc.ne') γ
  refine ⟨Θ, ε, K * C ^ ε * B, hΘ, hε, fun Ω _ u x ℓ h lam Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi
    hT => ?_⟩
  refine ⟨fun W hW => hasWeakFDerivOn_gradient_of_mongeAmpereMeasure_bounds hΩ hu
    (hW ▸ convexSection_subset) (by positivity : 0 < Θ * h) (fun z hz => hloc z
      (convexSection_mono_height (by linarith) (hW.subset hz))) hlam hlo hhi, ?_⟩
  have hopen (a : ℝ) : IsOpen (convexSection Ω u x ℓ a) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  have hw : Measurable fun z => ‖fderiv ℝ (∇ u) z‖ₑ := (measurable_fderiv ℝ (∇ u)).eNorm
  have hint := hB Ω u x ℓ h lam Lam T hh hΩ hu hx hℓ (fun z hz n hn =>
    isBounded_convexSection_and_closure_subset_of_le (by gcongr) (hloc z hz n hn)) hlam hκ hlo hhi
    hT
  have hSb := (hloc x (mem_convexSection_iff.2 ⟨hx, by simpa using hh⟩) ℓ hℓ).1.subset
    (convexSection_mono_height (by nlinarith : h ≤ Θ * h))
  set a₀ := h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2
  have key := hK (m := fun ρ => μ.restrict (convexSection Ω u x ℓ (ρ * h)))
    (w := fun z => ‖fderiv ℝ (∇ u) z‖ₑ) (r₀ := 1) (r₁ := 2) (a := C * ENNReal.ofReal a₀) one_lt_two
    (fun ρ hρ => Measure.restrict_mono_set μ (convexSection_mono_height (by
      have := hρ.2; gcongr))) hw.aemeasurable
    (hint.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      hSb.measure_lt_top)).ne ?_
  · rw [one_mul] at key
    refine key.trans ((mul_le_mul_right hint _).trans_eq ?_)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, ENNReal.ofReal_one, mul_one,
      ENNReal.mul_rpow_of_nonneg _ _ hε.le, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hε.le,
      ENNReal.rpow_one, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hε.le]
    ring
  · intro ρ s hρ hρs hs t ht hat
    have := hlevel Ω u x ℓ h lam Lam T hh hΩ hu hx hℓ hloc hlam hκ hlo hhi hT ρ s t hρ hρs hs ht ?_
    · rwa [Measure.restrict_restrict (measurableSet_lt measurable_const hw), inter_comm,
        Measure.restrict_apply' (hopen _).measurableSet,
        inter_comm _ (convexSection Ω u x ℓ (s * h))]
    · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal] at hat
      exact (ENNReal.ofReal_le_ofReal_iff t.coe_nonneg).1 hat

end TauCeti
