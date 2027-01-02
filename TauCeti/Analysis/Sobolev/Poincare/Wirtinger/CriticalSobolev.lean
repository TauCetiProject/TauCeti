/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Dilation
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.LpSeminorm.PosPart
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Median

/-!
# The Sobolev–Poincaré inequality at the critical exponent

Let `E` be a finite-dimensional real inner product space of dimension `n`, with an additive Haar
measure `μ`, and let `1 ≤ p < n`, with Sobolev conjugate `p⋆`, `1/p⋆ + 1/n = 1/p`. This file proves
the **Sobolev–Poincaré inequality**: on a bounded convex open set `Ω`, every `u ∈ W^{1,p}(Ω)`
satisfies

`‖u - ⨍_Ω u‖_{L^{p⋆}(Ω)} ≤ 32 p⋆ μ(B(0, 1)) ^ (1 - 1/n) (diam Ω) ^ n / μ(Ω) · ‖∇u‖_{Lᵖ(Ω)}`,

and on a ball `B ⊆ Ω` of any radius,

`‖u - ⨍_B u‖_{L^{p⋆}(B)} ≤ 2 ^ (n + 5) p⋆ / μ(B(0, 1)) ^ (1/n) · ‖∇u‖_{Lᵖ(B)}`.

Unlike the Poincaré–Wirtinger inequality in `Lᵖ`
(`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex`), whose constant grows linearly with the
diameter, these bounds are invariant under dilations: `p⋆` is the one exponent at which both sides
scale alike. That is what makes them usable at every scale at once, for instance to turn
Caccioppoli's inequality into a reverse Hölder inequality for the gradient of a weak solution, the
input of Gehring's lemma in Meyers' higher integrability theorem.

Conversely, for `1 ≤ p ≤ ∞` and `0 < q ≤ ∞`, an inequality `‖u - ⨍_B u‖_{L^q(B)} ≤ C ‖∇u‖_{Lᵖ(B)}`
holding with one constant for all `u ∈ W^{1,p}(E)` and all balls `B` centred at the origin forces
`1/q + 1/n = 1/p`: dilating `u` multiplies the two sides by different powers of the dilation factor
unless `q = p⋆`. So for `1 ≤ p < n` the inequality is uniform over balls exactly at `q = p⋆`.

The same conclusion holds when `u` ranges over `W^{1,p}(B)` on each ball:
if, for some `q ≠ 0` and a finite constant `C`, the inequality holds for every `u ∈ W^{1,p}(B)` on
every ball `B` about the origin, then `1/q + 1/n = 1/p`
(`TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_ball_eLpNorm_value_sub_setAverage_le`): on
`B(0, R)` the linear function `x ↦ ⟪e, x⟫` has left side `R ^ (1 + n/q)` and right side
`R ^ (n/p)` times their values on the unit ball. So for finite `q ≠ 0` such a uniform inequality on
all balls holds exactly when `p < n` and `q = p⋆`
(`TauCeti.W1p.exists_forall_ball_eLpNorm_value_sub_setAverage_le_iff`).

The subcritical range `1/p - 1/q < 1/n`, which also covers `p ≥ n`, is treated by Riesz potentials
in `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_measure_rpow_of_convex`. Its constant blows up
as `q` approaches `p⋆`, so it does not give the critical inequality proved here.

## The proof

The weak-type Poincaré inequality for functions of bounded variation
(`TauCeti.setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_totalVariationOn_of_convex`)
bounds `∫_A |v - ⨍_S v|` by `C μ(A)^{1/n} |Dv|(Ω)` for every `A ⊆ Ω`. Maz'ya's truncation method
upgrades it to the strong `L^{n/(n-1)}` bound for `p = 1`. Choose a median `m` of `u`
(`TauCeti.exists_measure_univ_le_two_mul_measure_setOf_le_and_ge`), so that `{u ≤ m}` has at
least half the measure of `Ω`. The slab truncations `min ((u - m - 2^k)⁺, 2^k)`, `k ∈ ℤ`, vanish
there, and their gradients live on the disjoint strips `{2^k < u - m ≤ 2^{k+1}}`. The weak
inequality for each of them, summed over `k`, bounds `‖(u - m)⁺‖_{L^{n/(n-1)}}`, and likewise for
`(m - u)⁺`.

For `1 < p < n` the `p = 1` bound is applied to the power `((u - m)⁺)^γ`, `γ = p⋆ (n - 1)/n`,
truncated at a height `K` to keep it Lipschitz, and Hölder's inequality returns the factor
`‖(u - m)⁺‖_{L^{p⋆}}^{γ - 1} ‖∇u‖_{Lᵖ}`. Cancelling it and letting `K → ∞` gives the bound for the
median, and replacing the median by the mean costs a factor `2`
(`TauCeti.eLpNorm_sub_setAverage_le`).

## Main declarations

* `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex`: the inequality on a
  bounded convex domain.
* `TauCeti.W1p.eLpNorm_value_le_of_convex`: the resulting Sobolev inequality for `u` itself, without
  subtraction of the mean.
* `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset`: the
  scale-invariant inequality on a ball inside the domain.
* `TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le`: an
  inequality uniform over the balls about the origin holds only at the critical exponent.
* `TauCeti.W1p.exists_forall_eLpNorm_value_sub_setAverage_le_iff`: for `1 ≤ p < n`, the inequality
  is uniform over all balls if and only if `q = p⋆`.
* `TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_ball_eLpNorm_value_sub_setAverage_le`: the
  same for an inequality over `W^{1,p}(B)` on each ball `B`, for every `1 ≤ p ≤ ∞`.
* `TauCeti.W1p.exists_forall_ball_eLpNorm_value_sub_setAverage_le_iff`: for finite `q`, the
  inequality over `W^{1,p}(B)` holds uniformly on all balls exactly at the exponent `p⋆`.
* `LipschitzOnWith.setLIntegral_enorm_sub_setAverage_ball_rpow_le`: the scale-invariant inequality
  on a ball, in lower-integral form, for a Lipschitz function on the ball.
* `ContDiffOn.setLIntegral_enorm_sub_setAverage_ball_rpow_le`: the `C¹` corollary on a closed ball.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §4.5.2 (Poincaré's inequality on balls).
* L. C. Evans, *Partial Differential Equations*, 2nd edition, §5.6.1 (the scaling argument that
  singles out the exponent `p⋆`).
* V. G. Maz'ya, *Sobolev Spaces*, Springer (1985), for the truncation method.
* P. Hajłasz, P. Koskela, *Sobolev met Poincaré*, Mem. Amer. Math. Soc. **145** (2000), no. 688,
  for the passage from weak-type to strong-type inequalities by truncation.
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set E}

/-! ### The case `p = 1`: Maz'ya's truncation -/

/-- **The weak inequality for one truncation.** If `u ≤ m` almost everywhere on `S ⊆ Ω` and
`t > 0`, then `t μ(A) ≤ C μ(A)^{1/n} ∫_{m + t < u ≤ m + 2t} |∇u|` for `A = Ω ∩ {u ≥ m + 2t}`, with
`C` the constant of the weak-type Poincaré inequality relative to `S`. -/
private theorem ofReal_mul_measure_le_of_convex (hp : p ≠ ∞) (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (hS : S ⊆ Omega) (hS0 : mu S ≠ 0)
    (u : W1p mu Omega p) {m : ℝ} (huS : ∀ᵐ x ∂mu.restrict S, W1p.value u x ≤ m) {t : ℝ}
    (ht : 0 < t) :
    ENNReal.ofReal t * mu ((Omega : Set E) ∩ {x | m + 2 * t ≤ W1p.value u x}) ≤
      ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S) *
        mu ((Omega : Set E) ∩ {x | m + 2 * t ≤ W1p.value u x}) ^ (finrank ℝ E : ℝ)⁻¹ *
        ∫⁻ x in Omega, {x | m + t < W1p.value u x ∧ W1p.value u x ≤ m + 2 * t}.indicator
          (fun x => ‖W1p.gradient u x‖ₑ) x ∂mu := by
  -- The slab truncation `v = min ((u - m - t)⁺, t)` vanishes on `S`, equals `t` on `A`, and has
  -- weak gradient `∇u` on the strip `{m + t < u ≤ m + 2t}` and `0` elsewhere.
  set v : E → ℝ := fun x =>
    max (W1p.value u x - (m + t)) 0 - max (W1p.value u x - (m + 2 * t)) 0 with hv_def
  have hv : HasWeakFDerivOn mu Omega v fun x =>
      innerSL ℝ ({x | m + t < W1p.value u x}.indicator (⇑(W1p.gradient u)) x) -
        innerSL ℝ ({x | m + 2 * t < W1p.value u x}.indicator (⇑(W1p.gradient u)) x) :=
    (W1p.hasWeakFDerivOn_posPartAbove hp (m + t) u).sub
      (W1p.hasWeakFDerivOn_posPartAbove hp (m + 2 * t) u)
  set A : Set E := (Omega : Set E) ∩ {x | m + 2 * t ≤ W1p.value u x}
  have hmeas : Measurable (W1p.value u : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hAm : MeasurableSet A :=
    Omega.isOpen.measurableSet.inter (measurableSet_le measurable_const hmeas)
  have hw := setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_totalVariationOn_of_convex
    hconv hb hv.locallyIntegrableOn hS hS0 (inter_subset_left : A ⊆ Omega)
  -- `v` vanishes on `S`, so its mean there is `0`.
  have havg : ⨍ y in S, v y ∂mu = 0 := by
    have : v =ᵐ[mu.restrict S] 0 := by
      filter_upwards [huS] with x hx
      simp only [hv_def, Pi.zero_apply]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
    rw [average_congr this]
    simp
  -- `v = t` on `A`.
  have hlhs : ∫⁻ x in A, ‖v x - 0‖ₑ ∂mu = ENNReal.ofReal t * mu A := by
    rw [setLIntegral_congr_fun hAm (g := fun _ => ENNReal.ofReal t) fun x hx => ?_,
      setLIntegral_const, mul_comm]
    have hx' : m + 2 * t ≤ W1p.value u x := hx.2
    simp only [hv_def, sub_zero]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), Real.eNorm_eq_ofReal (by linarith)]
    ring_nf
  -- The variation of `v` is the `L¹` norm of `∇u` on the strip.
  have htv : totalVariationOn mu Omega v = ∫⁻ x in Omega,
      {x | m + t < W1p.value u x ∧ W1p.value u x ≤ m + 2 * t}.indicator
        (fun x => ‖W1p.gradient u x‖ₑ) x ∂mu := by
    rw [hv.totalVariationOn_eq_setLIntegral_enorm]
    refine lintegral_congr fun x => ?_
    rw [← map_sub, ← ofReal_norm, innerSL_apply_norm, ofReal_norm]
    by_cases h1 : m + t < W1p.value u x <;> by_cases h2 : m + 2 * t < W1p.value u x <;>
      simp [Set.indicator, h1, h2]
    linarith
  rwa [havg, hlhs, htv] at hw

/-- **The Sobolev–Poincaré inequality for `p = 1`, above a level.** Let `Ω` be a bounded convex
open set of dimension `n ≥ 2` and let `u ≤ m` almost everywhere on a subset `S ⊆ Ω` of positive
measure. Then `∫_Ω ((u - m)⁺)^{n/(n-1)} ≤ (4 C ‖∇u‖_{L¹(Ω)})^{n/(n-1)}`, with `C` the constant of
the weak-type Poincaré inequality relative to `S`. -/
private theorem lintegral_ofReal_max_sub_rpow_le_of_convex (hp : p ≠ ∞) (hn : 2 ≤ finrank ℝ E)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ Omega) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (huS : ∀ᵐ x ∂mu.restrict S, W1p.value u x ≤ m) :
    ∫⁻ x in Omega, ENNReal.ofReal (max (W1p.value u x - m) 0) ^ (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹ ∂mu ≤
      (4 * ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S) *
        ∫⁻ x in Omega, ‖W1p.gradient u x‖ₑ ∂mu) ^ (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹ := by
  -- Maz'ya's truncation: the weak inequality at the dyadic heights `t = 2^k`, `k ∈ ℤ`, bounds
  -- `2^{ks} μ{u ≥ m + 2^{k+1}}` by the `s`-th power of the `L¹` norm of `∇u` on the `k`-th strip,
  -- `s = n/(n-1)`. The strips are disjoint, and `s ≥ 1` bounds the sum of the `s`-th powers by
  -- the `s`-th power of the sum.
  set n := finrank ℝ E
  set s : ℝ := (1 - (n : ℝ)⁻¹)⁻¹
  set C := ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (n : ℝ)⁻¹) *
    diam (Omega : Set E) ^ n / mu.real S)
  set T := ∫⁻ x in Omega, ‖W1p.gradient u x‖ₑ ∂mu
  set D : ℤ → ℝ≥0∞ := fun k => ∫⁻ x in Omega,
    {x | m + (2 : ℝ) ^ k < W1p.value u x ∧ W1p.value u x ≤ m + 2 * (2 : ℝ) ^ k}.indicator
      (fun x => ‖W1p.gradient u x‖ₑ) x ∂mu
  have hninv0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hninv1 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
  have hs0 : 0 < s := inv_pos.2 (sub_pos.2 hninv1)
  have hs1 : 1 ≤ s := one_le_inv₀ (sub_pos.2 hninv1) |>.2 (sub_le_self _ hninv0)
  have hmeas : Measurable (W1p.value u : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  have hDT : ∀ k, D k ≤ T := fun k => lintegral_mono fun x => indicator_le_self _ _ x
  -- The strips `{m + 2^k < u ≤ m + 2^{k+1}}` are pairwise disjoint, so the integrals `D k` of
  -- `|∇u|` over them, the measures of the strips for the density `|∇u|` on `Ω`, add up to `≤ T`.
  have hDsum : ∑' k, D k ≤ T := by
    set strip : ℤ → Set E := fun k =>
      {x | m + (2 : ℝ) ^ k < W1p.value u x ∧ W1p.value u x ≤ m + 2 * (2 : ℝ) ^ k}
    have hstrip : ∀ k, MeasurableSet (strip k) := fun k =>
      (measurableSet_lt measurable_const hmeas).inter (measurableSet_le hmeas measurable_const)
    have hdisj : Pairwise (Function.onFun Disjoint strip) := by
      intro j k hjk
      refine disjoint_left.2 fun x (hj : x ∈ strip j) (hk : x ∈ strip k) => hjk ?_
      have h₁ : (2 : ℝ) ^ j < 2 ^ (k + 1) := by
        rw [zpow_add_one₀ two_ne_zero]
        linarith [hj.1, hk.2]
      have h₂ : (2 : ℝ) ^ k < 2 ^ (j + 1) := by
        rw [zpow_add_one₀ two_ne_zero]
        linarith [hk.1, hj.2]
      rw [zpow_lt_zpow_iff_right₀ one_lt_two] at h₁ h₂
      omega
    set ν := (mu.restrict Omega).withDensity fun x => ‖W1p.gradient u x‖ₑ
    calc ∑' k, D k = ∑' k, ν (strip k) := tsum_congr fun k => by
          rw [withDensity_apply _ (hstrip k)]
          exact lintegral_indicator (hstrip k) _
      _ ≤ ν (⋃ k, strip k) := tsum_meas_le_meas_iUnion_of_disjoint ν hstrip hdisj
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = T := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- The weak inequality at the height `2^k`, raised to the power `s`.
  have hlevel : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) ^ s *
      mu ((Omega : Set E) ∩ {x | m + 2 * (2 : ℝ) ^ k ≤ W1p.value u x}) ≤ (C * D k) ^ s :=
    fun k => ENNReal.rpow_mul_le_rpow_of_mul_le_mul_rpow hninv1
      (ne_top_of_le_ne_top hb.measure_lt_top.ne (measure_mono inter_subset_left))
      ((ofReal_mul_measure_le_of_convex hp hconv hb hS hS0 u huS (zpow_pos two_pos k)).trans_eq
        (mul_right_comm _ _ _))
  -- Since `s ≥ 1` and `D k ≤ T`, `(C D_k)^s ≤ C D_k (C T)^{s - 1}`.
  have hpow : ∀ k : ℤ, (C * D k) ^ s ≤ C * D k * (C * T) ^ (s - 1) := fun k => by
    calc (C * D k) ^ s = (C * D k) ^ ((1 : ℝ) + (s - 1)) := by rw [add_sub_cancel]
      _ = C * D k * (C * D k) ^ (s - 1) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.2 hs1), ENNReal.rpow_one]
      _ ≤ C * D k * (C * T) ^ (s - 1) := by
          gcongr
          exact hDT k
  calc _ ≤ _ := setLIntegral_ofReal_max_sub_rpow_le_tsum Omega.isOpen.measurableSet hmeas m hs0
    _ ≤ ∑' k : ℤ, 4 ^ s * (C * D k * (C * T) ^ (s - 1)) :=
        tsum_le_tsum fun k => by gcongr 4 ^ s * ?_; exact (hlevel k).trans (hpow k)
    _ = 4 ^ s * (C * T) ^ (s - 1) * C * ∑' k, D k := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext k
        ring
    _ ≤ 4 ^ s * (C * T) ^ (s - 1) * C * T := by
        gcongr
    _ = 4 ^ s * (C * T) ^ ((s - 1) + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hs1) zero_le_one, ENNReal.rpow_one]
        ring
    _ = (4 * C * T) ^ s := by
        rw [sub_add_cancel, mul_assoc, ENNReal.mul_rpow_of_nonneg 4 (C * T) hs0.le]

/-! ### The case `1 < p`: powers of the positive part -/

/-- **The `p = 1` estimate for a power of the truncated positive part.** Let `γ > 1` and `K > 0`,
let `u ≤ m` almost everywhere on `S ⊆ Ω` of positive measure, and let `W = min ((u - m)⁺, K)`.
Then, with `s = n/(n-1)` and `C` the constant of the weak-type Poincaré inequality relative to `S`,

`∫_Ω W^{γ s} ≤ (4C γ ∫_Ω W^{γ - 1} |∇u|)^s`. -/
private theorem lintegral_ofReal_min_rpow_le_of_convex (hp : p ≠ ∞) (hn : 2 ≤ finrank ℝ E)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ Omega) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (huS : ∀ᵐ x ∂mu.restrict S, W1p.value u x ≤ m) {γ : ℝ} (hγ : 1 < γ) {K : ℝ} (hK : 0 < K) :
    ∫⁻ x in Omega, ENNReal.ofReal (min (max (W1p.value u x - m) 0) K) ^
        (γ * (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹) ∂mu ≤
      (4 * ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S) *
        (ENNReal.ofReal γ * ∫⁻ x in Omega, ENNReal.ofReal (min (max (W1p.value u x - m) 0) K) ^
          (γ - 1) * ‖W1p.gradient u x‖ₑ ∂mu)) ^ (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹ := by
  -- Apply the `p = 1` estimate to `F (u - m)`, for the primitive `F` of `γ (min (t⁺, K))^{γ - 1}`:
  -- it vanishes where `u ≤ m`, dominates `W^γ`, and has gradient `γ W^{γ - 1} ∇u`.
  obtain ⟨F, hFc, hFd, hF0, hFge⟩ := exists_contDiff_deriv_eq_rpow γ hγ hK
  have hW0 : ∀ t, 0 ≤ min (max t 0) K := fun t => le_min (le_max_right _ _) hK.le
  -- The test function `G (u)`, with `G (t) = F (t - m) - F (-m)` vanishing at `0`.
  set G : ℝ → ℝ := fun t => F (t - m) - F (-m)
  have hGd : ∀ t, HasDerivAt G (γ * min (max (t - m) 0) K ^ (γ - 1)) t := fun t =>
    ((hFd (t - m)).comp_sub_const t m).sub_const _
  have hGc : ContDiff ℝ 1 G := (hFc.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hGM : ∀ t, ‖deriv G t‖₊ ≤ (γ * K ^ (γ - 1)).toNNReal := fun t => by
    rw [(hGd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hW0 _) _)),
      Real.coe_toNNReal _ (mul_nonneg (by linarith) (Real.rpow_nonneg hK.le _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hW0 _) (min_le_right _ _) (by linarith)) (by linarith)
  have hG0 : G 0 = 0 := by simp [G]
  set v := W1p.contDiffComp hp hGc hGM hG0 u
  have hval := W1p.value_contDiffComp_ae hp hGc hGM hG0 u
  have hvS : ∀ᵐ x ∂mu.restrict S, W1p.value v x ≤ -F (-m) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hval, huS] with x hx hxm
    rw [hx]
    simp only [G, hF0 _ (sub_nonpos.2 hxm), zero_sub, le_refl]
  -- `G (u) + F (-m) = F (u - m) ≥ W^γ`, so the left side of the `p = 1` estimate dominates.
  have hX : ∫⁻ x in Omega, ENNReal.ofReal (min (max (W1p.value u x - m) 0) K) ^
      (γ * (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹) ∂mu ≤ ∫⁻ x in Omega,
        ENNReal.ofReal (max (W1p.value v x - -F (-m)) 0) ^ (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹ ∂mu := by
    refine lintegral_mono_ae ?_
    filter_upwards [hval] with x hx
    rw [hx]
    have hmax : max (G (W1p.value u x) - -F (-m)) 0 = F (W1p.value u x - m) := by
      simp only [G, sub_neg_eq_add, sub_add_cancel]
      exact max_eq_left ((Real.rpow_nonneg (hW0 _) _).trans (hFge _))
    rw [hmax, ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow ((ENNReal.ofReal_rpow_of_nonneg (hW0 _) (by linarith)).trans_le
      (ENNReal.ofReal_le_ofReal (hFge _))) (inv_nonneg.2 (sub_nonneg.2
        (inv_le_one_of_one_le₀ (by exact_mod_cast one_le_two.trans hn))))
  -- The gradient of `G (u)` is `γ W^{γ - 1} ∇u`.
  have hgradv : ∫⁻ x in Omega, ‖W1p.gradient v x‖ₑ ∂mu = ENNReal.ofReal γ *
      ∫⁻ x in Omega, ENNReal.ofReal (min (max (W1p.value u x - m) 0) K) ^ (γ - 1) *
        ‖W1p.gradient u x‖ₑ ∂mu := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [W1p.gradient_contDiffComp_ae hp hGc hGM hG0 u] with x hx
    rw [hx, (hGd _).deriv, eNorm_smul,
      Real.eNorm_eq_ofReal (mul_nonneg (by linarith) (Real.rpow_nonneg (hW0 _) _)),
      ENNReal.ofReal_mul (by linarith), ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (hW0 _) (by linarith)]
  rw [← hgradv]
  exact hX.trans (lintegral_ofReal_max_sub_rpow_le_of_convex hp hn hconv hb hS hS0 v hvS)

/-- **The Sobolev–Poincaré inequality for `1 < p < n`, above a level, for a truncation.** Let
`u ≤ m` almost everywhere on `S ⊆ Ω` of positive measure. For every height `K > 0`, the function
`W = min ((u - m)⁺, K)` satisfies `‖W‖_{L^{p⋆}(Ω)} ≤ γ · 4C · ‖∇u‖_{Lᵖ(Ω)}`, where
`γ = p⋆ (1 - 1/n)` and `C` is the constant of the weak-type Poincaré inequality relative to `S`. -/
private theorem rpow_lintegral_ofReal_min_rpow_le_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hp1 : 1 < p)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ Omega) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (huS : ∀ᵐ x ∂mu.restrict S, W1p.value u x ≤ m) {K : ℝ} (hK : 0 < K) :
    (∫⁻ x in Omega, ENNReal.ofReal (min (max (W1p.value u x - m) 0) K) ^ pstar.toReal ∂mu) ^
        pstar.toReal⁻¹ ≤
      ENNReal.ofReal (pstar.toReal * (1 - (finrank ℝ E : ℝ)⁻¹)) *
        (4 * ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S)) *
        eLpNorm (W1p.gradient u) p (mu.restrict Omega) := by
  -- With `s = n/(n-1)` and `p'` the conjugate exponent of `p`, `γ s = p⋆`, `(γ - 1) p' = p⋆` and
  -- `1/s = 1/p⋆ + 1/p'`. The `p = 1` estimate for a power bounds `‖W‖_{L^{p⋆}}^{p⋆}` by
  -- `(4Cγ ∫ W^{γ - 1} |∇u|)^s`, Hölder's inequality bounds the integral by
  -- `‖W‖_{L^{p⋆}}^{p⋆/p'} ‖∇u‖_{Lᵖ}`, and since `W` is bounded the common factor cancels.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp : p ≠ ∞ := ENNReal.ne_top_of_inv_add_inv_eq_inv (ENNReal.natCast_ne_top _) hexp
  have hreal := ENNReal.toReal_inv_add_inv_eq_inv hp0 hexp
  rw [ENNReal.toReal_natCast] at hreal
  have hn2 := two_le_of_inv_add_inv_eq_inv hpstar hexp
  set n := finrank ℝ E
  set P := p.toReal
  set Q := pstar.toReal
  have hP1 : 1 < P := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hQ0 : 0 < Q :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne' hpstar
  have hninv1 : (n : ℝ)⁻¹ < 1 := by linarith [inv_pos.2 hQ0, inv_lt_one_of_one_lt₀ hP1]
  -- The exponents `γ = p⋆ (1 - 1/n)`, `s = n/(n-1)` and `p' = p/(p-1)`.
  obtain ⟨P', hconj, hγP', hsinv⟩ := exists_holderConjugate_sub_one_mul_eq hP1 hQ0 hreal
  set γ := Q * (1 - (n : ℝ)⁻¹)
  set s := (1 - (n : ℝ)⁻¹)⁻¹
  have hγ : 1 < γ := by nlinarith [hconj.pos]
  have hγs : γ * s = Q := by rw [mul_assoc, mul_inv_cancel₀ (sub_pos.2 hninv1).ne', mul_one]
  rw [← inv_inv (1 - (n : ℝ)⁻¹)] at hsinv
  set W : E → ℝ := fun x => min (max (W1p.value u x - m) 0) K
  set C := ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (n : ℝ)⁻¹) *
    diam (Omega : Set E) ^ n / mu.real S)
  set Y := eLpNorm (W1p.gradient u) p (mu.restrict Omega)
  set X := ∫⁻ x in Omega, ENNReal.ofReal (W x) ^ Q ∂mu
  have hholder : ∫⁻ x in Omega, ENNReal.ofReal (W x) ^ (γ - 1) * ‖W1p.gradient u x‖ₑ ∂mu ≤
      X ^ P'⁻¹ * Y :=
    lintegral_ofReal_rpow_mul_eNorm_le (((Lp.stronglyMeasurable _).measurable.sub_const m).max
      measurable_const |>.min measurable_const).aemeasurable (Lp.aestronglyMeasurable _) hconj hγP'
  have hXfin : X ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Omega, ENNReal.ofReal K ^ Q ∂mu) ?_
      (lintegral_mono fun x => ?_)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hQ0.le ENNReal.ofReal_ne_top)
        hb.measure_lt_top.ne
    · gcongr
      exact min_le_right _ _
  refine ENNReal.rpow_le_of_le_rpow_mul_rpow (inv_pos.2 hQ0) (inv_pos.2 (sub_pos.2 hninv1)) hsinv
    hXfin ?_
  have hW := lintegral_ofReal_min_rpow_le_of_convex hp hn2 hconv hb hS hS0 u huS hγ hK
  rw [hγs] at hW
  refine hW.trans ?_
  gcongr ?_ ^ s
  refine le_of_le_of_eq (b := 4 * C * (ENNReal.ofReal γ * (X ^ P'⁻¹ * Y))) ?_ (by ring)
  gcongr

/-! ### The Sobolev–Poincaré inequality -/

/-- **The Sobolev–Poincaré inequality above a level.** For `1 ≤ p < n` and `1/p⋆ + 1/n = 1/p`, let
`u ≤ m` almost everywhere on `S ⊆ Ω` of positive measure. Then
`‖(u - m)⁺‖_{L^{p⋆}(Ω)} ≤ p⋆ (1 - 1/n) · 4C · ‖∇u‖_{Lᵖ(Ω)}`, with `C` the constant of the weak-type
Poincaré inequality relative to `S`. -/
private theorem eLpNorm_max_sub_le_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ Omega) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (huS : ∀ᵐ x ∂mu.restrict S, W1p.value u x ≤ m) :
    eLpNorm (fun x => max (W1p.value u x - m) 0) pstar (mu.restrict Omega) ≤
      ENNReal.ofReal (pstar.toReal * (1 - (finrank ℝ E : ℝ)⁻¹)) *
        (4 * ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S)) *
        ‖W1p.gradient u‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le (one_le_of_inv_add_eq_inv hexp)).ne'
  have hreal := ENNReal.toReal_inv_add_inv_eq_inv hp0 hexp
  rw [ENNReal.toReal_natCast] at hreal
  have hQ0 : 0 < pstar.toReal := ENNReal.toReal_pos hpstar0 hpstar
  have hmeas : Measurable (W1p.value u : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpstar0 hpstar
    ((hmeas.sub_const m).max measurable_const).aestronglyMeasurable, one_div]
  simp_rw [Real.eNorm_eq_ofReal (le_max_right _ 0)]
  rcases (Fact.out : (1 : ℝ≥0∞) ≤ p).eq_or_lt with h1 | h1
  · -- `p = 1`: then `p⋆ = n/(n - 1)` and the factor `p⋆ (1 - 1/n)` is `1`.
    subst h1
    rw [ENNReal.toReal_one, inv_one] at hreal
    have hQ : pstar.toReal = (1 - (finrank ℝ E : ℝ)⁻¹)⁻¹ := by
      rw [← hreal, add_sub_cancel_right, inv_inv]
    have hninv1 : (finrank ℝ E : ℝ)⁻¹ < 1 := by linarith [inv_pos.2 hQ0]
    have hB := lintegral_ofReal_max_sub_rpow_le_of_convex ENNReal.one_ne_top
      (two_le_of_inv_add_inv_eq_inv hpstar hexp) hconv hb hS hS0 u huS
    rw [← hQ] at hB
    rw [hQ, inv_mul_cancel₀ (sub_pos.2 hninv1).ne', ENNReal.ofReal_one, one_mul, ← hQ,
      Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ENNReal.rpow_inv_le_iff hQ0]
    exact hB
  · -- `p > 1`: monotone convergence along the truncations at the heights `k + 1`.
    set f : ℕ → E → ℝ≥0∞ := fun k x =>
      ENNReal.ofReal (min (max (W1p.value u x - m) 0) (k + 1)) ^ pstar.toReal
    have hlim : Tendsto (fun k => ∫⁻ x in Omega, f k x ∂mu) atTop
        (𝓝 (∫⁻ x in Omega, ENNReal.ofReal (max (W1p.value u x - m) 0) ^ pstar.toReal ∂mu)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone (fun k => ?_) ?_ ?_
      · exact ((ENNReal.measurable_ofReal.comp (((hmeas.sub_const m).max measurable_const).min
          measurable_const)).pow_const _).aemeasurable
      · refine ae_of_all _ fun x i j hij => ?_
        dsimp only [f]
        gcongr
      · refine ae_of_all _ fun x => tendsto_atTop_of_eventually_const (i₀ :=
          ⌈max (W1p.value u x - m) 0⌉₊) fun k hk => ?_
        dsimp only [f]
        rw [min_eq_left]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hk.trans (Nat.le_succ k))
    refine le_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp hlim) fun k => ?_
    rw [Lp.eNorm_def]
    exact rpow_lintegral_ofReal_min_rpow_le_of_convex hpstar hexp h1 hconv hb hS hS0 u huS
      (by positivity)

/-- **The Sobolev–Poincaré inequality below a level.** The bound of
`eLpNorm_max_sub_le_of_convex` for `(m - u)⁺ = (-u - (-m))⁺`, when `u ≥ m` almost everywhere on
`S`. -/
private theorem eLpNorm_max_const_sub_le_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ Omega) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (huS : ∀ᵐ x ∂mu.restrict S, m ≤ W1p.value u x) :
    eLpNorm (fun x => max (m - W1p.value u x) 0) pstar (mu.restrict Omega) ≤
      ENNReal.ofReal (pstar.toReal * (1 - (finrank ℝ E : ℝ)⁻¹)) *
        (4 * ENNReal.ofReal (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
          diam (Omega : Set E) ^ finrank ℝ E / mu.real S)) *
        ‖W1p.gradient u‖ₑ := by
  have h := eLpNorm_max_sub_le_of_convex hpstar hexp hconv hb hS hS0 (-u) (m := -m) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (W1p.value_neg_ae u), huS] with x hx hxm
    rw [hx, Pi.neg_apply]
    exact neg_le_neg hxm)
  rw [map_neg W1p.gradient, eNorm_neg] at h
  refine (le_of_eq (eLpNorm_congr_ae ?_)).trans h
  filter_upwards [W1p.value_neg_ae u] with x hx
  rw [hx, Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub]

/-- **The Sobolev–Poincaré inequality about a median.** If `m` is a median of `u` on `Ω`, so that
`{u ≤ m}` and `{u ≥ m}` each carry at least half the measure of `Ω`, then
`‖u - m‖_{L^{p⋆}(Ω)} ≤ 16 p⋆ μ(B(0, 1)) ^ (1 - 1/n) (diam Ω) ^ n / μ(Ω) · ‖∇u‖_{Lᵖ(Ω)}`. -/
private theorem eLpNorm_value_sub_le_of_median_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (h0 : mu Omega ≠ 0) (u : W1p mu Omega p) {m : ℝ}
    (hm₁ : mu Omega ≤ 2 * mu ({x | W1p.value u x ≤ m} ∩ Omega))
    (hm₂ : mu Omega ≤ 2 * mu ({x | m ≤ W1p.value u x} ∩ Omega)) :
    eLpNorm (fun x => W1p.value u x - m) pstar (mu.restrict Omega) ≤
      ENNReal.ofReal (16 * pstar.toReal * mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (Omega : Set E) ^ finrank ℝ E / mu.real Omega) * ‖W1p.gradient u‖ₑ := by
  have hfin : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  have hmeas : Measurable (W1p.value u : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  set n := finrank ℝ E
  set Q := pstar.toReal
  set K₀ := mu.real (ball 0 1) ^ (1 - (n : ℝ)⁻¹) * diam (Omega : Set E) ^ n with hK₀_def
  set γ := Q * (1 - (n : ℝ)⁻¹)
  have hγ : 0 ≤ γ := mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀
    (by exact_mod_cast (two_le_of_inv_add_inv_eq_inv hpstar hexp).trans' one_le_two)))
  set G := ‖W1p.gradient u‖ₑ
  have hne : ∀ S' : Set E, mu Omega ≤ 2 * mu S' → mu S' ≠ 0 := fun S' h2 hS' => h0 <| by
    simpa [hS'] using h2
  -- The common bound on both sides of the median.
  have hbound : ∀ S' ⊆ (Omega : Set E), mu Omega ≤ 2 * mu S' →
      ENNReal.ofReal γ * (4 * ENNReal.ofReal (K₀ / mu.real S')) * G ≤
        ENNReal.ofReal (8 * γ * K₀ / mu.real Omega) * G := fun S' hS' h2 => by
    -- Since `S'` carries at least half the measure of `Ω`, `K₀ / μ(S') ≤ 2 K₀ / μ(Ω)`.
    have hS'fin : mu S' ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hS')
    have hΩpos : 0 < mu.real Omega := ENNReal.toReal_pos h0 hfin
    have h2' : mu.real Omega ≤ 2 * mu.real S' := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hS'fin) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
    have hK₀ : 0 ≤ K₀ := by positivity
    gcongr ?_ * G
    calc ENNReal.ofReal γ * (4 * ENNReal.ofReal (K₀ / mu.real S'))
        ≤ ENNReal.ofReal γ * (4 * ENNReal.ofReal (2 * K₀ / mu.real Omega)) := by
          gcongr ENNReal.ofReal γ * (4 * ENNReal.ofReal ?_)
          rw [div_le_div_iff₀ (by linarith) hΩpos]
          nlinarith
      _ = ENNReal.ofReal (8 * γ * K₀ / mu.real Omega) := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul hγ]
          congr 1
          ring
  have h₁ := eLpNorm_max_sub_le_of_convex hpstar hexp hconv hb inter_subset_right (hne _ hm₁) u
    (m := m) ((ae_restrict_iff' ((measurableSet_le hmeas measurable_const).inter
      Omega.isOpen.measurableSet)).2 (ae_of_all _ fun x hx => hx.1))
  have h₂ := eLpNorm_max_const_sub_le_of_convex hpstar hexp hconv hb inter_subset_right
    (hne _ hm₂) u (m := m) ((ae_restrict_iff' ((measurableSet_le measurable_const hmeas).inter
      Omega.isOpen.measurableSet)).2 (ae_of_all _ fun x hx => hx.1))
  calc _ ≤ _ := eLpNorm_sub_const_le_add m (one_le_of_inv_add_eq_inv hexp)
    _ ≤ ENNReal.ofReal (8 * γ * K₀ / mu.real Omega) * G +
          ENNReal.ofReal (8 * γ * K₀ / mu.real Omega) * G :=
        add_le_add (h₁.trans (hbound _ inter_subset_right hm₁))
          (h₂.trans (hbound _ inter_subset_right hm₂))
    _ = ENNReal.ofReal (16 * γ * K₀ / mu.real Omega) * G := by
        rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
    _ ≤ _ := by
        gcongr ENNReal.ofReal ?_ * G
        rw [hK₀_def, ← mul_assoc (16 * γ)]
        gcongr
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (sub_le_self _ (by positivity))

/-- **The Sobolev–Poincaré inequality on a bounded convex domain.** Let `Ω` be a bounded convex
open subset of a finite-dimensional real inner product space of dimension `n`, and let
`1 ≤ p < n`, with Sobolev conjugate `p⋆`, `1/p⋆ + 1/n = 1/p`. Every `u ∈ W^{1,p}(Ω)` satisfies

`‖u - ⨍_Ω u‖_{L^{p⋆}(Ω)} ≤ 32 p⋆ μ(B(0, 1)) ^ (1 - 1/n) (diam Ω) ^ n / μ(Ω) · ‖∇u‖_{Lᵖ(Ω)}`.

The constant is invariant under dilations of `Ω`. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (u : W1p mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Omega : Set E), W1p.value u y ∂mu) pstar
        (mu.restrict Omega) ≤
      ENNReal.ofReal (32 * pstar.toReal * mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (Omega : Set E) ^ finrank ℝ E / mu.real Omega) * ‖W1p.gradient u‖ₑ := by
  have hfin : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  rcases eq_or_ne (mu Omega) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hmeas : Measurable (W1p.value u : E → ℝ) := (Lp.stronglyMeasurable _).measurable
  -- A median `m` of `u` on `Ω`.
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨m, hm₁, hm₂⟩ :=
    exists_measure_univ_le_two_mul_measure_setOf_le_and_ge (μ := mu.restrict Omega)
      hmeas.aemeasurable
  rw [Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_le hmeas measurable_const)] at hm₁
  rw [Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_le measurable_const hmeas)] at hm₂
  -- Replacing the median by the mean costs a factor `2`.
  calc _ ≤ 2 * eLpNorm (fun x => W1p.value u x - m) pstar (mu.restrict Omega) :=
        eLpNorm_sub_setAverage_le hfin (one_le_of_inv_add_eq_inv hexp) m
    _ ≤ 2 * (ENNReal.ofReal (16 * pstar.toReal * mu.real (ball 0 1) ^
          (1 - (finrank ℝ E : ℝ)⁻¹) * diam (Omega : Set E) ^ finrank ℝ E / mu.real Omega) *
          ‖W1p.gradient u‖ₑ) := by
        gcongr
        exact eLpNorm_value_sub_le_of_median_of_convex hpstar hexp hconv hb h0 u hm₁ hm₂
    _ = _ := by
        rw [← mul_assoc]
        nth_rw 1 [← ENNReal.ofReal_ofNat 2]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring

/-- **The critical Sobolev inequality on a bounded convex domain.** In dimension `n`, let
`1 ≤ p < n` with Sobolev conjugate `p⋆`, `1/p⋆ + 1/n = 1/p`. On a bounded convex open set `Ω`,
every `u ∈ W^{1,p}(Ω)` satisfies

`‖u‖_{L^{p⋆}(Ω)} ≤ (32 p⋆ μ(B(0, 1)) ^ (1 - 1/n) (diam Ω) ^ n / μ(Ω) + μ(Ω) ^ (-1/n)) ‖u‖`.

This is the Sobolev–Poincaré inequality
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex`, with the mean of `u`
bounded by Hölder's inequality. -/
theorem W1p.eLpNorm_value_le_of_convex (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (u : W1p mu Omega p) :
    eLpNorm (W1p.value u) pstar (mu.restrict Omega) ≤
      (ENNReal.ofReal (32 * pstar.toReal * mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (Omega : Set E) ^ finrank ℝ E / mu.real Omega) +
          mu Omega ^ (-(finrank ℝ E : ℝ)⁻¹)) * ‖u‖ₑ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hpstar1 : 1 ≤ pstar := one_le_of_inv_add_eq_inv hexp
  have hp0 : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (one_pos.trans_le hp).ne'
  set a := ⨍ y in (Omega : Set E), W1p.value u y ∂mu
  -- The exponents of `μ Ω` in the bound for the mean.
  have hexp' : -p.toReal⁻¹ + 1 / pstar.toReal = -(finrank ℝ E : ℝ)⁻¹ := by
    have h := congrArg ENNReal.toReal hexp
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hp0 (hexp ▸ le_self_add))
      (ne_top_of_le_ne_top hp0 (hexp ▸ le_add_self)),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
    rw [← h]
    ring
  have hconst : eLpNorm (fun _ : E => a) pstar (mu.restrict Omega) ≤
      mu Omega ^ (-(finrank ℝ E : ℝ)⁻¹) * ‖u‖ₑ := by
    rw [← hexp']
    refine (eLpNorm_const_setAverage_le hp pstar).trans ?_
    gcongr
    exact (Lp.eNorm_def _).symm.trans_le (W1p.enorm_value_le u)
  calc eLpNorm (W1p.value u) pstar (mu.restrict Omega)
      = eLpNorm ((fun x => W1p.value u x - a) + fun _ => a) pstar (mu.restrict Omega) := by
        congr 1
        ext x
        simp
    _ ≤ _ := eLpNorm_add_le hpstar1
    _ ≤ _ := by
        rw [add_mul]
        refine add_le_add ((W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex hpstar
          hexp hconv hb u).trans ?_) hconst
        gcongr
        exact W1p.enorm_gradient_le u

/-- **The Sobolev–Poincaré inequality on balls.** Let `1 ≤ p < n`, with Sobolev conjugate `p⋆`,
`1/p⋆ + 1/n = 1/p`, where `n` is the dimension. If `u ∈ W^{1,p}(Ω)` and `B = B(c, R) ⊆ Ω`, then

`‖u - ⨍_B u‖_{L^{p⋆}(B)} ≤ 2 ^ (n + 5) p⋆ / μ(B(0, 1)) ^ (1/n) · ‖∇u‖_{Lᵖ(B)}`.

The constant depends only on `n`, `p` and the normalization of `μ`, not on the radius: `p⋆` is the
only exponent for which an inequality of this form is invariant under dilations
(`TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le`). -/
theorem W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {c : E} {R : ℝ}
    (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball c R, W1p.value u y ∂mu) pstar
        (mu.restrict (ball c R)) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * pstar.toReal /
        mu.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        eLpNorm (W1p.gradient u) p (mu.restrict (ball c R)) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  -- Restrict `u` to the ball `B = B(c, R)`, viewed as a domain of its own.
  set B : Opens E := ⟨ball c R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  set uB := W1p.restrictL hB u
  have hval := W1p.value_restrictL_ae hB u
  have h := W1p.eLpNorm_value_sub_setAverage_le_mul_eNorm_gradient_of_convex hpstar hexp
    (convex_ball c R) isBounded_ball uB
  have havg : ⨍ y in (B : Set E), W1p.value uB y ∂mu = ⨍ y in ball c R, W1p.value u y ∂mu :=
    average_congr hval
  rw [havg, eLpNorm_congr_ae (hval.mono fun x hx => congrArg (· - _) hx), Lp.eNorm_def,
    eLpNorm_congr_ae (W1p.gradient_restrictL_ae hB u)] at h
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hratio := mu.addHaar_real_ball_rpow_mul_diam_ball_pow_div_le c hR
  calc 32 * pstar.toReal * mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (ball c R) ^ finrank ℝ E / mu.real (ball c R)
      = 32 * pstar.toReal * (mu.real (ball 0 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) *
        diam (ball c R) ^ finrank ℝ E / mu.real (ball c R)) := by ring
    _ ≤ 32 * pstar.toReal * (2 ^ finrank ℝ E / mu.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹) := by
        gcongr
    _ = _ := by ring

/-- **The Sobolev–Poincaré inequality on balls for Lipschitz functions.** For an additive Haar
measure `mu` on a finite-dimensional real inner product space `E` of dimension `n`, a function
`f : E → ℝ` that is `K`-Lipschitz on `ball x t`, and exponents `1 ≤ q`, `0 < qstar` with
`qstar⁻¹ = q⁻¹ - n⁻¹`,

`(∫⁻ y in ball x t, ‖f y - ⨍ z in ball x t, f z ∂mu‖ₑ ^ qstar ∂mu) ^ qstar⁻¹ ≤
  ofReal (2 ^ (n + 5) * qstar / mu.real (ball 0 1) ^ n⁻¹) *
  (∫⁻ y in ball x t, ‖gradient f y‖ₑ ^ q ∂mu) ^ q⁻¹`. -/
theorem _root_.LipschitzOnWith.setLIntegral_enorm_sub_setAverage_ball_rpow_le {f : E → ℝ} {x : E}
    {t : ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f (ball x t)) {q qstar : ℝ} (hq : 1 ≤ q)
    (hqstar : 0 < qstar) (hexp : qstar⁻¹ = q⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    (∫⁻ y in ball x t, ‖f y - ⨍ z in ball x t, f z ∂mu‖ₑ ^ qstar ∂mu) ^ qstar⁻¹ ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * qstar /
        mu.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (∫⁻ y in ball x t, ‖gradient f y‖ₑ ^ q ∂mu) ^ q⁻¹ := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ball_eq_empty.2 ht, ENNReal.zero_rpow_of_pos (inv_pos.2 hqstar)]
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [setLIntegral_congr_fun measurableSet_ball fun y _ => by
      rw [enorm_sub_setAverage_eq_zero_of_subsingleton y (measure_ball_pos mu x ht).ne'
        measure_ball_lt_top.ne, ENNReal.zero_rpow_of_pos hqstar], lintegral_zero,
      ENNReal.zero_rpow_of_pos (inv_pos.2 hqstar)]
    exact bot_le
  -- Realise `f` on `ball x t` as a `W^{1,q}` element via its Lipschitz bound on `ball x t`.
  have hn' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hq0 : 0 < q := by linarith
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hbound : ∀ y ∈ ball x t, |f y| ≤ |f x| + (K : ℝ) * t := fun y hy => by
    have h1 : |f y - f x| ≤ K * dist y x := by
      simpa [Real.dist_eq] using hf.dist_le_mul y hy x (mem_ball_self ht)
    have h2 : (K : ℝ) * dist y x ≤ (K : ℝ) * t :=
      mul_le_mul_of_nonneg_left (mem_ball.1 hy).le K.coe_nonneg
    linarith [abs_sub_abs_le_abs_sub (f y) (f x)]
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_lipschitzOnWith (mu := mu)
    (Omega := ⟨ball x t, isOpen_ball⟩) (p := ENNReal.ofReal q) hf hbound measure_ball_lt_top.ne
  -- Apply the `W^{1,q}` ball inequality and convert from `eLpNorm` to lower-integral form.
  have hexp' : (ENNReal.ofReal qstar)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal q)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hqstar, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn',
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; linarith
  have h := W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset
    (pstar := ENNReal.ofReal qstar) ENNReal.ofReal_ne_top hexp' (c := x) (R := t) subset_rfl u
  simp only [Opens.coe_mk] at hu_val hu_grad
  have hfm : AEStronglyMeasurable (fun y => f y - ⨍ z in ball x t, f z ∂mu)
      (mu.restrict (ball x t)) :=
    ((Lp.aestronglyMeasurable (W1p.value u)).congr hu_val).sub aestronglyMeasurable_const
  have hgm : AEStronglyMeasurable (gradient f) (mu.restrict (ball x t)) :=
    (Lp.aestronglyMeasurable (W1p.gradient u)).congr hu_grad
  rw [average_congr hu_val, eLpNorm_congr_ae (hu_val.mono fun _ hy => congrArg (· - _) hy),
    eLpNorm_congr_ae hu_grad] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hqstar).ne'
      ENNReal.ofReal_ne_top hfm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hgm] at h
  simpa only [ENNReal.toReal_ofReal hqstar.le, ENNReal.toReal_ofReal hq0.le, one_div] using h

/-- **The Sobolev–Poincaré inequality on balls for `C¹` functions.** For an additive Haar
measure `mu` on a finite-dimensional real inner product space `E` of dimension `n`, a function
`f : E → ℝ` of class `C¹` on the closed ball `closedBall x t`, and exponents `1 ≤ q`,
`0 < qstar` with `qstar⁻¹ = q⁻¹ - n⁻¹`,

`(∫⁻ y in ball x t, ‖f y - ⨍ z in ball x t, f z ∂mu‖ₑ ^ qstar ∂mu) ^ qstar⁻¹ ≤
  ofReal (2 ^ (n + 5) * qstar / mu.real (ball 0 1) ^ n⁻¹) *
  (∫⁻ y in ball x t, ‖gradient f y‖ₑ ^ q ∂mu) ^ q⁻¹`. -/
theorem _root_.ContDiffOn.setLIntegral_enorm_sub_setAverage_ball_rpow_le {f : E → ℝ} {x : E} {t : ℝ}
    (hf : ContDiffOn ℝ 1 f (closedBall x t)) {q qstar : ℝ} (hq : 1 ≤ q) (hqstar : 0 < qstar)
    (hexp : qstar⁻¹ = q⁻¹ - (finrank ℝ E : ℝ)⁻¹) :
    (∫⁻ y in ball x t, ‖f y - ⨍ z in ball x t, f z ∂mu‖ₑ ^ qstar ∂mu) ^ qstar⁻¹ ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * qstar /
        mu.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (∫⁻ y in ball x t, ‖gradient f y‖ₑ ^ q ∂mu) ^ q⁻¹ := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_closedBall x t)
    (isCompact_closedBall x t)
  exact (hK.mono ball_subset_closedBall).setLIntegral_enorm_sub_setAverage_ball_rpow_le
    hq hqstar hexp

/-! ### Only the critical exponent is uniform over balls -/

section CriticalExponent

open scoped Distributions

/-- A function in `W^{1,p}` of the whole space that is not almost everywhere constant on the unit
ball: its deviation from every constant has positive `L^q` seminorm there. It is a smooth bump,
equal to `1` near the origin and to `0` off `B(0, 1/2)`. -/
private theorem exists_eLpNorm_value_sub_ball_ne_zero [Nontrivial E] {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ w : W1p mu ⊤ p, ∀ a : ℝ,
      eLpNorm (fun x ↦ W1p.value w x - a) q (mu.restrict (ball 0 1)) ≠ 0 := by
  let ρ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, by simp⟩
  refine ⟨W1p.ofTestFunctionₗ mu ⊤ p φ, fun a h => ?_⟩
  rw [eLpNorm_eq_zero_iff hq] at h
  -- The bump agrees with `a` almost everywhere, hence everywhere, on the unit ball.
  have hae : (ρ : E → ℝ) =ᵐ[mu.restrict (ball 0 1)] fun _ => a := by
    filter_upwards [ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := mu) (p := p) φ),
      h] with x h1 h2
    rwa [Pi.zero_apply, h1, TestFunction.coe_mk, sub_eq_zero] at h2
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_ball ρ.continuous.continuousOn
    continuousOn_const
  -- It is `1` at the origin and `0` at `(3/4) v` for a unit vector `v`.
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have h0 : ρ 0 = a := heq (mem_ball_self one_pos)
  have h1 : ρ ((3 / 4 : ℝ) • v) = a := heq (by simp [norm_smul, hv]; norm_num)
  rw [ρ.one_of_mem_closedBall (by simp; norm_num)] at h0
  rw [ρ.zero_of_le_dist (by simp [norm_smul, hv]; norm_num)] at h1
  linarith

/-- **Testing a Sobolev–Poincaré inequality on dilates.** If
`‖u - ⨍_{B(0, R)} u‖_{L^q(B(0, R))} ≤ C ‖∇u‖_{Lᵖ(B(0, R))}` for every radius `R` and every
`u ∈ W^{1,p}(E)`, then for `w ∈ W^{1,p}(E)`, `B = B(0, 1)` and every `r > 0`,
`‖w - ⨍_B w‖_{L^q(B)} ≤ C r ^ (n / q + 1 - n / p) ‖∇w‖_{Lᵖ(B)}`, where `n` is the dimension. -/
private theorem eLpNorm_value_sub_setAverage_le_mul_rpow_of_forall {q : ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ (R : ℝ) (u : W1p mu ⊤ p),
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball 0 R, W1p.value u y ∂mu) q
          (mu.restrict (ball 0 R)) ≤
        C * eLpNorm (W1p.gradient u) p (mu.restrict (ball 0 R)))
    (w : W1p mu ⊤ p) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ W1p.value w x - ⨍ y in ball 0 1, W1p.value w y ∂mu) q
        (mu.restrict (ball 0 1)) ≤
      C * ENNReal.ofReal
          (r ^ ((finrank ℝ E : ℝ) / q.toReal + 1 - (finrank ℝ E : ℝ) / p.toReal)) *
        eLpNorm (W1p.gradient w) p (mu.restrict (ball 0 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hUV : ((⊤ : Opens E) : Set E) = (r • ·) ⁻¹' ((⊤ : Opens E) : Set E) := by simp
  have hball : (r • ·) ⁻¹' ball (0 : E) 1 = ball 0 r⁻¹ := by
    rw [preimage_smul₀ hr.ne', smul_ball (inv_ne_zero hr.ne'), smul_zero, norm_inv,
      Real.norm_of_nonneg hr.le, mul_one]
  set m := ⨍ y in ball 0 1, W1p.value w y ∂mu
  set A := eLpNorm (fun x ↦ W1p.value w x - m) q (mu.restrict (ball 0 1))
  set D := eLpNorm (W1p.gradient w) p (mu.restrict (ball 0 1))
  -- The inequality for the dilate `w (r • ·)` on `B(0, r⁻¹)`, whose mean over that ball is `m`.
  have h := hC r⁻¹ (W1p.compSMulL mu hr.ne' hUV w)
  rw [← hball, W1p.setAverage_value_compSMulL hr.ne' hUV (subset_univ _) w] at h
  have hsub : (r • ·) ⁻¹' ball (0 : E) 1 ⊆ ((⊤ : Opens E) : Set E) := fun _ _ => by simp
  have hval := ae_restrict_of_ae_restrict_of_subset hsub (W1p.value_compSMulL_ae hr.ne' hUV w)
  have hgrad := ae_restrict_of_ae_restrict_of_subset hsub
    (W1p.gradient_compSMulL_ae hr.ne' hUV w)
  -- The dilation factors of the two sides.
  have hL : eLpNorm (fun x ↦ W1p.value (W1p.compSMulL mu hr.ne' hUV w) x - m) q
      (mu.restrict ((r • ·) ⁻¹' ball 0 1)) = ENNReal.ofReal (r ^ (n / q.toReal))⁻¹ * A := by
    have hdil := Measure.eLpNorm_comp_smul_restrict_preimage mu (fun y => W1p.value w y - m)
      hr.ne' q (ball 0 1)
    rw [abs_of_pos hr] at hdil
    rw [← hdil]
    exact eLpNorm_congr_ae (hval.mono fun x hx => congrArg (· - m) hx)
  have hR : eLpNorm (W1p.gradient (W1p.compSMulL mu hr.ne' hUV w)) p
      (mu.restrict ((r • ·) ⁻¹' ball 0 1)) =
        ENNReal.ofReal r * (ENNReal.ofReal (r ^ (n / p.toReal))⁻¹ * D) := by
    rw [eLpNorm_congr_ae hgrad, ← Pi.smul_def, eLpNorm_const_smul,
      Measure.eLpNorm_comp_smul_restrict_preimage mu _ hr.ne', Real.eNorm_eq_ofReal_abs,
      abs_of_pos hr]
  rw [hL, hR] at h
  -- Clear the factor `r ^ (-n / q)` and collect the powers of `r`.
  have hpow : r ^ (n / q.toReal) * (r * (r ^ (n / p.toReal))⁻¹) =
      r ^ (n / q.toReal + 1 - n / p.toReal) := by
    rw [Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_one]
    ring
  calc A = ENNReal.ofReal (r ^ (n / q.toReal)) * (ENNReal.ofReal (r ^ (n / q.toReal))⁻¹ * A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (r ^ (n / q.toReal)) *
          (C * (ENNReal.ofReal r * (ENNReal.ofReal (r ^ (n / p.toReal))⁻¹ * D))) := by gcongr
    _ = C * ENNReal.ofReal (r ^ (n / q.toReal) * (r * (r ^ (n / p.toReal))⁻¹)) * D := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr.le]
        ring
    _ = _ := by rw [hpow]

/-- **A Sobolev–Poincaré inequality uniform over balls forces the critical exponent.** Let `E` have
dimension `n ≥ 1`, let `1 ≤ p ≤ ∞` and `0 < q ≤ ∞`. If some constant `C` satisfies

`‖u - ⨍_{B(0, R)} u‖_{L^q(B(0, R))} ≤ C ‖∇u‖_{Lᵖ(B(0, R))}`

for every radius `R` and every `u ∈ W^{1,p}(E)`, then `1/q + 1/n = 1/p`, that is `q = p⋆`. Dilating
`u` to `u (r • ·)` multiplies the left side by `r ^ (-n / q)` and the right side by
`r ^ (1 - n / p)`, so the inequality survives every dilation only when these powers agree. In
particular for `p > n` no exponent `q` gives such an inequality, and for `p = n` only `q = ∞` is
consistent with scaling. For `1 ≤ p < n` the inequality does hold at `q = p⋆`
(`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset`); see
`TauCeti.W1p.exists_forall_eLpNorm_value_sub_setAverage_le_iff`. -/
theorem W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le [Nontrivial E]
    {q : ℝ≥0∞} (hq : q ≠ 0) {C : ℝ≥0}
    (hC : ∀ (R : ℝ) (u : W1p mu ⊤ p),
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball 0 R, W1p.value u y ∂mu) q
          (mu.restrict (ball 0 R)) ≤
        C * eLpNorm (W1p.gradient u) p (mu.restrict (ball 0 R))) :
    q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
  obtain ⟨w, hw⟩ := exists_eLpNorm_value_sub_ball_ne_zero (mu := mu) (p := p) hq
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  set α : ℝ := n / q.toReal + 1 - n / p.toReal
  set A := eLpNorm (fun x ↦ W1p.value w x - ⨍ y in ball 0 1, W1p.value w y ∂mu) q
    (mu.restrict (ball 0 1))
  set D := eLpNorm (W1p.gradient w) p (mu.restrict (ball 0 1))
  have hD : D ≠ ⊤ := ne_top_of_le_ne_top (Lp.eLpNorm_ne_top _)
    (eLpNorm_mono_measure _ (Measure.restrict_mono (fun _ _ => by simp) le_rfl))
  -- `r ^ (-α)` is bounded for `r > 0`, so `α = 0`.
  have hα : 0 - α = 0 := Real.eq_zero_of_forall_rpow_le (K := C * D.toReal / A.toReal)
    fun r hr => Real.rpow_sub_le_div_of_ofReal_rpow_mul_le hr (hw _) hD <| by
      rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact (eLpNorm_value_sub_setAverage_le_mul_rpow_of_forall hC w hr).trans_eq (by ring)
  -- Rewrite `n / q + 1 = n / p` as `1/q + 1/n = 1/p`.
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Module.finrank_pos
  have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  refine ENNReal.inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv hq
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') hp0 ?_
  have h' : n * q.toReal⁻¹ + 1 = n * p.toReal⁻¹ := by simp only [← div_eq_mul_inv]; linarith
  rw [ENNReal.toReal_natCast, ← hn_def]
  generalize q.toReal⁻¹ = a, p.toReal⁻¹ = b at h' ⊢
  field_simp
  linarith

/-- **The Sobolev–Poincaré inequality is uniform over balls exactly at the critical exponent.**
Let `1 ≤ p < n`, where `n` is the dimension, and `0 < q ≤ ∞`. Some constant `C` satisfies

`‖u - ⨍_B u‖_{L^q(B)} ≤ C ‖∇u‖_{Lᵖ(B)}`

for every ball `B` and every `u ∈ W^{1,p}(E)` if and only if `1/q + 1/n = 1/p`, that is
`q = p⋆`. The inequality at `p⋆` is
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset`, and every other
exponent is ruled out by scaling
(`TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le`). -/
theorem W1p.exists_forall_eLpNorm_value_sub_setAverage_le_iff (hpn : p < finrank ℝ E)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    (∃ C : ℝ≥0, ∀ (c : E) (R : ℝ) (u : W1p mu ⊤ p),
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball c R, W1p.value u y ∂mu) q
          (mu.restrict (ball c R)) ≤
        C * eLpNorm (W1p.gradient u) p (mu.restrict (ball c R))) ↔
      q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) <| by
    exact_mod_cast (one_pos.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).trans hpn
  refine ⟨fun ⟨C, hC⟩ => W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le
    hq fun R u => hC 0 R u, fun hexp => ?_⟩
  -- At `q = ∞` the relation would read `p = n`.
  have hq_top : q ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.inv_top, zero_add, inv_inj] at hexp
    exact hpn.ne hexp.symm
  refine ⟨(2 ^ (finrank ℝ E + 5) * q.toReal / mu.real (ball 0 1) ^ (finrank ℝ E : ℝ)⁻¹).toNNReal,
    fun c R u => ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  exact W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset hq_top hexp
    (subset_univ _) u

end CriticalExponent

/-! ### Only the critical exponent is uniform over balls, for Sobolev functions on each ball -/

section Sharpness

open scoped InnerProductSpace Pointwise

/-- **Scaling of the two sides on `B(0, R)`.** For `R > 0` the linear function `x ↦ ⟪e, x⟫`, as an
element `u` of `W^{1,p}(B(0, R))`, has `‖u - ⨍ u‖_{L^q}` equal to `R ^ (1 + n/q)` times the `L^q`
norm of `⟪e, ·⟫` on the unit ball, and `‖∇u‖_{Lᵖ}` equal to `R ^ (n/p)` times the `Lᵖ` norm of `e`
there. -/
private theorem exists_w1p_eLpNorm_value_sub_setAverage_eq_and_eLpNorm_gradient_eq (e : E)
    (q : ℝ≥0∞) {R : ℝ} (hR : 0 < R) :
    ∃ u : W1p mu ⟨ball (0 : E) R, isOpen_ball⟩ p,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball (0 : E) R, W1p.value u y ∂mu) q
          (mu.restrict (ball 0 R)) =
        ENNReal.ofReal R * ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) / q.toReal)) *
          eLpNorm (fun x : E ↦ ⟪e, x⟫_ℝ) q (mu.restrict (ball 0 1)) ∧
      eLpNorm (W1p.gradient u) p (mu.restrict (ball 0 R)) =
        ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) / p.toReal)) *
          eLpNorm (fun _ : E ↦ e) p (mu.restrict (ball 0 1)) := by
  -- The linear function `⟪e, ·⟫` as an element of `W^{1,p}(B(0, R))`, with weak gradient `e`.
  obtain ⟨u, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := mu) (p := p)
    (Omega := ⟨ball (0 : E) R, isOpen_ball⟩) isBounded_ball (InnerProductSpace.toDual ℝ E e)
  replace hv : W1p.value u =ᵐ[mu.restrict (ball 0 R)] fun x ↦ ⟪e, x⟫_ℝ := by
    filter_upwards [hv] with x hx
    rw [hx, InnerProductSpace.toDual_apply_apply]
  replace hg : W1p.gradient u =ᵐ[mu.restrict (ball 0 R)] fun _ ↦ e := by
    simpa only [TopologicalSpace.Opens.coe_mk, LinearIsometryEquiv.symm_apply_apply] using hg
  have hball : R • ball (0 : E) 1 = ball 0 R := by
    rw [smul_unitBall hR.ne', Real.norm_of_nonneg hR.le]
  have hint : Integrable (fun x : E ↦ x) (mu.restrict (ball 0 R)) :=
    IntegrableOn.of_bound measure_ball_lt_top continuous_id.aestronglyMeasurable R
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ (mem_ball_zero_iff.1 hx).le)
  -- The origin is the barycentre of the ball, so `⟪e, ·⟫` has mean zero there.
  have havg : ⨍ y in ball (0 : E) R, W1p.value u y ∂mu = 0 := by
    rw [average_congr hv, setAverage_eq, integral_inner hint e]
    simpa using congrArg (fun v ↦ (mu.real (ball (0 : E) R))⁻¹ • ⟪e, v⟫_ℝ)
      (setIntegral_ball_sub_eq_zero (μ := mu) (0 : E) R)
  -- On `B(0, R)`, `⟪e, x⟫ = R ⟪e, R⁻¹ x⟫` is `R` times a dilate of `⟪e, ·⟫` on the unit ball.
  have hfun : (fun x ↦ W1p.value u x - ⨍ y in ball (0 : E) R, W1p.value u y ∂mu)
      =ᵐ[mu.restrict (ball 0 R)] R • fun x ↦ ⟪e, R⁻¹ • x⟫_ℝ := by
    filter_upwards [hv] with x hx
    rw [havg, hx, sub_zero, Pi.smul_apply, real_inner_smul_right, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hR.ne', one_mul]
  refine ⟨u, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hfun, eLpNorm_const_smul, ← hball,
      Measure.eLpNorm_comp_inv_smul_restrict_smul mu (fun y ↦ ⟪e, y⟫_ℝ) hR.ne',
      abs_of_pos hR, Real.eNorm_of_nonneg hR.le, mul_assoc]
  · rw [eLpNorm_congr_ae hg, ← hball]
    have := Measure.eLpNorm_comp_inv_smul_restrict_smul mu (fun _ : E ↦ e) hR.ne' p (ball 0 1)
    rwa [abs_of_pos hR] at this

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- For `e ≠ 0` and `q ≠ 0`, the `L^q` norm of `⟪e, ·⟫` on the unit ball is positive: the continuous
function `⟪e, ·⟫` does not vanish on the ball. -/
private theorem eLpNorm_inner_ball_ne_zero {e : E} (he : e ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm (fun x : E ↦ ⟪e, x⟫_ℝ) q (mu.restrict (ball 0 1)) ≠ 0 := by
  intro h0
  have hzero := Measure.eqOn_open_of_ae_eq ((eLpNorm_eq_zero_iff hq).1 h0) isOpen_ball
    (continuous_const.inner continuous_id).continuousOn continuousOn_const
  have hmem : (2 * ‖e‖)⁻¹ • e ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 he)]
    norm_num
  have : (2 * ‖e‖)⁻¹ * ‖e‖ ^ 2 = 0 := by
    simpa [real_inner_smul_right, real_inner_self_eq_norm_sq] using hzero hmem
  simp_all

/-- **Only the Sobolev exponent gives a Sobolev–Poincaré inequality on all balls.** Let `n ≥ 1` be
the dimension, `1 ≤ p ≤ ∞` and `q ≠ 0`. If for some finite `C`, on every ball `B = B(0, R)`, every
`u ∈ W^{1,p}(B)` satisfies `‖u - ⨍_B u‖_{L^q(B)} ≤ C ‖∇u‖_{Lᵖ(B)}`, then `1/q + 1/n = 1/p`. So for
`p > n` no such inequality holds, and for `p < n` only `q = p⋆` is possible. The linear functions
`x ↦ ⟪e, x⟫` already force the exponent. For `u ∈ W^{1,p}(E)` see
`TauCeti.W1p.inv_add_inv_finrank_eq_inv_of_forall_eLpNorm_value_sub_setAverage_le`. -/
theorem W1p.inv_add_inv_finrank_eq_inv_of_forall_ball_eLpNorm_value_sub_setAverage_le
    [Nontrivial E] {q C : ℝ≥0∞} (hq : q ≠ 0) (hC : C ≠ ⊤)
    (h : ∀ R : ℝ, 0 < R → ∀ u : W1p mu ⟨ball (0 : E) R, isOpen_ball⟩ p,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball (0 : E) R, W1p.value u y ∂mu) q
          (mu.restrict (ball 0 R)) ≤
        C * eLpNorm (W1p.gradient u) p (mu.restrict (ball 0 R))) :
    q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set n : ℝ := (finrank ℝ E : ℝ) with hn_def
  have hn : n ≠ 0 := by rw [hn_def]; exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  have : IsFiniteMeasure (mu.restrict (ball (0 : E) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  -- The two sides of the inequality for `u = ⟪e, ·⟫` on `B(0, R)` are `R ^ (1 + n / q) L` and
  -- `R ^ (n / p) G`, with `0 < L < ∞` and `G < ∞`.
  set L := eLpNorm (fun x : E ↦ ⟪e, x⟫_ℝ) q (mu.restrict (ball 0 1))
  set G := eLpNorm (fun _ : E ↦ e) p (mu.restrict (ball 0 1))
  lift C to ℝ≥0 using hC
  have key : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal (R ^ (1 + n / q.toReal)) * L ≤
        C * (ENNReal.ofReal (R ^ (n / p.toReal)) * G) := fun R hR ↦ by
    obtain ⟨u, hL, hG⟩ :=
      exists_w1p_eLpNorm_value_sub_setAverage_eq_and_eLpNorm_gradient_eq (mu := mu) (p := p) e q hR
    rw [Real.rpow_add hR, Real.rpow_one, ENNReal.ofReal_mul hR.le, ← hL, ← hG]
    exact h R hR u
  have hG : G ≠ ⊤ := (memLp_const e).eLpNorm_ne_top
  -- Hence `R ^ θ ≤ C G / L` for every `R > 0`, with `θ = 1 + n / q - n / p`, so `θ = 0`.
  have hθ : 1 + n / q.toReal - n / p.toReal = 0 :=
    Real.eq_zero_of_forall_rpow_le fun R hR ↦
      Real.rpow_sub_le_div_of_ofReal_rpow_mul_le hR (eLpNorm_inner_ball_ne_zero he hq) hG (key R hR)
  -- Back in `ℝ≥0∞`: `1 / q + 1 / n = 1 / p`.
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hn' : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  refine ENNReal.inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv hq hn' hp0 ?_
  rw [ENNReal.toReal_natCast]
  linear_combination n⁻¹ * hθ + (p.toReal⁻¹ - q.toReal⁻¹) * inv_mul_cancel₀ hn

/-- **The Sobolev–Poincaré inequality holds uniformly on balls exactly at the Sobolev exponent.**
Let `n ≥ 1` be the dimension, `1 ≤ p ≤ ∞` and `q ≠ 0, ∞`. There is a finite `C` such that
`‖u - ⨍_B u‖_{L^q(B)} ≤ C ‖∇u‖_{Lᵖ(B)}` for every ball `B` and every `u ∈ W^{1,p}(B)` if and only if
`1/q + 1/n = 1/p`, that is, `p < n` and `q = p⋆`. For `u ∈ W^{1,p}(E)` see
`TauCeti.W1p.exists_forall_eLpNorm_value_sub_setAverage_le_iff`. -/
theorem W1p.exists_forall_ball_eLpNorm_value_sub_setAverage_le_iff [Nontrivial E] {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hq : q ≠ ⊤) :
    (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : E) (R : ℝ) (u : W1p mu ⟨ball c R, isOpen_ball⟩ p),
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in ball c R, W1p.value u y ∂mu) q
          (mu.restrict (ball c R)) ≤
        C * eLpNorm (W1p.gradient u) p (mu.restrict (ball c R))) ↔
      q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ :=
  ⟨fun ⟨_, hC, h⟩ ↦
      W1p.inv_add_inv_finrank_eq_inv_of_forall_ball_eLpNorm_value_sub_setAverage_le hq0 hC
        fun R _ u ↦ h 0 R u,
    fun hexp ↦ ⟨_, ENNReal.ofReal_ne_top, fun _ _ u ↦
      W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset hq hexp subset_rfl u⟩⟩

end Sharpness

end TauCeti
