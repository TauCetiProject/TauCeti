/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.SingularityAnalysis.DeltaDomain

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Complex.HasPrimitives.SimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Singular integration on Δ-domains

Let `g` be holomorphic on a Δ-domain `Δ(φ, R)`, `0 ≤ φ`, with values in a complex normed space,
with `g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)` for a real exponent `A`, and let
`∫₀ᶻ g = ∫₀¹ z g(t z) dt` be its integral along the segment `[0, z]`, which lies in `Δ(φ, R)`
because the domain is star-shaped about `0` (Flajolet–Sedgewick, Theorem VI.9). For `g : ℂ → ℂ`
the integrand `z • g (t * z)` is `z * g (t * z)`; if the space of values is not complete, every
integral is `0` and the estimates below are trivial.

* If `A < -1`, then `∫₀ᶻ g = O(|1 - z| ^ (A + 1))`.
* If `-1 < A`, then `∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))`, and `g` is integrable on `[0, 1]`
  when `φ < π` and `1 ≤ R`.

For `A ≠ -1` these two estimates control the remainder when a singular expansion
`g(z) = ∑ cⱼ (1 - z) ^ αⱼ + h(z)`, `h(z) = O(|1 - z| ^ A)`, is integrated termwise: the integral of
`h` is `O(|1 - z| ^ (A + 1))`, up to the additive constant `∫₀¹ h` when `-1 < A`. This is the
integration counterpart of singular differentiation (`TauCeti.deriv_isBigO_of_isBigO`). No
continuation beyond the unit disc is needed: `R = 1` is allowed. At `A = -1` neither conclusion
holds: `∫₀ᶻ (1 - w)⁻¹ dw = -log (1 - z)` is neither bounded nor convergent as `z → 1`.

The proof follows Flajolet–Sedgewick. On the star-shaped, hence simply connected, open set
`Δ(φ, R)` the holomorphic function `g` has a primitive `G`
(`DifferentiableOn.isExactOn_of_isSimplyConnected`), and `∫₀ᶻ g = G z` when `G 0 = 0`. For `z`
near `1` put `r = |1 - z|`. The arc of the circle `|w - 1| = r` from `z` to the real point `1 - r`
away from the excluded sector lies in `Δ(φ, R)` (`TauCeti.circleMap_mem_deltaDomain`); there
`|g| ≤ C r ^ A`, so by the mean value inequality `|G z - G (1 - r)| ≤ 2π C r ^ (A + 1)`. On the
real segment, `G` is the integral of `g` and `|g(x)| ≤ C (1 - x) ^ A`. For `A < -1`, integrating
from a fixed point `1 - δ` to `1 - r` gives `O(r ^ (A + 1))`, which also absorbs the constant
`G (1 - δ)`. For `-1 < A`, the bound is integrable up to `1`, and
`∫₀¹ g - G (1 - r) = ∫_{1 - r}^1 g = O(r ^ (A + 1))`.

## Main results

* `TauCeti.integral_isBigO_of_isBigO_of_lt_neg_one`: the case `A < -1`.
* `TauCeti.intervalIntegrable_of_isBigO_deltaDomain`: for `-1 < A`, `g` is integrable on
  `[0, 1]`.
* `TauCeti.integral_sub_integral_isBigO_of_isBigO`: the case `-1 < A`.
* `TauCeti.integral_isBigO_of_isBigO`: singular integration, both cases together.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.9, p. 420, proof pp. 421–422.
-/

public section

open Asymptotics Complex Filter Metric Set MeasureTheory
open scoped Real Topology Interval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ R A C ε : ℝ} {g G : ℂ → E}
  {z : ℂ}

/-- A function holomorphic on `Δ(φ, R)`, `0 ≤ φ`, has a primitive there: the domain is open and
star-shaped about `0`, hence simply connected when nonempty. -/
private theorem isExactOn_deltaDomain [CompleteSpace E] (hφ : 0 ≤ φ)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R)) : IsExactOn g (deltaDomain φ R) := by
  rcases (deltaDomain φ R).eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · exact hg.isExactOn_of_isSimplyConnected (isOpen_deltaDomain φ R)
      ((starConvex_deltaDomain hφ).isSimplyConnected h)

/-- A derivative `g = G'` on the open set `Δ(φ, R)` is continuous there, as `G` is holomorphic. -/
private theorem continuousOn_of_hasDerivAt [CompleteSpace E]
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) : ContinuousOn g (deltaDomain φ R) :=
  (DifferentiableOn.deriv (fun w hw ↦ (hG w hw).differentiableAt.differentiableWithinAt)
    (isOpen_deltaDomain φ R)).continuousOn.congr fun w hw ↦ (hG w hw).deriv.symm

/-- The segment integral `∫₀ᶻ g` is the value at `z` of the primitive of `g` vanishing at `0`. -/
private theorem integral_smul_eq [CompleteSpace E] (hstar : StarConvex ℝ 0 (deltaDomain φ R))
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) (hG0 : G 0 = 0)
    (hz : z ∈ deltaDomain φ R) : ∫ t in (0 : ℝ)..1, z • g (t * z) = G z := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • z ∈ deltaDomain φ R := fun t ht ↦ by
    simpa using hstar.smul_mem hz ht.1 ht.2
  have := intervalIntegral.integral_unitInterval_deriv_eq_sub (f := G) (f' := g) (z₀ := 0)
    (z₁ := z) ((continuousOn_of_hasDerivAt hG).comp (by fun_prop) hmem) fun t ht ↦ hG _ (hmem t ht)
  simpa [real_smul, hG0, intervalIntegral.integral_smul] using this

/-- On a real segment in `Δ(φ, R)`, `G` is the integral of its derivative `g`. -/
private theorem sub_eq_integral [CompleteSpace E]
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) {a b : ℝ}
    (hab : ∀ x ∈ uIcc a b, (x : ℂ) ∈ deltaDomain φ R) :
    G b - G a = ∫ x in a..b, g x :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ by simpa [Function.comp_def] using (hG _ (hab x hx)).scomp x ofRealCLM.hasDerivAt)
    ((continuousOn_of_hasDerivAt hG).comp (by fun_prop) hab).intervalIntegrable).symm

omit [NormedSpace ℂ E] in
/-- On the real points of `Δ(φ, R)` within `ε` of `1`, the bound `‖g w‖ ≤ C ‖1 - w‖ ^ A` reads
`‖g x‖ ≤ C (1 - x) ^ A`. -/
private theorem norm_le_mul_one_sub_rpow
    (hbd : ball 1 ε ∩ deltaDomain φ R ⊆ {w | ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖}) {x : ℝ}
    (hxε : 1 - ε < x) (hx1 : x ≤ 1) (hx : (x : ℂ) ∈ deltaDomain φ R) :
    ‖g x‖ ≤ C * (1 - x) ^ A := by
  have hn : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  have : ‖g x‖ ≤ C * ‖‖1 - (x : ℂ)‖ ^ A‖ :=
    hbd ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev, hn]; linarith, hx⟩
  rwa [hn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this

omit [NormedSpace ℂ E] in
/-- The bound `‖g x‖ ≤ C (1 - x) ^ A` holds for almost every `x ∈ (a, 1]` when `1 - ε < a` and the
real points of `(a, 1)` lie in `Δ(φ, R)`. -/
private theorem ae_norm_le_mul_one_sub_rpow
    (hbd : ball 1 ε ∩ deltaDomain φ R ⊆ {w | ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖}) {a : ℝ}
    (ha : 1 - ε < a) (hmem : ∀ x ∈ Ioo a 1, (x : ℂ) ∈ deltaDomain φ R) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioc a 1), ‖g x‖ ≤ C * (1 - x) ^ A := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Measure.ae_ne volume 1] with x hx1 hx
  have hx' : x ∈ Ioo a 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  exact norm_le_mul_one_sub_rpow hbd (ha.trans hx'.1) hx.2 (hmem x hx')

/-- **Arc estimate.** If `G' = g` on `Δ(φ, R)` and `‖g w‖ ≤ C ‖1 - w‖ ^ A` within `ε` of `1`,
then for `z ∈ Δ(φ, R)` with `r = ‖1 - z‖ < ε` the values `G z` and `G (1 - r)` differ by at most
`2π C r ^ (A + 1)`: the two points are joined by an arc of the circle `|w - 1| = r` inside
`Δ(φ, R)`, of length at most `2π r`, on which `‖g‖ ≤ C r ^ A`. -/
private theorem norm_sub_le_of_mem_deltaDomain
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w)
    (hbd : ball 1 ε ∩ deltaDomain φ R ⊆ {w | ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖})
    (hz : z ∈ deltaDomain φ R) (hzε : ‖1 - z‖ < ε) :
    ‖G z - G (1 - ‖1 - z‖)‖ ≤ 2 * π * C * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖z - 1‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1)
  rw [norm_sub_rev 1 z, ← hr] at hzε ⊢
  set θz := arg (z - 1)
  -- Follow the circle from `z` through the side away from the sector, to the angle `±π`.
  set ψ : ℝ := if 0 ≤ θz then π else -π with hψ
  have h1 := neg_pi_lt_arg (z - 1)
  have h2 := arg_le_pi (z - 1)
  have hs : ∀ θ ∈ uIcc θz ψ, |θz| ≤ |θ| ∧ |θ| ≤ π := by
    intro θ hθ
    by_cases h : 0 ≤ θz
    · rw [show ψ = π by simp [hψ, h], uIcc_of_le h2, mem_Icc] at hθ
      rw [abs_of_nonneg h, abs_of_nonneg (h.trans hθ.1)]
      exact hθ
    · rw [show ψ = -π by simp [hψ, h], uIcc_of_ge h1.le, mem_Icc] at hθ
      rw [abs_of_neg (not_le.1 h), abs_of_neg (by linarith [hθ.2])]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hmem : ∀ θ ∈ uIcc θz ψ, circleMap 1 r θ ∈ deltaDomain φ R := fun θ hθ ↦
    circleMap_mem_deltaDomain hz (hs θ hθ).1 (hs θ hθ).2
  -- On the arc, `‖dG‖ = ‖g‖ ≤ C r ^ A`.
  have hL : ∀ θ ∈ uIcc θz ψ, ‖fderiv ℝ G (circleMap 1 r θ)‖ ≤ C * r ^ A := fun θ hθ ↦ by
    have hw : ‖1 - circleMap 1 r θ‖ = r := by
      rw [norm_sub_rev, norm_circleMap_sub_center 1 hr0.le]
    have hb : ‖g (circleMap 1 r θ)‖ ≤ C * ‖‖1 - circleMap 1 r θ‖ ^ A‖ :=
      hbd ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev, hw]; exact hzε, hmem θ hθ⟩
    rw [hw, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)] at hb
    have hGθ := hG _ (hmem θ hθ)
    rwa [hGθ.differentiableAt.fderiv_restrictScalars ℝ, ContinuousLinearMap.norm_restrictScalars,
      ← norm_deriv_eq_norm_fderiv, hGθ.deriv]
  -- The bound at `z` itself forces `0 ≤ C`.
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hr0 A)).1
    ((norm_nonneg _).trans (hL θz left_mem_uIcc))
  have harc := norm_sub_le_of_norm_fderiv_le_circle hr0.le
    (fun θ hθ ↦ (hG _ (hmem θ hθ)).differentiableAt.restrictScalars ℝ) hL
  have hθz : circleMap 1 r θz = z := circleMap_norm_sub_arg_sub 1 z
  have hψ' : circleMap 1 r ψ = 1 - r := by
    rw [hψ]
    split_ifs <;> simp only [circleMap, ofReal_neg, neg_mul, exp_pi_mul_I, exp_neg_pi_mul_I] <;>
      ring
  have hlen : |ψ - θz| ≤ 2 * π := by
    rw [abs_le, hψ]
    split_ifs <;> constructor <;> linarith
  rw [hθz, hψ', norm_sub_rev] at harc
  calc ‖G z - G (1 - r)‖ ≤ C * r ^ A * r * |ψ - θz| := harc
    _ ≤ C * r ^ A * r * (2 * π) := by gcongr
    _ = 2 * π * C * r ^ (A + 1) := by rw [Real.rpow_add_one hr0.ne']; ring

/-- The real segment for `A < -1`: for `0 < r ≤ δ < ε` with `δ ≤ 1`, the primitive changes by at
most `C r ^ (A + 1) / (-(A + 1))` between `1 - δ` and `1 - r`, where `r = ‖1 - z‖`. -/
private theorem norm_sub_le_of_lt_neg_one [CompleteSpace E] (hA : A < -1)
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) {δ : ℝ}
    (hbd : ball 1 ε ∩ deltaDomain φ R ⊆ {w | ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖})
    (hz : z ∈ deltaDomain φ R) (hzδ : ‖1 - z‖ ≤ δ) (hδε : δ < ε) (hδ1 : δ ≤ 1) :
    ‖G (1 - ‖1 - z‖) - G (1 - δ)‖ ≤ C / (-(A + 1)) * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  have hmem : ∀ x ∈ Icc (1 - δ) (1 - r), (x : ℂ) ∈ deltaDomain φ R := fun x hx ↦
    ofReal_mem_deltaDomain_of_abs_le hz (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  -- The bound at `1 - r` forces `0 ≤ C`.
  have hC : 0 ≤ C := by
    have h := norm_le_mul_one_sub_rpow hbd (x := 1 - r) (by linarith) (by linarith)
      (hmem _ ⟨by linarith, le_rfl⟩)
    rw [sub_sub_cancel] at h
    exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hr0 A)).1 ((norm_nonneg _).trans h)
  have hseg := sub_eq_integral hG (a := 1 - δ) (b := 1 - r) fun x hx ↦
    hmem x (by rwa [uIcc_of_le (by linarith)] at hx)
  have hcont : ContinuousOn (fun x : ℝ ↦ C * (1 - x) ^ A) (uIcc (1 - δ) (1 - r)) := by
    refine continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ Or.inl ?_)
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    exact (by linarith [hx.2] : (0 : ℝ) < 1 - x).ne'
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (ae_of_all _ fun x hx ↦ norm_le_mul_one_sub_rpow hbd (by linarith [hx.1])
      (by linarith [hx.2]) (hmem x (Ioc_subset_Icc_self hx)))
    (hcont.intervalIntegrable (μ := volume))
  rw [intervalIntegral.integral_const_mul] at hnorm
  push_cast at hseg
  rw [hseg]
  calc _ ≤ _ := hnorm
    _ ≤ C * (r ^ (A + 1) / -(A + 1)) :=
      mul_le_mul_of_nonneg_left (integral_sub_rpow_le_of_lt_neg_one hA hr0) hC
    _ = C / (-(A + 1)) * r ^ (A + 1) := by ring

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9), for `A < -1`. Let `0 ≤ φ`. If `g`
is holomorphic on `Δ(φ, R)`, with values in a complex normed space, and
`g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)` with `A < -1`, then its integral
`∫₀ᶻ g = ∫₀¹ z g(t z) dt` along the segment `[0, z]` is `O(|1 - z| ^ (A + 1))` as `z → 1` in
`Δ(φ, R)`. -/
theorem integral_isBigO_of_isBigO_of_lt_neg_one (hφ : 0 ≤ φ)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : A < -1) :
    (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z • g (t * z))
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  -- Without completeness every integral is `0`.
  by_cases hE : CompleteSpace E
  swap
  · simpa [intervalIntegral, integral_of_not_completeSpace hE] using isBigO_zero _ _
  obtain ⟨G, hG0, hG⟩ := (isExactOn_deltaDomain hφ hg).with_val_at 0 0
  obtain ⟨C, -, hOC⟩ := hO.exists_pos
  obtain ⟨ε, hε, hbd⟩ := Metric.mem_nhdsWithin_iff.1 hOC.bound
  set δ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine IsBigO.of_bound (2 * π * C + C / (-(A + 1)) + ‖G (1 - δ)‖ / δ ^ (A + 1)) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hδ0)] with z hz hzb
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  rw [integral_smul_eq (starConvex_deltaDomain hφ) hG hG0 hz,
    Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  -- `G (1 - δ)` is a constant, and `δ ^ (A + 1) ≤ r ^ (A + 1)` as `A + 1 < 0`.
  have hconst : ‖G (1 - δ)‖ ≤ ‖G (1 - δ)‖ / δ ^ (A + 1) * r ^ (A + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ0 _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr0 hzb.le (by linarith)) (norm_nonneg _)
  calc ‖G z‖ = ‖(G z - G (1 - r)) + (G (1 - r) - G (1 - δ)) + G (1 - δ)‖ := by
        congr 1; abel
    _ ≤ ‖G z - G (1 - r)‖ + ‖G (1 - r) - G (1 - δ)‖ + ‖G (1 - δ)‖ := norm_add₃_le
    _ ≤ 2 * π * C * r ^ (A + 1) + C / (-(A + 1)) * r ^ (A + 1)
        + ‖G (1 - δ)‖ / δ ^ (A + 1) * r ^ (A + 1) := by
      gcongr
      · exact norm_sub_le_of_mem_deltaDomain hG hbd hz (hzb.trans hδε)
      · exact norm_sub_le_of_lt_neg_one hA hG hbd hz hzb.le hδε
          (min_le_right _ _)
    _ = (2 * π * C + C / (-(A + 1)) + ‖G (1 - δ)‖ / δ ^ (A + 1)) * r ^ (A + 1) := by ring

omit [NormedSpace ℂ E] in
/-- For `-1 < A`, a function `g` continuous on `Δ(φ, R)` with `g(z) = O(|1 - z| ^ A)` as `z → 1`
in `Δ(φ, R)` is integrable on `[0, 1]`, when `φ < π` and `1 ≤ R` so that `[0, 1)` lies in
`Δ(φ, R)`: near `1` it is dominated by the integrable `C (1 - x) ^ A`. -/
theorem intervalIntegrable_of_isBigO_deltaDomain (hφπ : φ < π) (hR : 1 ≤ R)
    (hg : ContinuousOn g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1 := by
  obtain ⟨C, -, hOC⟩ := hO.exists_pos
  obtain ⟨ε, hε, hbd⟩ := Metric.mem_nhdsWithin_iff.1 hOC.bound
  have hreal : ∀ x : ℝ, 0 ≤ x → x < 1 → (x : ℂ) ∈ deltaDomain φ R := fun x h0 h1 ↦
    ofReal_mem_deltaDomain hφπ h1 (by rw [abs_of_nonneg h0]; linarith)
  -- Split `[0, 1]` at a point `a` with `1 - ε < a < 1`.
  set a := max 0 (1 - ε / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  have haε : 1 - ε < a := (by linarith : 1 - ε < 1 - ε / 2).trans_le (le_max_right _ _)
  refine IntervalIntegrable.trans (b := a) ?_ ?_
  · refine ContinuousOn.intervalIntegrable (hg.comp (by fun_prop) fun x hx ↦ ?_)
    rw [uIcc_of_le ha0, mem_Icc] at hx
    exact hreal x hx.1 (by linarith [hx.2])
  · refine intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_left hA ha1.le ?_
      (ae_norm_le_mul_one_sub_rpow hbd haε fun x hx ↦ hreal x (by linarith [hx.1]) hx.2)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (hg.comp (by fun_prop) fun x (hx : x ∈ Ioo a 1) ↦
      hreal x (by linarith [hx.1]) hx.2).aestronglyMeasurable measurableSet_Ioo

/-- The real segment for `-1 < A`: if `g` is integrable on `[0, 1]` and `G' = g` on `Δ(φ, R)`
with `G 0 = 0`, then `∫₀¹ g` and `G (1 - r)`, `r = ‖1 - z‖ < ε`, differ by at most
`C r ^ (A + 1) / (A + 1)`, the bound on the tail `∫_{1 - r}^1 g`. -/
private theorem norm_integral_sub_le_of_neg_one_lt [CompleteSpace E] (hA : -1 < A)
    (hR : 1 ≤ R) (hint : IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1)
    (hG : ∀ w ∈ deltaDomain φ R, HasDerivAt G (g w) w) (hG0 : G 0 = 0)
    (hbd : ball 1 ε ∩ deltaDomain φ R ⊆ {w | ‖g w‖ ≤ C * ‖‖1 - w‖ ^ A‖})
    (hz : z ∈ deltaDomain φ R) (hzε : ‖1 - z‖ < ε) (hz1 : ‖1 - z‖ ≤ 1) :
    ‖(∫ t in (0 : ℝ)..1, g t) - G (1 - ‖1 - z‖)‖ ≤ C / (A + 1) * ‖1 - z‖ ^ (A + 1) := by
  set r := ‖1 - z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hφπ : φ < π := (mem_deltaDomain.1 hz).2.2.trans_le (abs_arg_le_pi _)
  have hseg := sub_eq_integral hG (a := 0) (b := 1 - r) fun x hx ↦ by
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    exact ofReal_mem_deltaDomain_of_abs_le hz (by rw [abs_of_nonneg hx.1]; exact hx.2)
  push_cast at hseg
  rw [hG0, sub_zero] at hseg
  have htail : (∫ x in (0 : ℝ)..1, g x) - ∫ x in (0 : ℝ)..(1 - r), g x =
      ∫ x in (1 - r)..1, g x :=
    intervalIntegral.integral_interval_sub_left hint (hint.mono_set (uIcc_subset_uIcc
      left_mem_uIcc (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith, by linarith⟩)))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left hA
    (by linarith : 1 - r ≤ 1) (ae_norm_le_mul_one_sub_rpow hbd (by linarith) fun x hx ↦
      ofReal_mem_deltaDomain hφπ hx.2 (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]))
  rw [sub_sub_cancel] at hnorm
  rw [hseg, htail]
  exact hnorm.trans_eq (by ring)

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9), for `-1 < A`. Let `0 ≤ φ`. If
`g` is holomorphic on `Δ(φ, R)`, with values in a complex normed space, and
`g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)` with `-1 < A`, then its integral
`∫₀ᶻ g = ∫₀¹ z g(t z) dt` along the segment `[0, z]` satisfies
`∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))` as `z → 1` in `Δ(φ, R)`. When `1` is in the closure of
`Δ(φ, R)`, that is for `φ < π` and `1 ≤ R`, the function `g` is integrable on `[0, 1]`
(`TauCeti.intervalIntegrable_of_isBigO_deltaDomain`); otherwise the filter is trivial and the
statement holds vacuously. -/
theorem integral_sub_integral_isBigO_of_isBigO (hφ : 0 ≤ φ)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) (hA : -1 < A) :
    (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z • g (t * z)) - ∫ t in (0 : ℝ)..1, g t)
      =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1) := by
  -- Without completeness every integral is `0`.
  by_cases hE : CompleteSpace E
  swap
  · simpa [intervalIntegral, integral_of_not_completeSpace hE] using isBigO_zero _ _
  -- For `π ≤ φ` the domain is empty, and for `R < 1` it stays away from `1`.
  by_cases hφR : φ < π ∧ 1 ≤ R
  swap
  · refine IsBigO.of_bound 0 ?_
    rcases not_and_or.1 hφR with hφπ | hR
    · rw [deltaDomain_eq_empty (not_lt.1 hφπ), nhdsWithin_empty]
      exact eventually_bot
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (sub_pos.2 (not_le.1 hR)))] with z hz hzb
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hzb
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith [(mem_deltaDomain.1 hz).1]
  obtain ⟨hφπ, hR⟩ := hφR
  obtain ⟨G, hG0, hG⟩ := (isExactOn_deltaDomain hφ hg).with_val_at 0 0
  obtain ⟨C, -, hOC⟩ := hO.exists_pos
  obtain ⟨ε, hε, hbd⟩ := Metric.mem_nhdsWithin_iff.1 hOC.bound
  have hint := intervalIntegrable_of_isBigO_deltaDomain hφπ hR hg.continuousOn hO hA
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  refine IsBigO.of_bound (2 * π * C + C / (A + 1)) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) hδ0)] with z hz hzb
  rw [mem_ball, dist_eq_norm, norm_sub_rev, lt_min_iff] at hzb
  set r := ‖1 - z‖
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (mem_deltaDomain.1 hz).2.1.symm)
  rw [integral_smul_eq (starConvex_deltaDomain hφ) hG hG0 hz,
    Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc ‖G z - ∫ t in (0 : ℝ)..1, g t‖
        = ‖(G z - G (1 - r)) - ((∫ t in (0 : ℝ)..1, g t) - G (1 - r))‖ := by
        congr 1; abel
    _ ≤ ‖G z - G (1 - r)‖ + ‖(∫ t in (0 : ℝ)..1, g t) - G (1 - r)‖ := norm_sub_le _ _
    _ ≤ 2 * π * C * r ^ (A + 1) + C / (A + 1) * r ^ (A + 1) := by
      gcongr
      · exact norm_sub_le_of_mem_deltaDomain hG hbd hz hzb.1
      · exact norm_integral_sub_le_of_neg_one_lt hA hR hint hG hG0 hbd hz
          hzb.1 hzb.2.le
    _ = (2 * π * C + C / (A + 1)) * r ^ (A + 1) := by ring

/-- **Singular integration** (Flajolet–Sedgewick, Theorem VI.9). Let `0 ≤ φ < π` and `1 ≤ R`,
and let `g` be holomorphic on `Δ(φ, R)`, with values in a complex normed space, with
`g(z) = O(|1 - z| ^ A)` as `z → 1` in `Δ(φ, R)`, and write `∫₀ᶻ g = ∫₀¹ z g(t z) dt` for its
integral along the segment `[0, z]`.
* If `A < -1`, then `∫₀ᶻ g = O(|1 - z| ^ (A + 1))`.
* If `-1 < A`, then `g` is integrable on `[0, 1]` and `∫₀ᶻ g - ∫₀¹ g = O(|1 - z| ^ (A + 1))`.

Both as `z → 1` in `Δ(φ, R)`. This bundles `TauCeti.integral_isBigO_of_isBigO_of_lt_neg_one`,
`TauCeti.intervalIntegrable_of_isBigO_deltaDomain` and
`TauCeti.integral_sub_integral_isBigO_of_isBigO`. For `g : ℂ → ℂ` the integrand `z • g (t * z)`
is `z * g (t * z)`. -/
theorem integral_isBigO_of_isBigO (hφ : 0 ≤ φ) (hφπ : φ < π) (hR : 1 ≤ R)
    (hg : DifferentiableOn ℂ g (deltaDomain φ R))
    (hO : g =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ A) :
    (A < -1 → (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, z • g (t * z))
        =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1)) ∧
    (-1 < A → IntervalIntegrable (fun t : ℝ ↦ g t) volume 0 1 ∧
      (fun z : ℂ ↦ (∫ t in (0 : ℝ)..1, z • g (t * z)) - ∫ t in (0 : ℝ)..1, g t)
        =O[𝓝[deltaDomain φ R] 1] fun z ↦ ‖1 - z‖ ^ (A + 1)) :=
  ⟨integral_isBigO_of_isBigO_of_lt_neg_one hφ hg hO, fun hA ↦
    ⟨intervalIntegrable_of_isBigO_deltaDomain hφπ hR hg.continuousOn hO hA,
      integral_sub_integral_isBigO_of_isBigO hφ hg hO hA⟩⟩

end TauCeti
