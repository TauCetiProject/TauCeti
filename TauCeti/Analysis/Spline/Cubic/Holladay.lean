/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.Cubic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Holladay's identity and the minimum curvature of cubic splines

Let `s` be a cubic spline on increasing breakpoints `a = x 0 < ⋯ < x n = b` and let `f` be a
function of the class `K²[a, b]` that agrees with `s` at the breakpoints. Holladay's identity
(Stoer–Bulirsch, (2.4.1.4)) is
`∫ (f'' − s'')² = ∫ f''² − ∫ s''² − 2 [(f' − s') s'']_a^b`.
On each piece `[x i, x (i + 1)]` one integration by parts gives
`∫ (f'' − s'') s'' = [(f' − s') s''] − s''' ∫ (f' − s')`. By the fundamental theorem of
calculus the last integral is `[f − s] = 0`, and the boundary terms telescope because `s''`
is continuous. The integration by
parts is Mathlib's for absolutely continuous functions, so `f''` need only exist almost
everywhere.

Under the natural end condition, under the periodic one with `f'(a) = f'(b)`, and under the
complete one with the slopes of `f`, the boundary term vanishes, so `∫ s''² ≤ ∫ f''²`, with equality
only for `f = s` on `[a, b]` (Stoer–Bulirsch, (2.4.1.5)). So the natural interpolating spline has
the least bending energy among all interpolants of class `K²`. The complete one has the least among
the interpolants with the same slopes at `a` and `b` as the spline, and the periodic one among the
interpolants with `f'(a) = f'(b)`. The periodic end condition here is `s'(a) = s'(b)` and
`s''(a) = s''(b)`, without a condition on the values.

## Main statements

* `TauCeti.bendingEnergy_sub_cubicSpline`: Holladay's identity.
* `TauCeti.bendingEnergy_cubicSpline_le`: the minimum curvature property under each of the three end
  conditions, with its equality case.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (2.4.1.5) and its proof, pp. 99–100.
* C. de Boor, *A Practical Guide to Splines*, rev. ed., Springer, 2001, Chapter V.

The natural-spline case for globally `C²` functions is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/SplinesAndKernels/CubicSplines.lean`.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Interval Topology

namespace TauCeti

/-- Almost every point of `Ι a b`, for `a < b`, lies in `Ioo a b`. -/
private theorem ae_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∀ᵐ y ∂volume, y ∈ Ι a b → y ∈ Ioo a b := by
  rw [uIoc_of_le hab.le]
  filter_upwards [(Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mem_iff] with y hy
  exact hy.mpr

/-- Almost everywhere in the interior, `f' - s'` has derivative `f'' - s''`. -/
private theorem ae_hasDerivAt_derivWithin_sub {a b : ℝ} {f s : ℝ → ℝ} (hf : IsK2 a b f)
    (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    ∀ᵐ y ∂volume, y ∈ Ioo a b →
      HasDerivAt (derivWithin f (Icc a b) - derivWithin s (Icc a b))
        (deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) y := by
  filter_upwards [hf.absolutelyContinuous.ae_differentiableAt] with y hd hy
  exact ((hd (Icc_subset_uIcc (Ioo_subset_Icc_self hy))).hasDerivAt.sub
    (by
      simpa only [iteratedDerivWithin_one] using
        hs.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num)
          (Icc_mem_nhds hy.1 hy.2)))

/-- Almost everywhere in `[a, b]`, the second derivative of `f - s` is `f'' - s''`. -/
private theorem ae_deriv_derivWithin_sub {a b : ℝ} {f s : ℝ → ℝ} (hab : a < b) (hf : IsK2 a b f)
    (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    ∀ᵐ y ∂volume, y ∈ Ι a b → y ∈ Ioo a b ∧ deriv (derivWithin (f - s) (Icc a b)) y =
      deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y := by
  filter_upwards [ae_mem_Ioo hab, ae_hasDerivAt_derivWithin_sub hf hs] with y hy hd hyI
  have hy' := hy hyI
  refine ⟨hy', ?_⟩
  have hev : derivWithin (f - s) (Icc a b) =ᶠ[𝓝 y]
      derivWithin f (Icc a b) - derivWithin s (Icc a b) := by
    filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with z hz
    exact derivWithin_sub (hf.contDiffOn.differentiableOn (by norm_num) z (Ioo_subset_Icc_self hz))
      (hs.differentiableOn (by norm_num) z (Ioo_subset_Icc_self hz))
  rw [hev.deriv_eq]
  exact (hd hy').deriv

/-- The second derivative within `[a, b]` of a `C²` function is continuous on `[a, b]`. -/
private theorem continuousOn_iteratedDerivWithin_two {a b : ℝ} {s : ℝ → ℝ} (hab : a < b)
    (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    ContinuousOn (iteratedDerivWithin 2 s (Icc a b)) (uIcc a b) := by
  rw [uIcc_of_le hab.le]
  exact hs.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)

/-- The integrand `(f'' - s'') s''` of Holladay's identity is integrable. -/
private theorem intervalIntegrable_sub_mul {a b : ℝ} {f s : ℝ → ℝ} (hab : a < b)
    (hf : IsK2 a b f) (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    IntervalIntegrable (fun y => (deriv (derivWithin f (Icc a b)) y -
      iteratedDerivWithin 2 s (Icc a b) y) * iteratedDerivWithin 2 s (Icc a b) y) volume a b :=
  (hf.absolutelyContinuous.intervalIntegrable_deriv.sub
    (continuousOn_iteratedDerivWithin_two hab hs).intervalIntegrable).mul_continuousOn
    (continuousOn_iteratedDerivWithin_two hab hs)

/-- The bending energy of `f - s` is `∫ (f'' - s'')²`. -/
private theorem bendingEnergy_sub_eq_integral {a b : ℝ} {f s : ℝ → ℝ} (hab : a < b)
    (hf : IsK2 a b f) (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    bendingEnergy a b (f - s) = ∫ y in a..b,
      (deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) ^ 2 := by
  rw [bendingEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_deriv_derivWithin_sub hab hf hs] with y hy hyI
  rw [(hy hyI).2]

/-- Expansion of `∫ (f'' - s'')²`, with the integrability of `(f'' - s'')²`. -/
private theorem integral_sub_sq {a b : ℝ} {f s : ℝ → ℝ} (hab : a < b) (hf : IsK2 a b f)
    (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    IntervalIntegrable (fun y => (deriv (derivWithin f (Icc a b)) y -
        iteratedDerivWithin 2 s (Icc a b) y) ^ 2) volume a b ∧
      ∫ y in a..b, (deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) ^ 2 =
        bendingEnergy a b f - (∫ y in a..b, iteratedDerivWithin 2 s (Icc a b) y ^ 2) -
          2 * ∫ y in a..b, (deriv (derivWithin f (Icc a b)) y -
            iteratedDerivWithin 2 s (Icc a b) y) * iteratedDerivWithin 2 s (Icc a b) y := by
  have hsq (y : ℝ) : (deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) ^ 2 =
      deriv (derivWithin f (Icc a b)) y ^ 2 - iteratedDerivWithin 2 s (Icc a b) y ^ 2 -
        2 * ((deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) *
          iteratedDerivWithin 2 s (Icc a b) y) := by ring
  have hS2sq : IntervalIntegrable (fun y => iteratedDerivWithin 2 s (Icc a b) y ^ 2) volume a b :=
    ((continuousOn_iteratedDerivWithin_two hab hs).pow 2).intervalIntegrable
  have hi := (hf.intervalIntegrable_sq.sub hS2sq).sub
    ((intervalIntegrable_sub_mul hab hf hs).const_mul 2)
  simp_rw [hsq]
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_sq.sub hS2sq)
      ((intervalIntegrable_sub_mul hab hf hs).const_mul 2),
    intervalIntegral.integral_sub hf.intervalIntegrable_sq hS2sq,
    intervalIntegral.integral_const_mul, bendingEnergy_def]

/-- One piece of Holladay's identity: on `[c, d] ⊆ [a, b]`, where `s` is a cubic polynomial and
`f = s` at both ends, `∫ (f'' - s'') s'' = [(f' - s') s'']_c^d`. -/
private theorem integral_piece {a b c d : ℝ} {f s : ℝ → ℝ} {p : ℝ[X]}
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (hp : p.natDegree ≤ 3) (hf : IsK2 a b f)
    (hs : ContDiffOn ℝ 2 s (Icc a b))
    (hS2 : EqOn (iteratedDerivWithin 2 s (Icc a b)) (fun y => p.derivative.derivative.eval y)
      (Icc c d)) (hc : f c = s c) (hd : f d = s d) :
    ∫ y in c..d, (deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y) *
        iteratedDerivWithin 2 s (Icc a b) y =
      (derivWithin f (Icc a b) d - derivWithin s (Icc a b) d) *
          iteratedDerivWithin 2 s (Icc a b) d -
        (derivWithin f (Icc a b) c - derivWithin s (Icc a b) c) *
          iteratedDerivWithin 2 s (Icc a b) c := by
  obtain ⟨k, hk⟩ : ∃ k, p.derivative.derivative.derivative = C k :=
    ⟨_, eq_C_of_natDegree_le_zero (by
      have h₀ := natDegree_derivative_le p
      have h₁ := natDegree_derivative_le p.derivative
      have h₂ := natDegree_derivative_le p.derivative.derivative
      omega)⟩
  set q := p.derivative.derivative
  have hac : a ≤ c := (hsub (left_mem_Icc.2 hcd.le)).1
  have hdb : d ≤ b := (hsub (right_mem_Icc.2 hcd.le)).2
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  have hcI : uIcc c d ⊆ Icc a b := by rwa [uIcc_of_le hcd.le]
  have hS1 : ContDiffOn ℝ 1 (derivWithin s (Icc a b)) (Icc a b) :=
    hs.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hg := (hf.absolutelyContinuous.mono (uIcc_of_le hab.le ▸ hcI)).sub
    (hS1.mono hcI).absolutelyContinuousOnInterval
  have hq : ContDiff ℝ 1 (fun y => q.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using q.contDiff_aeval (𝕜 := ℝ) 1
  -- The integral of `f' - s'` over the piece is `[f - s]_c^d = 0`.
  have hint : ∫ y in c..d, (derivWithin f (Icc a b) - derivWithin s (Icc a b)) y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le (f := f - s)
      ((hf.contDiffOn.continuousOn.sub hs.continuousOn).mono (hsub)) (fun y hy => ?_)
      hg.continuousOn.intervalIntegrable]
    · simp [hc, hd]
    · have hy' : y ∈ Ioo a b := ⟨hac.trans_lt hy.1, hy.2.trans_le hdb⟩
      exact ((hf.contDiffOn.differentiableOn (by norm_num) y
        (Ioo_subset_Icc_self hy')).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy'.1 hy'.2)).sub
        ((hs.differentiableOn (by norm_num) y
          (Ioo_subset_Icc_self hy')).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy'.1 hy'.2))
  have hparts := hq.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hg
  have hlast : ∫ y in c..d, deriv (fun y => q.eval y) y *
      (derivWithin f (Icc a b) - derivWithin s (Icc a b)) y = 0 := by
    simp_rw [Polynomial.deriv, hk, eval_C]
    rw [intervalIntegral.integral_const_mul, hint, mul_zero]
  rw [hlast, sub_zero] at hparts
  have he₁ : q.eval d = iteratedDerivWithin 2 s (Icc a b) d := (hS2 (right_mem_Icc.2 hcd.le)).symm
  have he₂ : q.eval c = iteratedDerivWithin 2 s (Icc a b) c := (hS2 (left_mem_Icc.2 hcd.le)).symm
  refine (intervalIntegral.integral_congr_ae ?_).trans (hparts.trans ?_)
  · filter_upwards [ae_mem_Ioo hcd, ae_hasDerivAt_derivWithin_sub hf hs] with y hyc hd hyI
    have hyo := hyc hyI
    have hy' : y ∈ Ioo a b := ⟨hac.trans_lt hyo.1, hyo.2.trans_le hdb⟩
    have hder : deriv (derivWithin f (Icc a b) - derivWithin s (Icc a b)) y =
        deriv (derivWithin f (Icc a b)) y - iteratedDerivWithin 2 s (Icc a b) y :=
      (hd hy').deriv
    rw [hder, hS2 (Ioo_subset_Icc_self hyo)]
    ring
  · simp only [Pi.sub_apply, he₁, he₂]
    ring

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {f s : ℝ → ℝ}

/-- The sum of the pieces of Holladay's identity:
`∫_a^b (f'' - s'') s'' = [(f' - s') s'']_a^b`. -/
private theorem integral_sub_mul_eq (hx : StrictMono x) (hn : 0 < n)
    (hf : IsK2 (x 0) (x (Fin.last n)) f) (hs : IsCubicSpline x s)
    (hfs : ∀ i, f (x i) = s (x i)) :
    ∫ y in x 0..x (Fin.last n),
        (deriv (derivWithin f (Icc (x 0) (x (Fin.last n)))) y -
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) y) *
        iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) y =
      (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)) -
          derivWithin s (Icc (x 0) (x (Fin.last n))) (x (Fin.last n))) *
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)) -
        (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0) -
          derivWithin s (Icc (x 0) (x (Fin.last n))) (x 0)) *
          iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x 0) := by
  set D := Icc (x 0) (x (Fin.last n))
  have hab : x 0 < x (Fin.last n) := hx.zero_lt_last hn
  let A (i : ℕ) := x ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let G (y : ℝ) := (derivWithin f D y - derivWithin s D y) * iteratedDerivWithin 2 s D y
  have hint := intervalIntegrable_sub_mul hab hf hs.contDiffOn
  have hA (i : ℕ) : A i ∈ uIcc (x 0) (x (Fin.last n)) := by
    rw [uIcc_of_le hab.le]
    exact ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩
  have hcell (i : ℕ) (hi : i < n) : (∫ y in A i..A (i + 1), (deriv (derivWithin f D) y -
      iteratedDerivWithin 2 s D y) * iteratedDerivWithin 2 s D y) = G (A (i + 1)) - G (A i) := by
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨p, hp, he⟩ := hs.exists_eq_eval j
    have hA₁ : A i = x j.castSucc := by
      apply congrArg x
      ext
      simp [j, min_eq_left hi.le]
    have hA₂ : A (i + 1) = x j.succ := by
      apply congrArg x
      ext
      simp [j, min_eq_left (Nat.succ_le_of_lt hi)]
    rw [hA₁, hA₂]
    exact integral_piece (hx j.castSucc_lt_succ) (hx.monotone.Icc_castSucc_succ_subset j) hp
      hf hs.contDiffOn (hs.eqOn_iteratedDerivWithin_two hx j he) (hfs _) (hfs _)
  have hA₀ : A 0 = x 0 := by
    apply congrArg x
    ext
    simp
  have hAₙ : A n = x (Fin.last n) := by
    apply congrArg x
    ext
    simp
  calc _ = ∑ i ∈ Finset.range n, ∫ y in A i..A (i + 1), (deriv (derivWithin f D) y -
          iteratedDerivWithin 2 s D y) * iteratedDerivWithin 2 s D y := by
        rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ =>
          hint.mono_set (uIcc_subset_uIcc (hA i) (hA (i + 1))), hA₀, hAₙ]
    _ = G (A n) - G (A 0) := by
      rw [Finset.sum_congr rfl fun i hi => hcell i (Finset.mem_range.mp hi),
        Finset.sum_range_sub fun i => G (A i)]
    _ = _ := by rw [hA₀, hAₙ]

/-- **Holladay's identity** (Stoer–Bulirsch, (2.4.1.4)). For `f` of class `K²[a, b]` and a cubic
spline `s` on the breakpoints `a = x 0 < ⋯ < x n = b` that agrees with `f` at the breakpoints,
`∫ (f'' - s'')² = ∫ f''² - ∫ s''² - 2 [(f' - s') s'']_a^b`. -/
theorem bendingEnergy_sub_cubicSpline (hx : StrictMono x) (hf : IsK2 (x 0) (x (Fin.last n)) f)
    (hs : IsCubicSpline x s) (hfs : ∀ i, f (x i) = s (x i)) :
    bendingEnergy (x 0) (x (Fin.last n)) (f - s) =
      bendingEnergy (x 0) (x (Fin.last n)) f - bendingEnergy (x 0) (x (Fin.last n)) s -
        2 * ((derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)) -
              derivWithin s (Icc (x 0) (x (Fin.last n))) (x (Fin.last n))) *
            iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)) -
          (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0) -
              derivWithin s (Icc (x 0) (x (Fin.last n))) (x 0)) *
            iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bendingEnergy_def]
  have hab : x 0 < x (Fin.last n) := hx.zero_lt_last hn
  rw [bendingEnergy_sub_eq_integral hab hf hs.contDiffOn,
    (integral_sub_sq hab hf hs.contDiffOn).2, integral_sub_mul_eq hx hn hf hs hfs,
    bendingEnergy_eq_integral hab hs.contDiffOn]

/-- If the bending energy of `f - s` vanishes, then `f = s` on `[a, b]`: `f' - s'` is absolutely
continuous with derivative `0` almost everywhere, hence constant, and `f - s` vanishes at `a` and
`b`. -/
private theorem eqOn_of_bendingEnergy_sub_eq_zero (hx : StrictMono x)
    (hf : IsK2 (x 0) (x (Fin.last n)) f) (hs : IsCubicSpline x s) (hfs : ∀ i, f (x i) = s (x i))
    (h0 : bendingEnergy (x 0) (x (Fin.last n)) (f - s) = 0) :
    EqOn f s (Icc (x 0) (x (Fin.last n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact hfs _
  have hab : x 0 < x (Fin.last n) := hx.zero_lt_last hn
  set D := Icc (x 0) (x (Fin.last n))
  rw [bendingEnergy_sub_eq_integral hab hf hs.contDiffOn] at h0
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (Eventually.of_forall fun y => sq_nonneg _) (integral_sub_sq hab hf hs.contDiffOn).1).1 h0
  have hS1 : ContDiffOn ℝ 1 (derivWithin s D) D :=
    hs.contDiffOn.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hg := hf.absolutelyContinuous.sub
    (hS1.mono (uIcc_of_le hab.le).subset).absolutelyContinuousOnInterval
  have hae' : ∀ᵐ y, y ∈ uIcc (x 0) (x (Fin.last n)) →
      HasDerivAt (derivWithin f D - derivWithin s D) 0 y := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    have hne : ∀ᵐ y ∂volume, y ≠ x 0 := by simp [ae_iff]
    filter_upwards [hae, ae_mem_Ioo hab, ae_hasDerivAt_derivWithin_sub hf hs.contDiffOn, hne]
      with y h1 h2 h3 h4 hy
    have hyI : y ∈ Ioc (x 0) (x (Fin.last n)) := by
      rw [uIcc_of_le hab.le] at hy
      exact ⟨lt_of_le_of_ne hy.1 (Ne.symm h4), hy.2⟩
    have hyo := h2 (by rwa [uIoc_of_le hab.le])
    have hz : deriv (derivWithin f D) y - iteratedDerivWithin 2 s D y = 0 := by
      have h := h1 hyI
      simp only [Pi.zero_apply] at h
      exact (pow_eq_zero_iff two_ne_zero).1 h
    have h := h3 hyo
    rwa [hz] at h
  obtain ⟨C, hC⟩ := hg.const_of_ae_hasDerivAt_zero hae'
  simp only [D, Pi.sub_apply] at hC
  have hder (y : ℝ) (hy : y ∈ Ioo (x 0) (x (Fin.last n))) :
      HasDerivAt (f - s) C y := by
    have hd := ((hf.contDiffOn.differentiableOn (by norm_num) y
      (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2)).sub
      ((hs.contDiffOn.differentiableOn (by norm_num) y
        (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    rwa [hC y (Icc_subset_uIcc (Ioo_subset_Icc_self hy))] at hd
  obtain ⟨_, _, hC0⟩ := exists_hasDerivAt_eq_zero hab
    (hf.contDiffOn.continuousOn.sub hs.contDiffOn.continuousOn)
    (by simp only [Pi.sub_apply, hfs, sub_self]) hder
  exact eq_of_derivWithin_eq (hf.contDiffOn.differentiableOn (by norm_num))
    (hs.contDiffOn.differentiableOn (by norm_num))
    (fun y hy => sub_eq_zero.mp ((hC y (Icc_subset_uIcc (Ico_subset_Icc_self hy))).trans hC0))
    (hfs 0)

/-- **Minimum curvature of interpolating cubic splines** (Stoer–Bulirsch, (2.4.1.5)). Let `s` be
a cubic spline on `a = x 0 < ⋯ < x n = b` that agrees with `f ∈ K²[a, b]` at the breakpoints and
is natural, or periodic with `f'(a) = f'(b)`, or complete with the slopes of `f`. Then
`∫ (f'' - s'')² = ∫ f''² - ∫ s''²`, so `∫ s''² ≤ ∫ f''²`, with equality only for `f = s` on
`[a, b]`. -/
theorem bendingEnergy_cubicSpline_le (hx : StrictMono x) (hf : IsK2 (x 0) (x (Fin.last n)) f)
    (hs : IsCubicSpline x s) (hfs : ∀ i, f (x i) = s (x i))
    (hend : EndCondition.natural.Holds (x 0) (x (Fin.last n)) s ∨
      (EndCondition.periodic.Holds (x 0) (x (Fin.last n)) s ∧
        derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0) =
          derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n))) ∨
      (EndCondition.complete (derivWithin f (Icc (x 0) (x (Fin.last n))) (x 0))
        (derivWithin f (Icc (x 0) (x (Fin.last n))) (x (Fin.last n)))).Holds
          (x 0) (x (Fin.last n)) s) :
    bendingEnergy (x 0) (x (Fin.last n)) (f - s) =
        bendingEnergy (x 0) (x (Fin.last n)) f - bendingEnergy (x 0) (x (Fin.last n)) s ∧
      bendingEnergy (x 0) (x (Fin.last n)) s ≤ bendingEnergy (x 0) (x (Fin.last n)) f ∧
      (bendingEnergy (x 0) (x (Fin.last n)) s = bendingEnergy (x 0) (x (Fin.last n)) f ↔
        EqOn f s (Icc (x 0) (x (Fin.last n)))) := by
  have hid : bendingEnergy (x 0) (x (Fin.last n)) (f - s) =
      bendingEnergy (x 0) (x (Fin.last n)) f - bendingEnergy (x 0) (x (Fin.last n)) s := by
    rw [bendingEnergy_sub_cubicSpline hx hf hs hfs]
    rcases hend with h | ⟨h, h'⟩ | h
    · rw [EndCondition.holds_natural] at h
      rw [h.1, h.2]
      ring
    · rw [EndCondition.holds_periodic] at h
      rw [h.1, h.2, h']
      ring
    · rw [EndCondition.holds_complete] at h
      rw [h.1, h.2]
      ring
  have hab : x 0 ≤ x (Fin.last n) := hx.monotone (Fin.zero_le _)
  have hnn := bendingEnergy_nonneg hab (f - s)
  refine ⟨hid, by linarith, ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · exact eqOn_of_bendingEnergy_sub_eq_zero hx hf hs hfs (by linarith)
  · have h0 : bendingEnergy (x 0) (x (Fin.last n)) (f - s) = 0 := by
      rw [bendingEnergy_def]
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      rcases hab.eq_or_lt with hab' | hab'
      · simp [hab']
      filter_upwards [ae_mem_Ioo hab'] with y hy hyI
      have hy' := hy hyI
      have hev : derivWithin (f - s) (Icc (x 0) (x (Fin.last n))) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy'.1 hy'.2] with z hz
        have hzD := Ioo_subset_Icc_self hz
        rw [derivWithin_sub (hf.contDiffOn.differentiableOn (by norm_num) z hzD)
          (hs.contDiffOn.differentiableOn (by norm_num) z hzD), derivWithin_congr heq (heq hzD),
          sub_self]
      simp [hev.deriv_eq]
    linarith

end TauCeti
