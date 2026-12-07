/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.IntervalCases
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
/-!
# The coherence constant from the path-graph index and its Szegő limit

The coherence constant `C_N(d)` expressed directly in terms of the largest adjacency eigenvalue
`λ₁(P_d) = (SimpleGraph.pathGraph d).largestEigenvalue = 2 cos (π / (d + 1))` (`GraphSpectra §2.6,
§3.4`), together with its excess `geometricGap d = C_N(d) − 1`.

Here `d` is the number of positions, and every system in the family is finite. The limit `d → ∞`
means `d` large: a limit of finite systems, never an infinite or unbounded system at `d = ∞`.

1. **Positivity** (`geometricGap_pos_of_four_le`): `geometricGap d > 0` for `d ≥ 4`; `d = 4, 5`
   in closed form, `d ≥ 6` by certified Taylor bounds and `Real.pi_gt_d2`, `Real.pi_lt_d2`.
2. **Szegő limit** (`tendsto_CoherenceConstant`): `C_N(d) → C_N^∞ = √(π²/3 − 2)` along
   `atTop`, a limit of the finite spaces, not a space at `d = ∞`;
   `deltaInf = C_N^∞ − 1 > 0` since `π > 3`.

## Main results

- `TauCeti.Coherence.pathLargestEigenvalue_eq` : `λ₁(P_d) = 2 cos (π / (d + 1))` for `0 < d`.
- `TauCeti.Coherence.tendsto_CoherenceConstant` : `C_N(d) → √(π²/3 − 2)`.
- `TauCeti.Coherence.deltaInf_pos` : `δ_∞ > 0`.
- `TauCeti.Coherence.geometricGap_pos_of_four_le` : `C_N(d) > 1` for `d ≥ 4`.
-/

@[expose] public noncomputable section

open Real
open Filter
open scoped Topology

namespace TauCeti.Coherence

/-! ## Closed form and limit -/

/-- `N = d + 1` as a real number. -/
noncomputable def Nreal (d : ℕ) : ℝ := (d : ℝ) + 1

/-- The fundamental angle `θ_d = π/(d+1)`. -/
noncomputable def theta (d : ℕ) : ℝ := π / Nreal d

/-- Largest adjacency eigenvalue `λ₁(P_d)` of the `d`-vertex path graph (`0` if `d = 0`). -/
noncomputable def pathLargestEigenvalue (d : ℕ) : ℝ :=
  if h : 0 < d then
    letI : Nonempty (Fin d) := ⟨⟨0, h⟩⟩
    (SimpleGraph.pathGraph d).largestEigenvalue
  else 0

/-- For `0 < d`, `pathLargestEigenvalue d = 2 * cos (π / (d + 1))`
(`SimpleGraph.largestEigenvalue_pathGraph`). -/
theorem pathLargestEigenvalue_eq {d : ℕ} (hd : 0 < d) :
    pathLargestEigenvalue d = 2 * Real.cos (theta d) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold pathLargestEigenvalue theta Nreal
  rw [dite_eq_left_of_eq_true (eq_true hd)]
  exact SimpleGraph.largestEigenvalue_pathGraph d

/-- `C_N(d)²` defined in terms of the path-graph index `λ₁(P_d) = pathLargestEigenvalue d`. -/
noncomputable def CoherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (Nreal d * (pathLargestEigenvalue d / 2) ^ 2) *
    (((Nreal d ^ 2 + 2) / 6) * (1 - (pathLargestEigenvalue d / 2) ^ 2) - 1)

/-- Trigonometric form of `CoherenceConstantSq d` for `0 < d`, via `largestEigenvalue_pathGraph`. -/
theorem CoherenceConstantSq_trig {d : ℕ} (hd : 0 < d) :
    CoherenceConstantSq d =
      2 * ((d : ℝ) - 1) / (Nreal d * Real.cos (theta d) ^ 2) *
        (((Nreal d ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1) := by
  unfold CoherenceConstantSq
  rw [pathLargestEigenvalue_eq hd, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← Real.sin_sq]

/-- The coherence constant `C_N(d)`. -/
noncomputable def CoherenceConstant (d : ℕ) : ℝ := Real.sqrt (CoherenceConstantSq d)

/-- The Szegő limit `C_N^∞ = √(π²/3 − 2)`. -/
noncomputable def CoherenceConstantInf : ℝ := Real.sqrt (π ^ 2 / 3 - 2)

/-- The geometric gap `δ(d) = C_N(d) − 1`. -/
noncomputable def geometricGap (d : ℕ) : ℝ := CoherenceConstant d - 1

/-- The asymptotic gap `δ_∞ = C_N^∞ − 1`. -/
noncomputable def deltaInf : ℝ := CoherenceConstantInf - 1

/-- The leading term of the Szegő expansion. -/
noncomputable def deltaSzegoPrincipal (d : ℕ) : ℝ :=
  deltaInf - CoherenceConstantInf / Nreal d

/-- The closed form through `sinc`, without the apparent singularity, for `0 < d`. -/
theorem CoherenceConstantSq_sinc_form {d : ℕ} (hd : 0 < d) :
    CoherenceConstantSq d =
      2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2 *
        ((π ^ 2 * Real.sinc (theta d) ^ 2 +
          2 * Real.sin (theta d) ^ 2) / 6 - 1) := by
  have hN : Nreal d ≠ 0 := by
    unfold Nreal
    positivity
  have ht : theta d ≠ 0 := by
    unfold theta
    exact div_ne_zero Real.pi_ne_zero hN
  rw [CoherenceConstantSq_trig hd, Real.sinc_of_ne_zero ht]
  unfold theta Nreal
  field_simp
  ring

private theorem Nreal_tendsto_atTop : Tendsto Nreal atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private theorem theta_tendsto_zero : Tendsto theta atTop (𝓝 0) :=
  Nreal_tendsto_atTop.const_div_atTop π

private theorem CoherenceConstantSq_sinc_tendsto :
    Tendsto
      (fun d : ℕ =>
        2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2 *
          ((π ^ 2 * Real.sinc (theta d) ^ 2 +
            2 * Real.sin (theta d) ^ 2) / 6 - 1))
      atTop (𝓝 (π ^ 2 / 3 - 2)) := by
  have hratio : Tendsto (fun d : ℕ => 1 - 2 / Nreal d) atTop (𝓝 1) := by
    convert tendsto_const_nhds.sub
      (Nreal_tendsto_atTop.const_div_atTop 2) using 1
    norm_num
  have hcos : Tendsto
      (fun d : ℕ => Real.cos (theta d) ^ 2) atTop (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hsinc : Tendsto
      (fun d : ℕ => Real.sinc (theta d) ^ 2) atTop (𝓝 1) := by
    simpa [Real.sinc_zero] using
      (Real.continuous_sinc.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hsin : Tendsto
      (fun d : ℕ => Real.sin (theta d) ^ 2) atTop (𝓝 0) := by
    simpa [Real.sin_zero] using
      (Real.continuous_sin.continuousAt.tendsto.comp theta_tendsto_zero).pow 2
  have hbracket : Tendsto
      (fun d : ℕ =>
        (π ^ 2 * Real.sinc (theta d) ^ 2 +
          2 * Real.sin (theta d) ^ 2) / 6 - 1)
      atTop (𝓝 (π ^ 2 / 6 - 1)) := by
    convert ((tendsto_const_nhds.mul hsinc).add
      (tendsto_const_nhds.mul hsin)).div_const 6 |>.sub_const 1 using 1
    ring_nf
  have hfactor : Tendsto
      (fun d : ℕ => 2 * (1 - 2 / Nreal d) / Real.cos (theta d) ^ 2)
      atTop (𝓝 2) := by
    have htworatio : Tendsto
        (fun d : ℕ => (2 : ℝ) * (1 - 2 / Nreal d))
        atTop (𝓝 ((2 : ℝ) * 1)) :=
      tendsto_const_nhds.mul hratio
    convert htworatio.div hcos (by norm_num : (1 : ℝ) ≠ 0) using 1
    ext d
    simp
  convert hfactor.mul hbracket using 1
  · ext d
    ring_nf

/-- **Szegő, squared form.** `C_N(d)² → (π² − 6)/3`. -/
theorem tendsto_CoherenceConstantSq :
    Tendsto CoherenceConstantSq atTop (𝓝 (π ^ 2 / 3 - 2)) := by
  apply CoherenceConstantSq_sinc_tendsto.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (CoherenceConstantSq_sinc_form hd).symm

/-- **Szegő limit.** `C_N(d) → C_N^∞ = √((π² − 6)/3)`. -/
theorem tendsto_CoherenceConstant : Tendsto CoherenceConstant atTop (𝓝 CoherenceConstantInf) :=
    by
  unfold CoherenceConstant CoherenceConstantInf
  exact Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_CoherenceConstantSq

/-- The geometric gap converges to `δ_∞`. -/
theorem tendsto_geometricGap :
    Tendsto geometricGap atTop (𝓝 deltaInf) := by
  unfold geometricGap deltaInf
  exact tendsto_CoherenceConstant.sub_const 1

/-- `δ_∞ > 0`, since `π > 3`. -/
theorem deltaInf_pos : 0 < deltaInf := by
  unfold deltaInf CoherenceConstantInf
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hx : (1 : ℝ) < π ^ 2 / 3 - 2 := by
    nlinarith [Real.pi_pos]
  have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hx
  rw [Real.sqrt_one] at hs
  linarith

private theorem CoherenceConstantInf_pos : 0 < CoherenceConstantInf := by
  have h := deltaInf_pos
  unfold deltaInf at h
  linarith

/-- The leading term `δ_∞ − C_N^∞/(d+1)` is strictly increasing. -/
theorem deltaSzegoPrincipal_strictMono : StrictMono deltaSzegoPrincipal := by
  intro a b hab
  have hNa : 0 < Nreal a := by
    unfold Nreal
    positivity
  have hNlt : Nreal a < Nreal b := by
    have habr : (a : ℝ) < b := by exact_mod_cast hab
    unfold Nreal
    linarith
  have hinv : 1 / Nreal b < 1 / Nreal a :=
    one_div_lt_one_div_of_lt hNa hNlt
  unfold deltaSzegoPrincipal
  have hmul := mul_lt_mul_of_pos_left hinv CoherenceConstantInf_pos
  simpa [div_eq_mul_inv] using sub_lt_sub_left hmul deltaInf

/-! ## Positivity of the gap for `d ≥ 4`

Niven closes saturation at `d ∈ {2, 3}` (`D7`). Here that becomes `1 < C_N(d)` for
`d ≥ 4`: `d = 4, 5` in closed form, `d ≥ 6` by certified Taylor bounds. -/

/-! ## Consequence: `δ(d) > 0` for `d ≥ 4`

Certified Taylor bounds for sine and cosine, with `Real.pi_gt_d2`, `Real.pi_lt_d2` and rational
arithmetic only. -/

theorem CoherenceConstantSq_two : CoherenceConstantSq 2 = 1 := by
  rw [CoherenceConstantSq_trig (by omega)]
  simp only [Nreal, theta, Nat.cast_ofNat]
  rw [show (2 : ℝ)+1 = 3 by norm_num, show (2 : ℝ)-1 = 1 by norm_num]
  rw [cos_pi_div_three, sin_pi_div_three]
  have h3 : (√3)^2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√3 / 2)^2 = (3 : ℝ)/4 := by rw [div_pow, h3]; norm_num
  simp [hs]; norm_num

theorem CoherenceConstantSq_three : CoherenceConstantSq 3 = 1 := by
  rw [CoherenceConstantSq_trig (by omega)]
  simp only [Nreal, theta, Nat.cast_ofNat]
  rw [show (3 : ℝ)+1 = 4 by norm_num, show (3 : ℝ)-1 = 2 by norm_num]
  rw [cos_pi_div_four, sin_pi_div_four]
  have h2 : (√2)^2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√2 / 2)^2 = (2 : ℝ)/4 := by rw [div_pow, h2]; norm_num
  simp [hs]; norm_num

theorem CoherenceConstantSq_four_eq : CoherenceConstantSq 4 = (99 - 42 * √5) / 5 := by
  rw [CoherenceConstantSq_trig (by omega)]
  simp only [Nreal, theta, Nat.cast_ofNat]
  rw [show (4 : ℝ)+1 = 5 by norm_num, show (4 : ℝ)-1 = 3 by norm_num]
  have hc0 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hcos2 : cos (π / 5)^2 = (3 + √5) / 8 := by
    rw [hc0]; ring_nf; simp [hs5]; ring
  have hsin2 : sin (π / 5)^2 = (5 - √5) / 8 := by
    rw [Real.sin_sq, hcos2]; ring
  rw [hcos2, hsin2]
  ring_nf; field_simp; ring_nf; simp [hs5]; ring

theorem one_lt_CoherenceConstantSq_four : 1 < CoherenceConstantSq 4 := by
  rw [CoherenceConstantSq_four_eq]
  have h5 : (0 : ℝ) < 5 := by norm_num
  rw [one_lt_div h5]
  have h : √5 < (47 : ℝ) / 21 := by
    rw [sqrt_lt (by norm_num : (0 : ℝ) ≤ 5) (by positivity)]; norm_num
  have hs : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  nlinarith [hs, h, sqrt_nonneg 5]

theorem CoherenceConstantSq_five : CoherenceConstantSq 5 = (28 : ℝ)/27 := by
  rw [CoherenceConstantSq_trig (by omega)]
  simp only [Nreal, theta, Nat.cast_ofNat]
  rw [show (5 : ℝ)+1 = 6 by norm_num, show (5 : ℝ)-1 = 4 by norm_num]
  rw [cos_pi_div_six, sin_pi_div_six]
  have h3 : (√3)^2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hc : (√3 / 2)^2 = (3 : ℝ)/4 := by rw [div_pow, h3]; norm_num
  simp [hc]; norm_num

theorem one_lt_CoherenceConstantSq_five : 1 < CoherenceConstantSq 5 := by
  rw [CoherenceConstantSq_five]; norm_num

noncomputable def thrCoherenceConstant (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 - 4) /
    (((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 + 2) + 3 * ((d : ℝ) + 1))

theorem CoherenceConstantSq_eq_cos_form (d : ℕ) (hd : 2 ≤ d)
    (hcos_ne : cos (π / ((d : ℝ) + 1)) ≠ 0) :
    CoherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * ((d : ℝ) + 1) * cos (π / ((d : ℝ) + 1)) ^ 2) *
        ((((d : ℝ) + 1) ^ 2 - 4) -
          (((d : ℝ) + 1) ^ 2 + 2) * cos (π / ((d : ℝ) + 1)) ^ 2) := by
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hs : sin (π / N) ^ 2 = 1 - c := Real.sin_sq (π / N)
  have hcos_ne' : cos (π / N) ≠ 0 := by simpa [N] using hcos_ne
  rw [CoherenceConstantSq_trig (by omega)]
  simp only [Nreal, theta]
  change
      2 * ((d : ℝ) - 1) / (N * cos (π / N) ^ 2) *
          (((N ^ 2 + 2) / 6) * sin (π / N) ^ 2 - 1) =
        ((d : ℝ) - 1) / (3 * N * cos (π / N) ^ 2) *
          ((N ^ 2 - 4) - (N ^ 2 + 2) * cos (π / N) ^ 2)
  rw [hs]
  have hc0 : c ≠ 0 := by
    have : cos (π / N) ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne'
    simpa [c] using this
  have hN0 : N ≠ 0 := by positivity
  simp only [c] at hc0 ⊢
  field_simp [hcos_ne', hN0]
  ring

theorem one_lt_CoherenceConstantSq_of_cos_lt_thr
    (d : ℕ) (hd : 2 ≤ d)
    (hthr : cos (π / ((d : ℝ) + 1)) ^ 2 < thrCoherenceConstant d) :
    1 < CoherenceConstantSq d := by
  have hcos_pos : 0 < cos (π / ((d : ℝ) + 1)) := by
    have hNpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    refine cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, div_pos pi_pos hNpos], ?_⟩
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [pi_pos]
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hcpos : 0 < c := by
    change 0 < cos (π / N) ^ 2
    exact sq_pos_of_pos (by simpa [N] using hcos_pos)
  have hform : CoherenceConstantSq d =
      ((d : ℝ) - 1) / (3 * N * c) * ((N ^ 2 - 4) - (N ^ 2 + 2) * c) := by
    have hne : cos (π / ((d : ℝ) + 1)) ≠ 0 := hcos_pos.ne'
    simpa [N, c] using CoherenceConstantSq_eq_cos_form d hd hne
  have hden : 0 < 3 * N * c := mul_pos (by positivity) hcpos
  set e := (N ^ 2 - 4) - (N ^ 2 + 2) * c
  have hthr' : c <
      ((d : ℝ) - 1) * (N ^ 2 - 4) /
        (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) := by
    simpa [c, N, thrCoherenceConstant] using hthr
  have ha : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden' : 0 < ((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N := by positivity
  have hthr_mul :
      c * (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) <
        ((d : ℝ) - 1) * (N ^ 2 - 4) :=
    (lt_div_iff₀ hden').mp hthr'
  have hmul : ((d : ℝ) - 1) * e > 3 * N * c := by
    simp only [e]
    nlinarith [hthr_mul]
  have hgt : ((d : ℝ) - 1) / (3 * N * c) * e > 1 := by
    have : ((d : ℝ) - 1) * e / (3 * N * c) > 1 :=
      (one_lt_div hden).mpr hmul
    convert this using 1; ring
  rwa [hform]

theorem key_poly_nat (n : ℕ) (hn : 7 ≤ n) :
    ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2)) *
        ((n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4) >
      (9*(n:ℝ) - 12) * (n:ℝ)^2 := by
  by_cases hle : n ≤ 40
  · interval_cases n <;> norm_num
  · have hnR : (41 : ℝ) ≤ n := by exact_mod_cast (show 41 ≤ n by omega)
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 41) hnR
    have h314 : ((314 : ℝ)/100)^2 ≥ (985 : ℝ)/100 := by norm_num
    have hfac : 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≥ (99 : ℝ)/100 := by
      have hle' : ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≤
          ((315 : ℝ)/100)^2 / (3 * 41 ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [hnR]
      have : ((315 : ℝ)/100)^2 / (3 * 41 ^ 2) ≤ (1 : ℝ)/100 := by norm_num
      linarith
    have hden : (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 ≥ (n:ℝ)^3 - 2*(n:ℝ)^2 := by
      nlinarith [hnpos]
    have hden' : (n:ℝ)^3 - 2*(n:ℝ)^2 = (n:ℝ)^2 * ((n:ℝ) - 2) := by ring
    have hmain : ((985 : ℝ)/100) * ((99 : ℝ)/100) * ((n:ℝ) - 2) >
        9 * (n:ℝ) - 12 := by
      nlinarith [hnR]
    have hfacpos : (0 : ℝ) < 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) := by
      linarith [hfac]
    have hdenpos : (0 : ℝ) < (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 := by
      nlinarith [hnR]
    nlinarith [h314, hfac, hden, hden', hmain, hfacpos, hdenpos,
      show (0 : ℝ) ≤ (n:ℝ)^2 by positivity]

private theorem pi_gt_314 : (314 : ℝ) / 100 < π := by
  have := pi_gt_d2
  norm_num at this ⊢
  linarith

private theorem pi_lt_315 : π < (315 : ℝ) / 100 := by
  have := pi_lt_d2
  norm_num at this ⊢
  linarith

/-- For `N ≥ 7`, the angle `π / N` is below `1`. -/
private theorem pi_div_lt_one_of_seven_le (N : ℝ) (hN : (7 : ℝ) ≤ N) : π / N < 1 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  have hle : π / N ≤ π / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 7)]
    nlinarith [pi_pos, hN]
  have h1 : π / 7 < (315 : ℝ) / 100 / 7 :=
    div_lt_div_of_pos_right pi_lt_315 (by norm_num)
  have h2 : ((315 : ℝ) / 100 / 7) < 1 := by norm_num
  exact lt_of_le_of_lt hle (lt_trans h1 h2)

/-- For `N ≥ 7`, the rational lower bound
`(3.14/N) (1 - (3.15/N)² / 6)` lies below `θ - θ³/6` with `θ = π / N`. -/
theorem sinLowerBound_le_sub_cube (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6) ≤ π / N - (π / N)^3/6 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hπlo : (314 : ℝ)/100 < π := pi_gt_314
  have hπhi : π < (315 : ℝ)/100 := pi_lt_315
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le N hN
  have hs0θ : θ - θ^3/6 = θ * (1 - θ^2/6) := by ring
  have hθlo : (314 : ℝ)/100 / N ≤ θ := div_le_div_of_nonneg_right hπlo.le hNpos.le
  have hθhi2 : θ ≤ (315 : ℝ)/100 / N := div_le_div_of_nonneg_right hπhi.le hNpos.le
  have hfac : 1 - θ^2/6 ≥ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    nlinarith [hθpos, hθhi2]
  have hfacθ : 0 ≤ 1 - θ^2/6 := by
    have : θ^2 ≤ 1 := by nlinarith [hθpos, hθlt1]
    nlinarith
  have ha : (0 : ℝ) ≤ (314 : ℝ)/100 / N := by positivity
  rw [hs0θ]
  calc ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
      ≤ ((314 : ℝ)/100 / N) * (1 - θ^2/6) := mul_le_mul_of_nonneg_left hfac ha
    _ ≤ θ * (1 - θ^2/6) := mul_le_mul_of_nonneg_right hθlo hfacθ

theorem cos_sq_bound_of_seven_le (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    cos (π / N) ^ 2 <
      1 - (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le N hN
  have hs0pos : 0 < θ - θ^3/6 := by
    have : θ^2 < 6 := by nlinarith [hθpos, hθlt1]
    nlinarith [hθpos, this]
  have hsin : θ - θ^3/6 < sin θ := sin_gt_sub_cube hθpos
  set s0 := θ - θ^3/6
  set s0lo := ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
  have hcos2 : cos θ ^ 2 < 1 - s0 ^ 2 := by
    have hsq : s0^2 < sin θ ^ 2 :=
      pow_lt_pow_left₀ hsin hs0pos.le (by norm_num)
    rw [Real.cos_sq']
    linarith
  have hfac_s0lo_pos : 0 ≤ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    have hle : ((315 : ℝ)/100 / N)^2 / 6 ≤ ((315 : ℝ)/100 / 7)^2 / 6 := by
      have : (315 : ℝ)/100 / N ≤ (315 : ℝ)/100 / 7 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hN
      nlinarith [this, show (0 : ℝ) ≤ 315/100/N by positivity]
    have : ((315 : ℝ)/100 / 7)^2 / 6 < 1 := by norm_num
    linarith
  have hs0_ge : s0 ≥ s0lo := sinLowerBound_le_sub_cube N hN
  have hpos_lo : 0 ≤ s0lo := by positivity
  have hs0sq : s0 ^ 2 ≥ s0lo ^ 2 :=
    pow_le_pow_left₀ hpos_lo hs0_ge 2
  linarith [hcos2, hs0sq]

theorem one_sub_thr_eq (d : ℕ) (hd : 2 ≤ d) :
    1 - thrCoherenceConstant d =
      (9 * ((d : ℝ) + 1) - 12) /
        (((d : ℝ) + 1) ^ 3 - 2 * ((d : ℝ) + 1) ^ 2 +
          5 * ((d : ℝ) + 1) - 4) := by
  set N := (d : ℝ) + 1
  have hd1 : (d : ℝ) - 1 = N - 2 := by ring
  have hden0 : (N - 2) * (N ^ 2 + 2) + 3 * N ≠ 0 := by
    have : 0 < N - 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  have hthr : thrCoherenceConstant d =
      (N - 2) * (N ^ 2 - 4) / ((N - 2) * (N ^ 2 + 2) + 3 * N) := by
    unfold thrCoherenceConstant; rw [hd1]
  rw [hthr]
  have hD : (N - 2) * (N ^ 2 + 2) + 3 * N =
      N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by ring
  rw [hD]
  have hden : N ^ 3 - 2 * N ^ 2 + 5 * N - 4 ≠ 0 := by
    rw [← hD]; exact hden0
  rw [one_sub_div hden]
  congr 1
  ring

/-- Weakened lower bound on the square of the Taylor lower bound for `sin (π / N)`. -/
theorem sq_sinLowerBound_ge (N : ℝ) (hNpos : 0 < N) :
    (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) := by
  have hleft : (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 =
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 := by
    rw [mul_pow, div_pow]
  have hsq : (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 ≥
      1 - 2 * (((315 : ℝ)/100 / N)^2 / 6) := by
    nlinarith [sq_nonneg (((315 : ℝ)/100 / N)^2 / 6)]
  have h2u : 2 * (((315 : ℝ)/100 / N)^2 / 6) =
      ((315 : ℝ)/100)^2 / (3 * N ^ 2) := by
    field_simp [hNpos.ne']; ring
  rw [hleft]
  nlinarith [hsq, show (0 : ℝ) ≤ ((314 : ℝ)/100)^2 / N^2 by positivity, h2u]

/-- For `d ≥ 6`, the squared Taylor lower bound for `sin (π / (d + 1))` exceeds
`1 - thrCoherenceConstant d`. -/
theorem sq_sinLowerBound_gt_one_sub_thr (d : ℕ) (hd : 6 ≤ d) :
    (((314 : ℝ)/100 / ((d : ℝ) + 1)) *
        (1 - ((315 : ℝ)/100 / ((d : ℝ) + 1))^2 / 6)) ^ 2 >
      1 - thrCoherenceConstant d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hNnat : 7 ≤ d + 1 := by omega
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hNpos : 0 < N := by positivity
  set s0lo := (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6))
  have hweak : s0lo ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) :=
    sq_sinLowerBound_ge N hNpos
  have h1mthr := one_sub_thr_eq d hd2
  have hden_pos : 0 < N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by
    nlinarith [hN, hNpos]
  have hkey := key_poly_nat (d + 1) hNnat
  have hkey' :
      ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        (9 * N - 12) * N ^ 2 := by
    simpa [N] using hkey
  have h1 : 1 - thrCoherenceConstant d =
      (9 * N - 12) / (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    simpa [N] using h1mthr
  rw [h1, gt_iff_lt]
  have hN2pos : 0 < N ^ 2 := sq_pos_of_pos hNpos
  have hlo :
      ((314 : ℝ)/100)^2 / N ^ 2 *
          (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        9 * N - 12 := by
    have hL :
        ((314 : ℝ)/100)^2 / N ^ 2 *
            (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
            (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) =
          (((314 : ℝ)/100)^2 *
              (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
              (N ^ 3 - 2 * N ^ 2 + 5 * N - 4)) / N ^ 2 := by ring
    rw [hL, gt_iff_lt, lt_div_iff₀ hN2pos]
    linarith [hkey']
  have hmul :
      9 * N - 12 < s0lo ^ 2 * (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    nlinarith [hweak, hlo, hden_pos]
  exact (div_lt_iff₀ hden_pos).mpr hmul

theorem one_lt_CoherenceConstantSq_of_six_le (d : ℕ) (hd : 6 ≤ d) : 1 < CoherenceConstantSq d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcos_ub := cos_sq_bound_of_seven_le N hN
  set s0lo := ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
  have hcos_lt : cos (π / N) ^ 2 < 1 - s0lo ^ 2 := by
    simpa [s0lo] using hcos_ub
  have hs0_gt : s0lo ^ 2 > 1 - thrCoherenceConstant d :=
    sq_sinLowerBound_gt_one_sub_thr d hd
  have hcos_thr : cos (π / N) ^ 2 < thrCoherenceConstant d := by
    have : 1 - s0lo ^ 2 < thrCoherenceConstant d := by linarith [hs0_gt]
    linarith [hcos_lt]
  exact one_lt_CoherenceConstantSq_of_cos_lt_thr d hd2
    (by simpa [N] using hcos_thr)

/-- `C_N(d)² > 1` for `d ≥ 4`: `d = 4, 5` exactly, `d ≥ 6` by Taylor bounds. -/
theorem one_lt_CoherenceConstantSq (d : ℕ) (hd : 4 ≤ d) : 1 < CoherenceConstantSq d := by
  match d with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact one_lt_CoherenceConstantSq_four
  | 5 => exact one_lt_CoherenceConstantSq_five
  | n + 6 => exact one_lt_CoherenceConstantSq_of_six_le (n + 6) (by omega)

theorem one_lt_CoherenceConstant_of_four_le (d : ℕ) (hd : 4 ≤ d) : 1 < CoherenceConstant d := by
  rw [CoherenceConstant, ← sqrt_one]
  exact sqrt_lt_sqrt (by norm_num) (one_lt_CoherenceConstantSq d hd)

/-- **Positivity of the gap.** `δ(d) > 0` for `d ≥ 4`. -/
theorem geometricGap_pos_of_four_le (d : ℕ) (hd : 4 ≤ d) : 0 < geometricGap d := by
  unfold geometricGap
  linarith [one_lt_CoherenceConstant_of_four_le d hd]

end TauCeti.Coherence
