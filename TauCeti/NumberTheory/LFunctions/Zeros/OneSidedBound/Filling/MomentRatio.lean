/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Level
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical bound for the Bessel filling moment quotient

This module bounds the scalar quotient used to compare the main and identity Bessel second
moments. The estimate uses the logarithmic level window and bounds on the formal degree, rank
mass ratio, and Bessel coordinate count. The factorial terms in the degree and mass bounds cancel.
Applying it to the actual moments requires a separate identification of their ratio using the
source class count and the orders of the reduced groups. No filling data are modeled here.

The scalar expression and bounds come from
`New.Data.mainSecondMoment_div_identitySecondMoment_eq` and
`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc` in
`New/Spanning/Unfolding/FillingAdmissible.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

open Real

namespace TauCeti.OneSidedBound

/-- The non-factorial terms left after subtracting the logarithms of the mass ratio,
formal degree and unipotent order from the central logarithmic level term. -/
private theorem filling_log_cancellation {f k m r ρ : ℝ}
    (hm : m = 2 * ρ + 2) (hr : r + 1 = k + m) (W M D P L : ℝ) :
    k * (m * W + f * ((m - 1) * (M + D - P) - 15 / 2 * L)) - m * k * W -
      f * (m - 1) * ((r + k) / 2 * D - (r + k + 1) / 2 * P) - f * ρ * (k + r) * M =
    f * k * (M - 15 / 2 * L) - f * (m - 1) * (ρ * (M + D - P) + D / 2 - P) := by
  rw [eq_sub_of_add_eq hr, hm]
  ring

/-- In the Bessel rank budget, the logarithmic terms left after the main cancellation are
small on the scale `f k L`. The variables `M`, `D` and `P` are logarithms. -/
private theorem abs_filling_log_residue_le {f k m ρ L M D P : ℝ}
    (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hm : m = 2 * ρ + 2) (hk : 1000 * m ^ 2 ≤ k)
    (hM : M ∈ Set.Icc (19 * L) (23 * L)) (hD : D ∈ Set.Icc 0 L) (hP : P ∈ Set.Icc 0 L) :
    |f * (m - 1) * (ρ * (M + D - P) + D / 2 - P)| ≤ f * k * L / 64 := by
  have hL : 0 ≤ L := hD.1.trans hD.2
  have hA : |M + D - P| ≤ 24 * L := abs_le.mpr
    ⟨by linarith [hM.1, hD.1, hP.2], by linarith [hM.2, hD.2, hP.1]⟩
  have hB : |D / 2 - P| ≤ L := abs_le.mpr
    ⟨by linarith [hD.1, hP.2], by linarith [hD.2, hP.1]⟩
  have hinner : |ρ * (M + D - P) + (D / 2 - P)| ≤ 13 * m * L := by
    calc
      _ ≤ ρ * (24 * L) + L := by
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_of_nonneg hρ]
        gcongr
      _ = (24 * ρ + 1) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL
  have hcoef : (m - 1) * (13 * m) ≤ k / 64 := by nlinarith
  have hfm : 0 ≤ f * (m - 1) := mul_nonneg hf (by linarith)
  rw [add_sub_assoc, abs_mul, abs_of_nonneg hfm]
  calc
    _ ≤ f * (m - 1) * (13 * m * L) := by gcongr
    _ = f * ((m - 1) * (13 * m)) * L := by ring
    _ ≤ f * (k / 64) * L := by gcongr
    _ = _ := by ring

/-- The degree after adding back its factorials differs from `m k W` by at most
`f k L / 32` under the rank and weight bounds. -/
private theorem filling_corrected_degree_error {f k m r W L x d : ℝ}
    (hf : 0 ≤ f) (hm : 2 ≤ m) (hr : r + 1 = k + m) (hk : 1000 * m ^ 2 ≤ k)
    (hL : 256 ≤ L) (hx : m / x ≤ 2)
    (hW : W ∈ Set.Icc 0 (f * L)) (hd : d ∈ Set.Icc (m * (k - 1) * W) (m * r * (W + f / x))) :
    |d - m * k * W| ≤ f * k * L / 32 := by
  have hmf : 0 ≤ m := by linarith
  have hk₀ : 0 ≤ k := (mul_nonneg (by norm_num) (sq_nonneg m)).trans hk
  have hr₀ : 0 ≤ r := by linarith
  have hfL : 0 ≤ f * L := mul_nonneg hf (by linarith)
  have hmk : 32 * m ≤ k := by nlinarith
  have hrk : r ≤ 2 * k := by linarith
  have hcross : m * r * (f / x) ≤ 2 * r * f := by
    calc
      _ = (m / x) * (r * f) := by ring
      _ ≤ 2 * (r * f) := mul_le_mul_of_nonneg_right hx (mul_nonneg hr₀ hf)
      _ = _ := by ring
  have hl := hd.1
  have hu := hd.2
  have hshape : m * W * (r + 1) = m * W * (k + m) := congrArg (m * W * ·) hr
  have hmW := mul_nonneg hmf hW.1
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hl, mul_le_mul_of_nonneg_left hW.2 hmf,
      mul_le_mul_of_nonneg_right hmk hfL]
  · have hW' : m ^ 2 * W ≤ f * k * L / 1000 := by
      linarith only [mul_le_mul_of_nonneg_left hW.2 (sq_nonneg m),
        mul_le_mul_of_nonneg_right hk hfL]
    have hfr : 2 * r * f ≤ f * k * L / 64 := by
      linarith only [mul_le_mul_of_nonneg_right hrk hf,
        mul_le_mul_of_nonneg_left hL (mul_nonneg hf hk₀)]
    calc
      _ ≤ m * r * W + m * r * (f / x) - m * k * W := by
        rw [← mul_add]
        exact sub_le_sub_right hu _
      _ ≤ m ^ 2 * W + 2 * r * f := by linarith only [hshape, hcross, hmW]
      _ ≤ _ := by linarith only [hW', hfr, mul_nonneg (mul_nonneg hf hk₀) (by linarith : 0 ≤ L)]

/-- Collect the logarithmic errors before exponentiating the Bessel moment bounds. -/
private theorem filling_log_moment_bounds {f k m r ρ L M D P W N A d mass F J C : ℝ}
    (hf : 0 ≤ f) (hm : m = 2 * ρ + 2) (hr : r + 1 = k + m)
    (hk : 1 ≤ k) (hL : 256 ≤ L) (hM : 19 * L ≤ M)
    (hW : W ∈ Set.Icc 0 (f * L)) (hC : C + f * J ∈ Set.Icc 0 (5 / 4 * (f * k) * L))
    (hN : N - (m * (W / f) + (m - 1) * (M + D - P) - 15 / 2 * L) ∈ Set.Icc 0 (L / 16))
    (hA : A - k * N ∈ Set.Icc (-1) 0)
    (hd : |d + f * (F + J) - m * k * W| ≤ f * k * L / 32)
    (hmass : |mass - f * ((m - 1) * ((r + k) / 2 * D - (r + k + 1) / 2 * P) + F)| ≤ f)
    (hres : |f * (m - 1) * (ρ * (M + D - P) + D / 2 - P)| ≤ f * k * L / 64) :
    C + f * A - (d + mass + f * ρ * (k + r) * M) ∈ Set.Icc (11 * (k * f) * L)
      ((k * f) * (M - 6 * L)) := by
  have hfk : 0 ≤ f * k := mul_nonneg hf (by linarith)
  have hcancel : f * (k * (m * (W / f))) = k * (m * W) := by
    rcases eq_or_ne f 0 with rfl | hf₀
    · have : W = 0 := by simpa using hW
      simp [this]
    · field_simp
  have hid := filling_log_cancellation (f := f) hm hr W M D P L
  have hsmall : f ≤ f * k * L / 256 := by
    have h := mul_le_mul hk hL (by norm_num : (0 : ℝ) ≤ 256) (by linarith : 0 ≤ k)
    linarith only [mul_le_mul_of_nonneg_left h hf]
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  obtain ⟨hmas₁, hmas₂⟩ := abs_le.mp hmass
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hres
  constructor <;> linarith only [hid, hcancel, hsmall, hd₁, hd₂, hmas₁, hmas₂, hr₁, hr₂,
    mul_le_mul_of_nonneg_left hN.1 hfk, mul_le_mul_of_nonneg_left hN.2 hfk,
    mul_le_mul_of_nonneg_left hA.1 hf, mul_le_mul_of_nonneg_left hA.2 hf,
    mul_le_mul_of_nonneg_left hM hfk, hC.1, hC.2, mul_nonneg hfk (by linarith : 0 ≤ L)]

public section

/-- Bound the scalar quotient used in the Bessel second-moment comparison between
`b^(11 k f)` and `(M / b^6)^(k f)` from the logarithmic estimates for its factors.
In the filling application, `c` counts Bessel coordinates, `massRatio` is the mass in rank `r`
divided by that in rank `k`, and `F` is the sum of `log (j!)` for `k ≤ j < r`. `W` is the sum
of the logarithms of the `f` local weights, `rd` is the root discriminant, and `ρ` counts the
hyperbolic planes. The factor `M ^ (f * ρ * (k + r))` comes from the reduced unipotent order. -/
theorem fillingMomentQuotient_mem_Icc
    {f k m r ρ c : ℕ} {b M N rd deg massRatio F W x : ℝ}
    (hm : m = 2 * ρ + 2) (hr : r + 1 = k + m) (hk : 1000 * m ^ 2 ≤ k)
    (hb : 256 ≤ log b) (hrd : rd ∈ Set.Icc 1 b) (hM : M ∈ Set.Icc (b ^ 19) (b ^ 23))
    (hN : 2 ≤ N)
    (hdeg : 0 < deg) (hmass₀ : 0 < massRatio) (hc : 0 < c)
    (hx : (m : ℝ) / x ≤ 2)
    (hW : W ∈ Set.Icc 0 (f * log b))
    (hlevel : log N ∈ Set.Icc (ThetaLift.logLevelMin m (W / f) M rd (log b))
      (ThetaLift.logLevelMin m (W / f) M rd (log b) + √(log b)))
    (hdegree : log deg + f * (F + log ((k - 1).factorial : ℝ)) ∈
      Set.Icc ((m : ℝ) * (k - 1) * W) ((m : ℝ) * r * (W + f / x)))
    (hmass : |log massRatio - (f : ℝ) * ((m - 1) *
      (((r : ℝ) + k) / 2 * log rd - ((r : ℝ) + k + 1) / 2 * log (2 * π)) + F)| ≤ f)
    (hcoord : log c + f * log ((k - 1).factorial : ℝ) ≤ (5 / 4 : ℝ) * (k * f) * log b) :
    (c : ℝ) * (N ^ k - 1) ^ f / (deg * massRatio * M ^ (f * ρ * (k + r))) ∈
      Set.Icc (b ^ (11 * (k * f))) ((M / b ^ 6) ^ (k * f)) := by
  have hm₂ : 2 ≤ m := by omega
  have hk₁ : 1 ≤ k := by nlinarith
  have hN₀ : 0 < N := by linarith
  have hNk : 2 ≤ N ^ k := hN.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hk₁))
  have hNk₀ : 0 < N ^ k - 1 := by linarith
  have hL : 0 ≤ log b := by linarith
  have hrd₀ : 0 < rd := zero_lt_one.trans_le hrd.1
  have hb₀ : 0 < b := hrd₀.trans_le hrd.2
  have hM₀ : 0 < M := (pow_pos hb₀ 19).trans_le hM.1
  have hMlog : log M ∈ Set.Icc (19 * log b) (23 * log b) := by
    exact ⟨by simpa only [log_pow, Nat.cast_ofNat] using log_le_log (pow_pos hb₀ 19) hM.1,
      by simpa only [log_pow, Nat.cast_ofNat] using log_le_log hM₀ hM.2⟩
  have hP : log (2 * π) ≤ log b := by
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2 * π), Real.pi_lt_four]
  have hratio : 0 < (c : ℝ) * (N ^ k - 1) ^ f / (deg * massRatio * M ^ (f * ρ * (k + r))) :=
    by positivity
  have hm' : (m : ℝ) = 2 * ρ + 2 := by exact_mod_cast hm
  have hr' : (r : ℝ) + 1 = k + m := by exact_mod_cast hr
  have hk' : (1000 : ℝ) * m ^ 2 ≤ k := by exact_mod_cast hk
  have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hprime : log (N ^ k - 1) - k * log N ∈ Set.Icc (-1 : ℝ) 0 := by
    rw [← log_pow]
    refine ⟨?_, sub_nonpos.mpr (log_le_log hNk₀ (by linarith))⟩
    have ht : log (N ^ k) ≤ log (2 * (N ^ k - 1)) := log_le_log (by positivity) (by linarith)
    rw [log_mul (by norm_num) hNk₀.ne'] at ht
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsqrt : √(log b) ≤ log b / 16 := by
    nlinarith [sq_sqrt hL, sq_nonneg (√(log b) - 16), sqrt_nonneg (log b)]
  rw [ThetaLift.logLevelMin_def, log_div (mul_ne_zero hM₀.ne' hrd₀.ne') (by positivity),
    log_mul hM₀.ne' hrd₀.ne'] at hlevel
  have hd := filling_corrected_degree_error (Nat.cast_nonneg f) (by exact_mod_cast hm₂)
    hr' hk' hb hx hW hdegree
  have hres := abs_filling_log_residue_le (Nat.cast_nonneg f) (Nat.cast_nonneg ρ) hm' hk'
    hMlog ⟨log_nonneg hrd.1, log_le_log hrd₀ hrd.2⟩
    ⟨log_nonneg (by linarith [Real.pi_gt_three]), hP⟩
  have hC : 0 ≤ log c + (f : ℝ) * log ((k - 1).factorial : ℝ) :=
    add_nonneg (log_natCast_nonneg c) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have hlog := filling_log_moment_bounds (Nat.cast_nonneg f) hm' hr' hk₁' hb
    hMlog.1 hW ⟨hC, by simpa only [mul_comm (f : ℝ)] using hcoord⟩
    ⟨sub_nonneg.mpr hlevel.1, (sub_le_iff_le_add'.mpr hlevel.2).trans hsqrt⟩ hprime hd hmass hres
  rw [Set.mem_Icc, ← log_le_log_iff (by positivity) hratio,
    ← log_le_log_iff hratio (by positivity)]
  simp only [log_pow, log_div (by positivity : M ≠ 0) (by positivity : b ^ 6 ≠ 0),
    log_div (by positivity : (c : ℝ) * (N ^ k - 1) ^ f ≠ 0)
      (by positivity : deg * massRatio * M ^ (f * ρ * (k + r)) ≠ 0),
    log_mul (by positivity : (c : ℝ) ≠ 0) (by positivity : (N ^ k - 1) ^ f ≠ 0),
    log_mul (by positivity : deg * massRatio ≠ 0) (by positivity : M ^ (f * ρ * (k + r)) ≠ 0),
    log_mul hdeg.ne' hmass₀.ne']
  push_cast
  exact hlog

end

end TauCeti.OneSidedBound
