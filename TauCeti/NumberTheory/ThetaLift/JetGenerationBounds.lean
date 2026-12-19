/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Degree and share bounds for integral theta generation

The generation inequalities compare the degrees of two weights with the smallest deep level.
The degree of a weight can grow like the exponential scale `b`, so it cannot be treated as
polynomial in the scale parameter. The eighth power of `b` in the level absorbs the quadratic
degree costs, even after paying for the root-discriminant factor and the degree of the cover.

The estimates use the degree and weight comparisons in Levent Alpöge's
`GlobalTheory.RunDepth.DF_kaR_le` (`DegreeWeightKappaLePageBound.lean` in his
[formalization of the Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis)).
-/

public section

open Filter Real Set
open scoped NNReal

namespace TauCeti.ThetaLift

private theorem jetGeneration_share_bounds {u q : ℝ} {R P T γ f m D : ℝ≥0}
    (hu : 2 ≤ u) (hR : (R : ℝ) ≤ u) (hP : (P : ℝ) ≤ u) (hT : (T : ℝ) ≤ u)
    (hγ : (γ : ℝ) ≤ u) (hf : (f : ℝ) ≤ u) (hm : (m : ℝ) ≤ u) (hD : (D : ℝ) ≤ u ^ 9)
    (hq : u ^ 64 ≤ q) :
    let c := (R : ℝ) * P * D ^ 2 / q
    0 ≤ c ∧ c ≤ (u ^ 8)⁻¹ ^ 5 ∧ (T : ℝ) * c * γ ≤ 1 ∧ (f : ℝ) * m ^ 3 * R ^ 2 * c ≤ 1 / 2 := by
  dsimp only
  have hR₀ := R.coe_nonneg
  have hP₀ := P.coe_nonneg
  have hu₀ : 0 < u := by linarith
  have hq₀ : 0 < q := (pow_pos hu₀ _).trans_le hq
  have hnum : R * P * D ^ 2 ≤ u ^ 20 := calc
    _ ≤ u * u * (u ^ 9) ^ 2 := by gcongr
    _ = _ := by ring
  have hc : R * P * D ^ 2 / q ≤ (u ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq₀]
    refine hnum.trans ?_
    have hpow : u ^ 20 * u ^ 40 ≤ q := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ (by linarith : 1 ≤ u) (by norm_num)).trans hq
    exact (le_inv_mul_iff₀ (pow_pos hu₀ _)).mpr (by rwa [mul_comm (u ^ 40)])
  have h₀ : 0 ≤ R * P * D ^ 2 / q := by
    exact div_nonneg (mul_nonneg (mul_nonneg hR₀ hP₀) (sq_nonneg _)) hq₀.le
  refine ⟨h₀, ?_, ?_, ?_⟩
  · simpa only [← inv_pow, ← pow_mul, Nat.reduceMul] using hc
  · calc
      _ ≤ u * (u ^ 40)⁻¹ * u := by gcongr
      _ = u ^ 2 / u ^ 40 := by ring
      _ ≤ 1 := (div_le_one (pow_pos hu₀ _)).mpr
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  · calc
      _ ≤ u * u ^ 3 * u ^ 2 * (u ^ 40)⁻¹ := by
        gcongr
      _ = u ^ 6 / u ^ 40 := by ring
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (pow_pos hu₀ _) (by norm_num : (0 : ℝ) < 2)]
        rw [one_mul]
        calc
          _ ≤ u ^ 6 * u := by gcongr
          _ = u ^ 7 := by ring
          _ ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by decide)

private theorem jetGeneration_level_bounds {u n Dκ q : ℝ} {R P T γ f m D : ℝ≥0}
    (hu : 2 ≤ u) (hR : (R : ℝ) ≤ u) (hP : (P : ℝ) ≤ u) (hT : (T : ℝ) ≤ u)
    (hγ : (γ : ℝ) ≤ u) (hn : n ≤ u) (hf : (f : ℝ) ≤ u) (hm : (m : ℝ) ≤ u)
    (hD : (D : ℝ) ≤ u ^ 9) (hDκ : Dκ ≤ u ^ 9) (hq : u ^ 64 ≤ q) :
    (R : ℝ) ^ 4 * P ^ 3 * D ^ 2 ≤ q ∧ (T : ℝ) * γ * R * P * D ^ 2 ≤ q ∧
    (n + 4) * D ≤ q - 2 ∧ 4 * (D : ℝ) + 4 ≤ q ∧ 2 * Dκ + 2 < q ∧
    (D : ℝ) * (2 * √(2 * (f : ℝ) * m)) < q := by
  have hD₀ := D.coe_nonneg
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 ≤ u := zero_le_one.trans hu₁
  have hpow {i j : ℕ} (h : i ≤ j) : u ^ i ≤ u ^ j := pow_le_pow_right₀ hu₁ h
  have hmargin : u ^ 12 + 2 < q := calc
    _ < u ^ 12 + u ^ 12 := by nlinarith [hpow (i := 2) (j := 12) (by decide)]
    _ ≤ u ^ 12 * u := by nlinarith [mul_nonneg (pow_nonneg hu₀ 12) (sub_nonneg.mpr hu)]
    _ = u ^ 13 := by ring
    _ ≤ q := (hpow (by decide)).trans hq
  have hsqrt : √(2 * f * m) ≤ u ^ 2 := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ u * u * u := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact hpow (by decide)
  have hu3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hu 3
  norm_num at hu3
  have hmul : 8 * u ^ 9 ≤ u ^ 12 := calc
    _ ≤ u ^ 3 * u ^ 9 := by gcongr
    _ = _ := by ring
  have hu9 : 1 ≤ u ^ 9 := one_le_pow₀ hu₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ u ^ 4 * u ^ 3 * (u ^ 9) ^ 2 := by
        gcongr
      _ = u ^ 25 := by ring
      _ ≤ q := (hpow (by decide)).trans hq
  · calc
      _ ≤ u * u * u * u * (u ^ 9) ^ 2 := by
        gcongr
      _ = u ^ 22 := by ring
      _ ≤ q := (hpow (by decide)).trans hq
  · calc
      _ ≤ u ^ 3 * u ^ 9 := by
        have hn' : n + 4 ≤ u ^ 3 := by
          nlinarith only [hn, hu, mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u),
            sq_nonneg (u - 2)]
        exact mul_le_mul hn' hD hD₀ (pow_nonneg hu₀ _)
      _ = u ^ 12 := by ring
      _ ≤ q - 2 := by linarith
  · linarith only [hmargin, hD, hmul, hu9]
  · linarith only [hmargin, hDκ, hmul, hu9]
  · calc
      _ ≤ u ^ 9 * (u * u ^ 2) := by gcongr
      _ = u ^ 12 := by ring
      _ < q := by linarith

private theorem jetGeneration_aux_bounds {u : ℝ} {R P T : ℝ≥0} (hu : 1 ≤ u)
    (hR : (R : ℝ) ≤ u) (hPu : (P : ℝ) ≤ u) (hTu : (T : ℝ) ≤ u) :
    (P : ℝ) ^ 3 * T ^ 2 ≤ u ^ 8 ∧ (R : ℝ) * P ≤ u ^ 8 := by
  have hP₀ := P.coe_nonneg
  constructor
  · calc
      _ ≤ u ^ 3 * u ^ 2 := by gcongr
      _ = u ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)
  · calc
      _ ≤ u * u := mul_le_mul hR hPu hP₀ (zero_le_one.trans hu)
      _ = u ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)

/-- At large scales `b = exp (x ^ ε)`, a level `q` at least `b ^ 8` pays for the degree and share
conditions for integral theta generation.

The inputs are the root-discriminant factor `R`, the polynomial size bound `P` for the geometric
inputs, the cover degree `T`, the constant `γ` of the cover condition (a fixed multiple of the
rank), the degree `f = [F : ℚ]` of the totally real field, the number `m` of steps of the chain,
and the number `n` (written `D_Y` in the source) in the level bound for `(n + 4) * D`. The degrees
`D = DF(w_L)` and `Dκ = DF(κ)` may be as large as a polynomial multiple of `b`. The cutoff is
uniform in all these inputs, given the common polynomial envelope `M * x ^ d`, the logarithmic
bound for `R` and `b ^ 8 ≤ q`.

With the share `c = R * P * D ^ 2 / q`, the conclusions are, in order:
* the cover and discriminant bounds against `b`: `P ^ 3 * T ^ 2 ≤ b` and `R * P ≤ b`;
* the share bounds: `0 ≤ c ≤ b⁻¹ ^ 5`, `T * c * γ ≤ 1` and `f * m ^ 3 * R ^ 2 * c ≤ 1 / 2`;
* the degree bounds against the level `q`: `R ^ 4 * P ^ 3 * D ^ 2 ≤ q`,
  `T * γ * R * P * D ^ 2 ≤ q`, `(n + 4) * D ≤ q - 2`, `4 * D + 4 ≤ q`, `2 * Dκ + 2 < q` and
  `D * (2 * √(2 * f * m)) < q`. -/
theorem eventually_thetaJetGeneration_bounds {ε : ℝ} (hε : 0 < ε) (M d B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (R P T γ f m D : ℝ≥0) (n Dκ q : ℝ),
      log (R : ℝ) ≤ B * x ^ (ε / 5) * log x ^ 2 →
      (∀ z ∈ [(P : ℝ), T, γ, n, f, m], z ≤ M * x ^ d) →
      let b := exp (x ^ ε)
      (D : ℝ) ≤ M * x ^ d * b → Dκ ≤ M * x ^ d * b → b ^ 8 ≤ q →
      let c := (R : ℝ) * P * D ^ 2 / q
      (P : ℝ) ^ 3 * T ^ 2 ≤ b ∧ (R : ℝ) * P ≤ b ∧
      (0 ≤ c ∧ c ≤ b⁻¹ ^ 5 ∧ (T : ℝ) * c * γ ≤ 1 ∧ (f : ℝ) * m ^ 3 * R ^ 2 * c ≤ 1 / 2) ∧
      (R : ℝ) ^ 4 * P ^ 3 * D ^ 2 ≤ q ∧ (T : ℝ) * γ * R * P * D ^ 2 ≤ q ∧
      (n + 4) * D ≤ q - 2 ∧ 4 * (D : ℝ) + 4 ≤ q ∧ 2 * Dκ + 2 < q ∧
      (D : ℝ) * (2 * √(2 * (f : ℝ) * m)) < q := by
  have hgrow := tendsto_rpow_atTop hε
  have hpoly := (hgrow.eventually ((tendsto_exp_mul_div_rpow_atTop (d / ε) (1 / 8)
    (by norm_num)).eventually_ge_atTop M))
  have hgap : 0 < ε - ε / 5 := by linarith
  have hlog := ((isLittleO_log_rpow_rpow_atTop 2 hgap).const_mul_left B).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hpoly, hlog,
    hgrow.eventually_ge_atTop (8 * log 2)] with x hx hpoly hlog hxlarge
  intro R P T γ f m D n Dκ q hR hparam b hD hDκ hq c
  let u := exp (1 / 8 * x ^ ε)
  have hu : 2 ≤ u := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (by linarith)
  have hub : u ^ 8 = b := by
    dsimp only [u, b]
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hM : M * x ^ d ≤ u := by
    rw [← rpow_mul (zero_lt_one.trans hx).le, mul_div_cancel₀ _ hε.ne'] at hpoly
    exact (le_div_iff₀ (rpow_pos_of_pos (zero_lt_one.trans hx) _)).mp hpoly
  have hR' : (R : ℝ) ∈ Icc 0 u := by
    refine ⟨R.coe_nonneg, ?_⟩
    rcases eq_or_lt_of_le R.coe_nonneg with h | h
    · exact h.symm ▸ (exp_pos _).le
    have hx₀ := zero_lt_one.trans hx
    apply (log_le_iff_le_exp h).mp
    have hh : B * log x ^ 2 ≤ (1 / 8) * x ^ (ε - ε / 5) := by
      rw [rpow_two, norm_of_nonneg (rpow_nonneg hx₀.le _)] at hlog
      exact le_trans (le_abs_self _) hlog
    calc
      log R ≤ B * x ^ (ε / 5) * log x ^ 2 := hR
      _ = (B * log x ^ 2) * x ^ (ε / 5) := by ring
      _ ≤ (1 / 8 * x ^ (ε - ε / 5)) * x ^ (ε / 5) :=
        mul_le_mul_of_nonneg_right hh (rpow_nonneg hx₀.le _)
      _ = _ := by rw [mul_assoc, ← rpow_add hx₀, sub_add_cancel]
  simp only [List.forall_mem_cons] at hparam
  rcases hparam with ⟨hP, hT, hγ, hn, hf, hm, -⟩
  have widen {z : ℝ≥0} (hz : (z : ℝ) ≤ M * x ^ d) : (z : ℝ) ≤ u := hz.trans hM
  have hDb : M * x ^ d * b ≤ u ^ 9 := calc
    _ ≤ u * b := mul_le_mul_of_nonneg_right hM (exp_pos _).le
    _ = _ := by rw [← hub]; ring
  have hq' : u ^ 64 ≤ q := by simpa only [← hub, ← pow_mul, Nat.reduceMul] using hq
  have hD' : (D : ℝ) ≤ u ^ 9 := hD.trans hDb
  obtain ⟨hcover, hdisc⟩ := jetGeneration_aux_bounds (by linarith) hR'.2 (widen hP) (widen hT)
  refine ⟨hub ▸ hcover, hub ▸ hdisc, ?_, jetGeneration_level_bounds hu hR'.2 (widen hP)
    (widen hT) (widen hγ) (hn.trans hM) (widen hf) (widen hm) hD' (hDκ.trans hDb) hq'⟩
  simpa only [hub] using jetGeneration_share_bounds hu hR'.2 (widen hP) (widen hT) (widen hγ)
    (widen hf) (widen hm) hD' hq'

end TauCeti.ThetaLift
