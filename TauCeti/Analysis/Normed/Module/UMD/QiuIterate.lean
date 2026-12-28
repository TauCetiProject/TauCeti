/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Module.UMD.DirectSum
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic

/-!
# Upper UMD bounds for iterated mixed norms

The iteration `X ↦ ℓ^p_2(ℓ^q_2(X))` embeds, after changing its norm, into a fixed ℓᵖ
sequence space. At depth `n` its UMD constant at any outer exponent `r` is at most
`2 ^ (n * |1 / p.toReal - 1 / q.toReal|)` times the UMD constant of that sequence
space. For `1 < p < ∞` and `1 ≤ q ≤ ∞`, every finite iterate starting from the real
or complex scalar field is UMD at every real outer exponent greater than one.
On the diagonal the bound
is uniform in the depth.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.11.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 318–319.
-/

public noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {r : ℝ≥0∞} {C : ℝ≥0}

/-- A cube bound on a fixed ℓᵖ sequence space controls every finite binary mixed-norm
iterate, with distortion `2 ^ (n * |1 / p.toReal - 1 / q.toReal|)`.
The outer test exponent and normed scalar field are arbitrary, and the fibre need
not be complete. -/
theorem CubeBound.qiuIterate (hC : CubeBound 𝕜 (lp (fun _ : ℕ ↦ E) p) r C) (n : ℕ) :
    CubeBound 𝕜 (QiuIterate p q E n) r
      ((2 : ℝ≥0) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) * C) := by
  let := Fintype.toEncodable (QiuIterate.Index n)
  let e : QiuIterate.Index n ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let J := (LinearIsometry.lpExtendByZero p 𝕜 E e).comp
    (lpPiLpₗᵢ (fun _ : QiuIterate.Index n ↦ E) 𝕜).symm.toLinearIsometry
  let S := J.comp (QiuIterate.diagonalIsometry (p := p) 𝕜 E n).toLinearIsometry
  let T := S.toLinearMap.comp (QiuIterate.diagonalEquiv (p := p) (q := q) 𝕜 E n).toLinearMap
  let A : ℝ≥0 := ((2 : ℝ≥0) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n
  let B : ℝ≥0 := ((2 : ℝ≥0) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n
  have hnorm (x : QiuIterate p q E n) :
      ‖T x‖ = ‖QiuIterate.diagonalEquiv (p := p) (q := q) 𝕜 E n x‖ := S.norm_map _
  have h := hC.of_norm_bounds (A := A) (B := B) T
    (fun x ↦ by simpa only [hnorm, A, NNReal.coe_pow, NNReal.coe_rpow, NNReal.coe_ofNat] using
      QiuIterate.norm_le_mul_norm_diagonalEquiv 𝕜 E n x)
    (fun x ↦ by simpa only [hnorm, B, NNReal.coe_pow, NNReal.coe_rpow, NNReal.coe_ofNat] using
      QiuIterate.norm_diagonalEquiv_le 𝕜 E n x)
  have hAB : A * C * B =
      (2 : ℝ≥0) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) * C := by
    have hab : max (1 / p.toReal - 1 / q.toReal) 0 +
        max (1 / q.toReal - 1 / p.toReal) 0 = |1 / p.toReal - 1 / q.toReal| := by
      simpa only [neg_sub] using
        max_zero_add_max_neg_zero_eq_abs_self (1 / p.toReal - 1 / q.toReal)
    rw [mul_right_comm, mul_comm A B]
    dsimp [A, B]
    rw [← mul_pow, ← NNReal.rpow_add (by norm_num), hab,
      mul_comm (n : ℝ), NNReal.rpow_mul_natCast]
  exact hAB ▸ h

/-- The optimal UMD cube constant of a finite mixed-norm iterate is bounded by the
constant of the fixed ℓᵖ sequence space times its coordinate distortion. Infinite
optimal constants and the zero fibre are included. -/
theorem beta_qiuIterate_le (n : ℕ) :
    beta 𝕜 (QiuIterate p q E n) r ≤
      (2 : ℝ≥0∞) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) *
        beta 𝕜 (lp (fun _ : ℕ ↦ E) p) r := by
  by_cases ht : beta 𝕜 (lp (fun _ : ℕ ↦ E) p) r = ∞
  · simp [ht, (ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by norm_num)).ne']
  have h := ((cubeBound_beta_toNNReal ht).qiuIterate (q := q) n).beta_le
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _
      (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)),
    ENNReal.coe_ofNat, ENNReal.coe_toNNReal ht] using h

/-- For `1 < p < ∞` and `1 ≤ q ≤ ∞`, every finite iterate starting from the real or
complex scalar field has finite UMD constant at every real outer exponent greater than one. -/
theorem beta_qiuIterate_ne_top {𝕜 : Type*} [RCLike 𝕜]
    (hp : 1 < p) (hptop : p ≠ ∞) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    beta 𝕜 (QiuIterate p q 𝕜 n) (.ofReal r) ≠ ∞ := by
  have hpReal : 1 < p.toReal := by
    exact (ENNReal.toReal_lt_toReal (by norm_num) hptop).2 hp
  have hbase : beta 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (.ofReal p.toReal) ≠ ∞ := by
    rw [ENNReal.ofReal_toReal hptop, beta_lp hptop]
    simp only [ciSup_const]
    rw [← ENNReal.ofReal_toReal hptop, beta_hilbert hpReal]
    exact ENNReal.ofReal_ne_top
  have hseq := beta_ne_top_of_exponent hpReal.le hr hbase
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hseq)
    (beta_qiuIterate_le (p := p) (q := q) n)

end TauCeti.UMD
