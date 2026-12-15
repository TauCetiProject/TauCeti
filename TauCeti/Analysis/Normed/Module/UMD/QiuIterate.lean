/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.QiuIterate.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Embedding
import TauCeti.Analysis.Normed.Module.UMD.DirectSum
import TauCeti.Analysis.Normed.Module.UMD.Hilbert
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent

/-!
# Exponential upper bounds for iterated mixed-norm UMD constants

For finite `p`, the `n`th iterate of `X ↦ ℓ^p_2(ℓ^q_2(X))`, starting with `E`,
has UMD constant at most
`2 ^ (n * |1 / p - 1 / q|)` times the UMD constant of `ℓᵖ(ℕ; E)`, at every outer
exponent. The comparison retains deterministic real signs or complex phases. It
includes the zeroth iterate and the inner endpoints `q = 1, ∞`.

For scalar fibres and `1 < p < ∞`, the comparison space is UMD at every outer
exponent in `(1, ∞)`. Thus every finite iterate is UMD. On the diagonal `p = q`,
the comparison has constant one, uniformly in the number of iterations.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 3.11.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 316–319.
-/

public noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A cube bound for `ℓᵖ(ℕ; E)` gives a bound for the iterated mixed norm, with
loss `2 ^ (n * |1 / p - 1 / q|)`. The inner exponent `q` may be infinite. -/
theorem CubeBound.qiuIterate {C : ℝ≥0} (hC : CubeBound 𝕜 (lp (fun _ : ℕ ↦ E) p) r C)
    (hp : p ≠ ∞) (n : ℕ) :
    CubeBound 𝕜 (QiuIterate p q E n) r
      ((2 : ℝ≥0) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) * C) := by
  let e : QiuIterate.Coordinates n ↪ ℕ :=
    (Fintype.equivFin (QiuIterate.Coordinates n)).toEmbedding.trans Fin.valEmbedding
  have hfinite := hC.of_linearIsometry (e.piLpToLp (𝕜 := 𝕜) (E := E) hp)
  let A : ℝ≥0 := ⟨((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n, by positivity⟩
  let B : ℝ≥0 := ⟨((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n, by positivity⟩
  have hbound := hfinite.of_norm_bounds (A := A) (B := B)
    (QiuIterate.flatten (p := p) (q := q) (E := E) (𝕜 := 𝕜) n).toLinearMap
    (QiuIterate.norm_le_mul_norm_flatten n)
    (QiuIterate.norm_flatten_le n)
  have hconst : A * C * B =
      (2 : ℝ≥0) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) * C := by
    apply NNReal.coe_injective
    have hA : (A : ℝ) = ((2 : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0) ^ n := rfl
    have hB : (B : ℝ) = ((2 : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0) ^ n := rfl
    simp only [NNReal.coe_mul, hA, hB, NNReal.coe_rpow, NNReal.coe_ofNat]
    rw [mul_right_comm, ← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hsum : max (1 / q.toReal - 1 / p.toReal) 0 +
        max (1 / p.toReal - 1 / q.toReal) 0 = |1 / p.toReal - 1 / q.toReal| := by
      simpa only [neg_sub, add_comm] using
        max_zero_add_max_neg_zero_eq_abs_self (1 / p.toReal - 1 / q.toReal)
    rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [mul_comm]
  simpa only [hconst] using hbound

/-- The optimal UMD constant of the `n`th mixed-norm iterate has exponential upper
bound with base `2 ^ |1 / p - 1 / q|`, compared with `ℓᵖ(ℕ; E)`.
The outer exponent and the constant on the right may be infinite. -/
theorem beta_qiuIterate_le (hp : p ≠ ∞) (n : ℕ) :
    beta 𝕜 (QiuIterate p q E n) r ≤
      (2 : ℝ≥0∞) ^ ((n : ℝ) * |1 / p.toReal - 1 / q.toReal|) *
        beta 𝕜 (lp (fun _ : ℕ ↦ E) p) r := by
  by_cases ht : beta 𝕜 (lp (fun _ : ℕ ↦ E) p) r = ∞
  · simp [ht, (ENNReal.rpow_pos (by norm_num : (0 : ℝ≥0∞) < 2) (by simp)).ne']
  have h := ((cubeBound_beta_toNNReal ht).qiuIterate (q := q) hp n).beta_le
  have hn : 0 ≤ (n : ℝ) * |1 / p.toReal - 1 / q.toReal| := by positivity
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hn,
    ENNReal.coe_ofNat, ENNReal.coe_toNNReal ht] using h

/-- Every finite scalar mixed-norm iterate is UMD at every outer exponent greater
than one, over the real or complex field. The repeated outer exponent is finite and
greater than one; the repeated inner exponent may include either normed endpoint. -/
theorem beta_qiuIterate_ne_top {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p.toReal)
    {r : ℝ} (hr : 1 < r) (n : ℕ) :
    beta 𝕜 (QiuIterate p q 𝕜 n) (.ofReal r) ≠ ∞ := by
  have hptop : p ≠ ∞ := by
    intro h
    norm_num [h] at hp
  let : NormedSpace ℝ (lp (fun _ : ℕ ↦ 𝕜) p) := NormedSpace.restrictScalars ℝ 𝕜 _
  have hmatching : beta 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (.ofReal p.toReal) ≠ ∞ := by
    rw [ENNReal.ofReal_toReal hptop, beta_lp hptop]
    simpa only [ciSup_const, ENNReal.ofReal_toReal hptop] using
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (beta_hilbert_le (𝕜 := 𝕜) (E := 𝕜) hp)
  have hsource := beta_ne_top_of_exponent hp.le hr hmatching
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) hsource)
    (beta_qiuIterate_le (q := q) hptop n)

end TauCeti.UMD
