/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Embeddings between approximation spaces

For an approximation scheme `A` for a quasi-norm `N`, the approximation spaces `A^s_q`
(`TauCeti.ApproximationScheme.approxSpace`) decrease as the smoothness `s` increases and, at a
fixed smoothness, increase with the exponent `q`:

* `A^s_q ⊆ A^t_r` for `t < s` and all exponents `q ≠ 0` and `r`;
* `A^s_q ⊆ A^t_r` for `t ≤ s` and `0 < q ≤ r`.

Both embeddings come with explicit constants for the dyadic approximation quasi-norm
`N f + ‖(2^{ks} E_{2^k}(f))_k‖_{ℓ_q}` (`TauCeti.ApproximationScheme.approxNormDyadic`). For
`t ≤ s` and `q ≤ r` the constant is `1`, by the embedding `ℓ_q ⊆ ℓ_r` of norm `1`. For `t < s`
the weighted errors `2^{ks} E_{2^k}(f)` are bounded by the `ℓ_q` quasi-norm, and the extra decay
`2^{-k(s - t)}` lies in every `ℓ_r`, which gives the constant
`(1 - 2^{-(s - t) r})^{-1/r}`, the `ℓ_r` norm of `(2^{-k(s - t)})_k`; it is `1` for `r = ∞`.
Through the equivalence of the dyadic quasi-norm with Pietsch's quasi-norm
(`TauCeti.ApproximationScheme.approxNorm`), Pietsch's quasi-norms satisfy the same embeddings
with constants depending only on `s`, `t`, `q` and `r`. At a fixed exponent `q`, Pietsch's
quasi-norm increases with the smoothness, with constant `1`.

The exponent `q = 0` is excluded on the larger side, since `A^s_0` is the whole group.

## Main results

* `TauCeti.ApproximationScheme.approxNormDyadic_le_approxNormDyadic`: for `t ≤ s` and
  `0 < q ≤ r`, the dyadic quasi-norm with parameters `t`, `r` is at most the one with `s`, `q`.
* `TauCeti.ApproximationScheme.approxNormDyadic_le_mul_approxNormDyadic`: for `t ≤ s`, `q ≠ 0`
  and every `r`, the same with the constant `(1 - 2^{-(s - t) r})^{-1/r}`, finite for `t < s`.
* `TauCeti.ApproximationScheme.approxNorm_le_approxNorm`: Pietsch's quasi-norm increases with
  the smoothness.
* `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_approxNorm_of_le` and
  `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_approxNorm_of_lt`: the two embeddings for
  Pietsch's quasi-norms.
* `TauCeti.ApproximationScheme.approxSpace_le_approxSpace_of_le` and
  `TauCeti.ApproximationScheme.approxSpace_le_approxSpace_of_lt`: the inclusions of the
  approximation spaces.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer,
  1993, Chapter 7, §9.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N) {s t : ℝ} {q r : ℝ≥0∞}

/-- At a fixed exponent `q`, Pietsch's approximation quasi-norm increases with the smoothness: for
`t ≤ s`, `‖((n + 1)^{t - 1/q} E_n(f))_n‖_{ℓ_q} ≤ ‖((n + 1)^{s - 1/q} E_n(f))_n‖_{ℓ_q}`. -/
theorem approxNorm_le_approxNorm (hts : t ≤ s) (q : ℝ≥0∞) (f : X) :
    A.approxNorm t q f ≤ A.approxNorm s q f := by
  rw [approxNorm_def, approxNorm_def]
  refine eLpNorm_mono_eNorm .of_discrete fun n ↦ ?_
  simp only [eNorm_eq_self]
  gcongr
  exact le_add_self

/-- **Embedding of approximation spaces at a smaller smoothness and a larger exponent.** For
`t ≤ s` and `0 < q ≤ r`, the dyadic approximation quasi-norm with smoothness `t` and exponent `r`
is at most the one with smoothness `s` and exponent `q`, with constant `1`. -/
theorem approxNormDyadic_le_approxNormDyadic (hts : t ≤ s) (hq : q ≠ 0) (hqr : q ≤ r) (f : X) :
    A.approxNormDyadic t r f ≤ A.approxNormDyadic s q f := by
  rw [approxNormDyadic_def, approxNormDyadic_def]
  gcongr N f + ?_
  calc eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (t * k) * A.approxError (2 ^ k) f) r count
      ≤ eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) r count := by
        refine eLpNorm_mono_eNorm .of_discrete fun k ↦ ?_
        simp only [eNorm_eq_self]
        gcongr
        exact one_le_two
    _ ≤ _ := eLpNorm_count_le_of_exponent_le hq hqr _

/-- The `ℓ_r` norm of the geometric sequence `(2^{-(s - t) k})_k` for `t ≤ s`. -/
private theorem eLpNorm_count_two_rpow_neg_pow (hts : t ≤ s) (hr : r ≠ 0) :
    eLpNorm (fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k) r count =
      (1 - 2 ^ (-(s - t) * r.toReal))⁻¹ ^ (1 / r.toReal) := by
  rw [eLpNorm_count_pow _ hr, ENNReal.rpow_mul]
  simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two (show -(s - t) ≤ 0 by linarith)

/-- The constant `(1 - 2^{-(s - t) r})^{-1/r}` of the embedding for `t < s` is finite. -/
private theorem rpow_inv_one_sub_two_rpow_ne_top (hts : t < s) (r : ℝ≥0∞) :
    (1 - 2 ^ (-(s - t) * r.toReal))⁻¹ ^ (1 / r.toReal) ≠ ∞ := by
  rcases eq_or_ne r.toReal 0 with hr | hr
  · simp [hr]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.2 ?_)
  refine (tsub_pos_of_lt (ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two ?_)).ne'
  have : 0 < r.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
  nlinarith

/-- **Embedding of approximation spaces at a smaller smoothness.** For `t ≤ s`, `q ≠ 0` and every
exponent `r`, the dyadic approximation quasi-norm with smoothness `t` and exponent `r` is at most
`(1 - 2^{-(s - t) r})^{-1/r}` times the one with smoothness `s` and exponent `q`. The constant is
the `ℓ_r` norm of `(2^{-k(s - t)})_k`; it is `1` for `r = ∞`, and it is finite for `t < s`. -/
theorem approxNormDyadic_le_mul_approxNormDyadic (hts : t ≤ s) (hq : q ≠ 0) (r : ℝ≥0∞)
    (f : X) : A.approxNormDyadic t r f ≤
      (1 - 2 ^ (-(s - t) * r.toReal))⁻¹ ^ (1 / r.toReal) * A.approxNormDyadic s q f := by
  set c : ℝ≥0∞ := (1 - 2 ^ (-(s - t) * r.toReal))⁻¹ ^ (1 / r.toReal) with hc
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [hc] using A.le_approxNormDyadic s q f
  set M := eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count
  have hgeom := eLpNorm_count_two_rpow_neg_pow hts hr
  have hc1 : 1 ≤ c := by
    rw [hc, ← hgeom]
    simpa using eNorm_le_eLpNorm_count (fun k : ℕ ↦ ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k) 0 hr
  -- `2^{tk} E_{2^k}(f) = 2^{-(s - t) k} 2^{sk} E_{2^k}(f) ≤ 2^{-(s - t) k} M`
  have hpt (k : ℕ) : (2 : ℝ≥0∞) ^ (t * k) * A.approxError (2 ^ k) f ≤
      M * ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k := by
    calc (2 : ℝ≥0∞) ^ (t * k) * A.approxError (2 ^ k) f
        = ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k * ((2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) := by
          rw [← mul_assoc, ← ENNReal.rpow_mul_natCast,
            ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
          ring_nf
      _ ≤ ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k * M := by
          gcongr
          simpa using eNorm_le_eLpNorm_count
            (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) k hq
      _ = M * ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k := mul_comm _ _
  rw [approxNormDyadic_def, approxNormDyadic_def]
  calc N f + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (t * k) * A.approxError (2 ^ k) f) r count
      ≤ N f + eLpNorm (fun k : ℕ ↦ M * ((2 : ℝ≥0∞) ^ (-(s - t))) ^ k) r count := by
        gcongr N f + ?_
        exact eLpNorm_mono_eNorm .of_discrete fun k ↦ by simpa using hpt k
    _ = N f + M * c := by rw [eLpNorm_const_mul_ennreal .of_discrete, hgeom]
    _ ≤ c * N f + c * M := by
        rw [mul_comm M]
        gcongr
        exact le_mul_of_one_le_left zero_le hc1
    _ = c * (N f + M) := (mul_add _ _ _).symm

/-- **Embedding for Pietsch's quasi-norms at a smaller smoothness and a larger exponent.** For
`t ≤ s` and `0 < q ≤ r` there is a constant `C`, depending only on `s`, `t`, `q` and `r`, such
that `A.approxNorm t r f ≤ C * A.approxNorm s q f` for every quasi-norm `N` on every space `X`,
every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNorm_le_mul_approxNorm_of_le (hts : t ≤ s) (hq : q ≠ 0) (hqr : q ≤ r) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNorm t r f ≤ C * A.approxNorm s q f := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic t r
  obtain ⟨C₂, hC₂⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  refine ⟨C₁ * C₂, fun A f ↦ ?_⟩
  calc A.approxNorm t r f ≤ C₁ * A.approxNormDyadic t r f := hC₁ A f
    _ ≤ C₁ * (C₂ * A.approxNorm s q f) := by
        grw [A.approxNormDyadic_le_approxNormDyadic hts hq hqr f, hC₂ A f]
    _ = (C₁ * C₂ : ℝ≥0) * A.approxNorm s q f := by
        push_cast
        ring

/-- **Embedding for Pietsch's quasi-norms at a smaller smoothness.** For `t < s`, `q ≠ 0` and every
exponent `r` there is a constant `C`, depending only on `s`, `t`, `q` and `r`, such that
`A.approxNorm t r f ≤ C * A.approxNorm s q f` for every quasi-norm `N` on every space `X`, every
approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNorm_le_mul_approxNorm_of_lt (hts : t < s) (hq : q ≠ 0) (r : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNorm t r f ≤ C * A.approxNorm s q f := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic t r
  obtain ⟨C₂, hC₂⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0,
      (D : ℝ≥0∞) = (1 - 2 ^ (-(s - t) * r.toReal))⁻¹ ^ (1 / r.toReal) :=
    ⟨_, ENNReal.coe_toNNReal (rpow_inv_one_sub_two_rpow_ne_top hts r)⟩
  refine ⟨C₁ * D * C₂, fun A f ↦ ?_⟩
  calc A.approxNorm t r f ≤ C₁ * A.approxNormDyadic t r f := hC₁ A f
    _ ≤ C₁ * (D * (C₂ * A.approxNorm s q f)) := by
        grw [A.approxNormDyadic_le_mul_approxNormDyadic hts.le hq r f, hC₂ A f, hD]
    _ = (C₁ * D * C₂ : ℝ≥0) * A.approxNorm s q f := by
        push_cast
        ring

/-- **Inclusion of approximation spaces at a smaller smoothness and a larger exponent**:
`A^s_q ⊆ A^t_r` for `t ≤ s` and `0 < q ≤ r`. -/
theorem approxSpace_le_approxSpace_of_le (hts : t ≤ s) (hq : q ≠ 0) (hqr : q ≤ r) :
    A.approxSpace s q ≤ A.approxSpace t r := fun f hf ↦ by
  rw [mem_approxSpace_iff_approxNormDyadic_lt_top (ne_bot_of_le_ne_bot hq hqr)]
  exact (A.approxNormDyadic_le_approxNormDyadic hts hq hqr f).trans_lt
    ((mem_approxSpace_iff_approxNormDyadic_lt_top hq).1 hf)

/-- **Inclusion of approximation spaces at a smaller smoothness**: `A^s_q ⊆ A^t_r` for `t < s`,
`q ≠ 0` and every exponent `r`. -/
theorem approxSpace_le_approxSpace_of_lt (hts : t < s) (hq : q ≠ 0) (r : ℝ≥0∞) :
    A.approxSpace s q ≤ A.approxSpace t r := fun f hf ↦ by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [mem_approxSpace_iff_approxNormDyadic_lt_top hr]
  exact (A.approxNormDyadic_le_mul_approxNormDyadic hts.le hq r f).trans_lt <| ENNReal.mul_lt_top
    (rpow_inv_one_sub_two_rpow_ne_top hts r).lt_top
    ((mem_approxSpace_iff_approxNormDyadic_lt_top hq).1 hf)

end ApproximationScheme

end TauCeti
