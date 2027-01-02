/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.OperatorIdeal.Integral
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

/-!
# Divided-difference Schur multipliers from odd imaginary powers

Let `Pᵢ` be pairwise orthogonal projections on a Hilbert space `H` and `Qⱼ` pairwise orthogonal
projections on a Hilbert space `K`, and let `aᵢ, a'ᵢ, bⱼ, b'ⱼ` be real labels with
`|a'ᵢ - b'ⱼ| ≤ L |aᵢ - bⱼ|`. For `aᵢ = λᵢ`, `bⱼ = μⱼ` the spectral values of two self-adjoint
operators with finite spectrum and `a' = F ∘ a`, `b' = F ∘ b` for an `L`-Lipschitz function `F`,
the operator
`A ↦ ∑_{aᵢ ≠ bⱼ} (a'ᵢ - b'ⱼ) / (aᵢ - bⱼ) Pᵢ A Qⱼ`
is the off-diagonal divided-difference Schur multiplier of `F`, which sends `A V - V B` to the
off-diagonal part of `F(A) V - V F(B)`. Bounding it on `S_p` is how Lipschitz estimates for
quasicommutators reduce to Fourier multiplier estimates.

This file bounds it in the extended Schatten gauge `‖·‖_p` (`TauCeti.schattenGauge`) by the
*odd imaginary powers* `A ↦ ∑_{aᵢ ≠ bⱼ} sign(aᵢ - bⱼ) |aᵢ - bⱼ| ^ (iσ) Pᵢ A Qⱼ`, the spectral Schur
multipliers of the symbols `x ↦ sign x |x| ^ (iσ)`, `σ ∈ ℝ`. If these have norm at most
`M (1 + |σ|)` for the labels `a, b`, and `M' (1 + |σ|)` for the labels `a', b'`, then the
divided-difference Schur multiplier has norm at most `c L M M'`, with an absolute constant `c`
(`TauCeti.schattenGauge_sum_sum_ite_ne_div_smul_comp_comp_le`). The linear growth in `σ` is the
growth of the Mihlin norm of `x ↦ sign x |x| ^ (iσ)`.

The quotient is represented by imaginary powers. Fix a Schwartz function `ψ` with `ψ w = exp w`
for `w ≤ 0` (`SchwartzMap.exists_eq_exp_of_nonpos`). For `d ≠ 0`, `e ≠ 0` with `|d| ≤ L |e|`,
the point `w = log |d| - log L - log |e|` is nonpositive, so Fourier inversion gives
`d / (L e) = sign d sign e ψ(w) = ∫ 𝓕ψ(r) L ^ (-2πir) sign d |d| ^ (2πir) sign e |e| ^ (-2πir) dr`.
Blockwise, the integrand is the odd imaginary power of order `2πr` for the labels `a', b'` applied
after the one of order `-2πr` for the labels `a, b`
(`ContinuousLinearMap.sum_sum_smul_comp_sum_sum_smul_comp_comp_comp`), and Minkowski's inequality
in `S_p` (`TauCeti.OperatorGauge.map_sum_integral_smul_le`) gives the bound with
`c = ∫ ‖𝓕ψ(r)‖ (1 + 2π|r|)² dr`, which is finite because `𝓕ψ` is a Schwartz function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Sections 5.4 and 5.7.
* D. Potapov and F. Sukochev, *Operator-Lipschitz functions in Schatten–von Neumann classes*,
  Acta Math. 207 (2011), 375–389.
-/

public section

noncomputable section

open ContinuousLinearMap Complex MeasureTheory Real
open scoped ENNReal FourierTransform Function NNReal SchwartzMap StarRing

namespace TauCeti

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : ι → H →L[ℂ] H} {Q : κ → K →L[ℂ] K} {s : Finset ι} {t : Finset κ}

/-- The odd imaginary power `sign z |z| ^ (iσ)`, written as a complex exponential; it vanishes
at `z = 0`. -/
private def oddExp (σ z : ℝ) : ℂ := (SignType.sign z : ℂ) * exp (((σ * Real.log |z| : ℝ) : ℂ) * I)

private theorem ite_ne_sign_mul_cpow_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (σ x y : ℝ) (X : E) :
    (if x ≠ y then ((SignType.sign (x - y) : ℂ) * ((|x - y| : ℝ) : ℂ) ^ ((σ : ℂ) * I)) • X
      else 0) = oddExp σ (x - y) • X := by
  split_ifs with h
  · congr 1
    rw [oddExp, cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.2 (sub_ne_zero.2 h)),
      ← ofReal_log (abs_nonneg _)]
    push_cast
    ring_nf
  · simp [oddExp, not_not.1 h]

private theorem norm_oddExp_le (σ z : ℝ) : ‖oddExp σ z‖ ≤ 1 := by
  rw [oddExp, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  rcases lt_trichotomy z 0 with h | h | h <;> simp [sign_neg, sign_pos, h]

private theorem continuous_oddExp (z : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun r ↦ oddExp (f r) z := by
  unfold oddExp
  fun_prop

/-- The integrand of the representation below is integrable: it is `𝓕ψ` times a factor of
modulus at most one. -/
private theorem integrable_fourier_mul_oddExp (ψ : 𝓢(ℝ, ℂ)) (L d e : ℝ) :
    Integrable fun r : ℝ ↦ 𝓕 ψ r * (exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
      (oddExp (2 * π * r) d * oddExp (-(2 * π * r)) e)) := by
  have hcont : Continuous fun r : ℝ ↦ exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
      (oddExp (2 * π * r) d * oddExp (-(2 * π * r)) e) :=
    (by fun_prop : Continuous fun r : ℝ ↦ exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I)).mul
      ((continuous_oddExp d (by fun_prop)).mul (continuous_oddExp e (by fun_prop)))
  refine (𝓕 ψ).integrable.norm.mono' ((𝓕 ψ).continuous.mul hcont).aestronglyMeasurable
    (.of_forall fun r ↦ ?_)
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_oddExp_le _ _)).trans (norm_oddExp_le _ _))

/-- **The quotient as a superposition of imaginary powers.** If `ψ = exp` on `(-∞, 0]`, then for
`e ≠ 0` and `|d| ≤ L |e|`, Fourier inversion of `ψ` at `log |d| - log L - log |e| ≤ 0` writes
`d / (L e)` as the integral of `𝓕ψ(r)` against
`L ^ (-2πir) sign d |d| ^ (2πir) sign e |e| ^ (-2πir)`. -/
private theorem ofReal_div_mul_eq_integral {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ w ≤ 0, ψ w = Real.exp w)
    {d e L : ℝ} (he : e ≠ 0) (hL : 0 < L) (hde : |d| ≤ L * |e|) :
    (((d / (L * e)) : ℝ) : ℂ) = ∫ r : ℝ, 𝓕 ψ r *
      (exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
        (oddExp (2 * π * r) d * oddExp (-(2 * π * r)) e)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [oddExp]
  set w := Real.log |d| - Real.log L - Real.log |e| with hw_def
  have hw : w ≤ 0 := by
    have := Real.log_le_log (abs_pos.2 hd) hde
    rw [Real.log_mul hL.ne' (abs_ne_zero.2 he)] at this
    linarith
  -- Fourier inversion at `w`.
  have hinv : (ψ w : ℂ) = ∫ r : ℝ, exp (((2 * π * r * w : ℝ) : ℂ) * I) * 𝓕 ψ r := by
    have h : 𝓕⁻ (𝓕 ψ) = ψ := FourierPair.fourierInv_fourier_eq ψ
    rw [show ψ w = (𝓕⁻ (𝓕 ψ)) w by rw [h], SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 1
    ext r
    push_cast
    ring_nf
  have hval : Real.exp w = |d| / (L * |e|) := by
    rw [hw_def, Real.exp_sub, Real.exp_sub, Real.exp_log (abs_pos.2 hd), Real.exp_log hL,
      Real.exp_log (abs_pos.2 he), div_div]
  -- The three unimodular factors combine to `exp (2πi r w)`.
  have hrw (r : ℝ) : 𝓕 ψ r * (exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
      (oddExp (2 * π * r) d * oddExp (-(2 * π * r)) e)) =
      ((SignType.sign d : ℂ) * SignType.sign e) *
        (exp (((2 * π * r * w : ℝ) : ℂ) * I) * 𝓕 ψ r) := by
    have : exp (((2 * π * r * w : ℝ) : ℂ) * I) =
        exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
          exp (((2 * π * r * Real.log |d| : ℝ) : ℂ) * I) *
          exp (((-(2 * π * r) * Real.log |e| : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hw_def]
      congr 1
      push_cast
      ring
    rw [this, oddExp, oddExp]
    ring
  simp_rw [hrw]
  rw [integral_const_mul, ← hinv, hψ w hw, hval]
  push_cast
  rcases hd.lt_or_gt with hd | hd <;> rcases he.lt_or_gt with he' | he' <;>
    simp [sign_neg, sign_pos, abs_of_neg, abs_of_pos, hd, he'] <;> field_simp

/-- The core estimate: for `L > 0`, the divided-difference Schur multiplier is `L` times the
integral of `𝓕ψ(r) L ^ (-2πir)` times the Schur multiplier with symbol the product of the odd
imaginary powers of orders `2πr` and `-2πr`, so its gauge is at most `L ∫ ‖𝓕ψ(r)‖ B(r) dr` for
any bound `B(r)` of the latter. -/
private theorem schattenGauge_sum_sum_div_smul_comp_comp_le_lintegral
    {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ w ≤ 0, ψ w = Real.exp w) {a a' : ι → ℝ} {b b' : κ → ℝ} {L : ℝ}
    (hLpos : 0 < L) (hL : ∀ i ∈ s, ∀ j ∈ t, |a' i - b' j| ≤ L * |a i - b j|)
    {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) {B : ℝ → ℝ≥0∞}
    (hB : ∀ r, schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
      (oddExp (2 * π * r) (a' i - b' j) * oddExp (-(2 * π * r)) (a i - b j)) •
        P i ∘L A ∘L Q j) ≤ B r) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
        (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j) ≤
      ENNReal.ofReal L * ∫⁻ r, ‖𝓕 ψ r‖ₑ * B r := by
  -- The integrand: the weight `𝓕ψ(r) L ^ (-2πir)` times two odd imaginary powers.
  let c : ℝ → ι → κ → ℂ := fun r i j ↦ 𝓕 ψ r *
    (exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I) *
      (oddExp (2 * π * r) (a' i - b' j) * oddExp (-(2 * π * r)) (a i - b j)))
  -- Its integral is the divided difference divided by `L`.
  have hc (i : ι) (hi : i ∈ s) (j : κ) (hj : j ∈ t) :
      (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) = (L : ℂ) * ∫ r, c r i j := by
    rcases eq_or_ne (a i) (b j) with h | h
    · simp [c, oddExp, h]
    rw [← ofReal_div_mul_eq_integral hψ (sub_ne_zero.2 h) hLpos (hL i hi j hj)]
    push_cast
    field_simp
  have hsum : ∑ i ∈ s, ∑ j ∈ t, (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j =
      (L : ℂ) • ∑ i ∈ s, ∑ j ∈ t, (∫ r, c r i j) • P i ∘L A ∘L Q j := by
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hc i hi j hj]
  rw [hsum, schattenGauge_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
  gcongr
  -- Minkowski's inequality, over the index set `s ×ˢ t` of the blocks.
  have hmink := (schattenOperatorGauge p K H).map_sum_integral_smul_le (s := s ×ˢ t)
    (X := fun k ↦ P k.1 ∘L A ∘L Q k.2) (fun k _ ↦ (schattenOperatorGauge_apply p _).trans_lt <|
      (schattenGauge_comp_comp_le p _ _ _).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top))
    (f := fun r k ↦ c r k.1 k.2) fun k _ ↦ integrable_fourier_mul_oddExp ψ L _ _
  simp only [schattenOperatorGauge_apply, Finset.sum_product] at hmink
  refine hmink.trans (lintegral_mono fun r ↦ ?_)
  -- Pull out the scalar `𝓕ψ(r) L ^ (-2πir)`, of modulus `‖𝓕ψ(r)‖`.
  have hfac : ∑ i ∈ s, ∑ j ∈ t, c r i j • P i ∘L A ∘L Q j =
      (𝓕 ψ r * exp (((-(2 * π * r) * Real.log L : ℝ) : ℂ) * I)) •
        ∑ i ∈ s, ∑ j ∈ t, (oddExp (2 * π * r) (a' i - b' j) *
          oddExp (-(2 * π * r)) (a i - b j)) • P i ∘L A ∘L Q j := by
    simp only [Finset.smul_sum, smul_smul, c, mul_assoc]
  rw [hfac, schattenGauge_smul, eNorm_mul, eNorm_exp_ofReal_mul_I, mul_one]
  gcongr
  exact hB r

/-- **Divided-difference Schur multipliers from odd imaginary powers.** Let `Pᵢ` and `Qⱼ` be
pairwise orthogonal projections and let the labels satisfy `|a'ᵢ - b'ⱼ| ≤ L |aᵢ - bⱼ|`. Suppose
the odd imaginary powers `A ↦ ∑_{aᵢ ≠ bⱼ} sign(aᵢ - bⱼ) |aᵢ - bⱼ| ^ (iσ) Pᵢ A Qⱼ` have Schatten
norm at most `M (1 + |σ|)`, and those for the labels `a', b'` at most `M' (1 + |σ|)`, for every
`σ ∈ ℝ`. Then for every Schwartz function `ψ` with `ψ = exp` on `(-∞, 0]` and every `A ∈ S_p`,
`‖∑_{aᵢ ≠ bⱼ} (a'ᵢ - b'ⱼ) / (aᵢ - bⱼ) Pᵢ A Qⱼ‖_p ≤ c L M M' ‖A‖_p`
with `c = ∫ ‖𝓕ψ(r)‖ (1 + 2π|r|)² dr < ∞`. Such a `ψ` exists by
`SchwartzMap.exists_eq_exp_of_nonpos`. -/
theorem schattenGauge_sum_sum_ite_ne_div_smul_comp_comp_le
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
    {ψ : 𝓢(ℝ, ℂ)} (hψ : ∀ w ≤ 0, ψ w = Real.exp w)
    {a a' : ι → ℝ} {b b' : κ → ℝ} {L M M' : ℝ≥0}
    (hL : ∀ i ∈ s, ∀ j ∈ t, |a' i - b' j| ≤ L * |a i - b j|)
    (hM : ∀ (σ : ℝ) (A : K →L[ℂ] H), schattenGauge p A < ∞ →
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
        ((SignType.sign (a i - b j) : ℂ) * ((|a i - b j| : ℝ) : ℂ) ^ ((σ : ℂ) * I)) •
          P i ∘L A ∘L Q j else 0) ≤ M * (1 + ‖σ‖ₑ) * schattenGauge p A)
    (hM' : ∀ (σ : ℝ) (A : K →L[ℂ] H), schattenGauge p A < ∞ →
      schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a' i ≠ b' j then
        ((SignType.sign (a' i - b' j) : ℂ) * ((|a' i - b' j| : ℝ) : ℂ) ^ ((σ : ℂ) * I)) •
          P i ∘L A ∘L Q j else 0) ≤ M' * (1 + ‖σ‖ₑ) * schattenGauge p A)
    {A : K →L[ℂ] H} (hA : schattenGauge p A < ∞) :
    schattenGauge p (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
        (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j else 0) ≤
      L * M * M' * ENNReal.ofReal (∫ r, ‖𝓕 ψ r‖ * (1 + |2 * π * r|) ^ 2) *
        schattenGauge p A := by
  -- Division by zero makes the condition `aᵢ ≠ bⱼ` redundant.
  have hite : (∑ i ∈ s, ∑ j ∈ t, if a i ≠ b j then
      (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j else 0) =
      ∑ i ∈ s, ∑ j ∈ t, (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      ite_eq_left_iff.2 fun h ↦ by simp [not_not.1 h]
  rw [hite]
  rcases eq_or_ne L 0 with rfl | hL0
  · -- For `L = 0` every numerator vanishes.
    have h0 : ∑ i ∈ s, ∑ j ∈ t, (((a' i - b' j) / (a i - b j) : ℝ) : ℂ) • P i ∘L A ∘L Q j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp [show a' i = b' j by simpa [sub_eq_zero] using hL i hi j hj]
    rw [h0, (schattenGauge_eq_zero_iff p).2 rfl]
    positivity
  -- The composition of the odd imaginary powers of orders `-2πr` and `2πr`.
  have hB (r : ℝ) : schattenGauge p (∑ i ∈ s, ∑ j ∈ t,
      (oddExp (2 * π * r) (a' i - b' j) * oddExp (-(2 * π * r)) (a i - b j)) •
        P i ∘L A ∘L Q j) ≤
      M' * (1 + ‖2 * π * r‖ₑ) * (M * (1 + ‖2 * π * r‖ₑ) * schattenGauge p A) := by
    have hX := hM (-(2 * π * r)) A hA
    simp only [ite_ne_sign_mul_cpow_smul, eNorm_neg] at hX
    have hY := hM' (2 * π * r) _ (hX.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, eNorm_lt_top⟩)) hA))
    simp only [ite_ne_sign_mul_cpow_smul,
      sum_sum_smul_comp_sum_sum_smul_comp_comp_comp hP hPo hQ hQo] at hY
    exact hY.trans (mul_le_mul' le_rfl hX)
  refine (schattenGauge_sum_sum_div_smul_comp_comp_le_lintegral p hψ
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)) hL hA hB).trans (le_of_eq ?_)
  -- Evaluate the integral of the weight.
  have hw (r : ℝ) : ‖𝓕 ψ r‖ₑ * (M' * (1 + ‖2 * π * r‖ₑ) * (M * (1 + ‖2 * π * r‖ₑ) *
      schattenGauge p A)) =
      ENNReal.ofReal (‖𝓕 ψ r‖ * (1 + |2 * π * r|) ^ 2) * (M * M' * schattenGauge p A) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one, ofReal_norm,
      ← Real.eNorm_eq_ofReal_abs]
    ring
  -- The weight is integrable: `(1 + |2πr|)² ≤ 2 (1 + |2πr|²)`.
  have hint : Integrable fun r : ℝ ↦ ‖𝓕 ψ r‖ * (1 + |2 * π * r|) ^ 2 :=
    (((𝓕 ψ).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) 2).const_mul 2).mono'
      ((𝓕 ψ).continuous.norm.mul (by fun_prop)).aestronglyMeasurable (.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (by positivity), div_self two_ne_zero, Real.rpow_one, smul_eq_mul,
          Real.norm_eq_abs]
        nlinarith [mul_nonneg (norm_nonneg (𝓕 ψ r)) (sq_nonneg (|2 * π * r| - 1)),
          sq_abs (2 * π * r)])
  simp only [hw]
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hA.ne),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun r ↦ by positivity), ENNReal.ofReal_coe_nnreal]
  ring

end TauCeti
