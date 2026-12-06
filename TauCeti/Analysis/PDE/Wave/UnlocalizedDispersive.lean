/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.Analysis.PDE.Strichartz.Admissible
import TauCeti.Analysis.PDE.Wave.Knapp
import TauCeti.Analysis.PDE.Wave.Scaling
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded
import TauCeti.MeasureTheory.Function.LpSeminorm.AddHaar

/-!
# The half-wave propagator is not bounded from `L¹` to `L^∞`

On a nontrivial finite-dimensional real inner product space `E` of dimension `n`, the Schrödinger
propagator satisfies the dispersive estimate `‖exp(itΔ) g‖_∞ ≤ (4π|t|)^{-n/2} ‖g‖₁`, but the
half-wave propagator `W₊(t) = exp(itD)`, `D = √(-Δ)` (`TauCeti.halfWavePropagator`), has no such
estimate: for no time `t` is there a constant `C` with

`‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for every `g ∈ L²(E)`

(`TauCeti.not_exists_eLpNorm_halfWavePropagator_le`). This is why the dispersive estimate of the
wave equation, `‖W₊(t) Pⱼ g‖_∞ ≲ 2^{jn} (1 + 2^j |t|)^{-(n-1)/2} ‖g‖₁`, is stated for the
frequency-localized pieces `Pⱼ g` (`TauCeti.Analysis.PDE.Wave.Dispersive`), and why the
Strichartz estimates of the wave equation are assembled from those pieces rather than from a
dispersive estimate for `W₊(t)` itself. Since `W₋(t) = W₊(-t)` (`TauCeti.halfWavePropagator_neg`),
the same holds for the backward propagator.

## The argument

At `t = 0` the propagator is the identity, and no two `Lᵖ` norms are comparable on `L²(E)`
(`MeasureTheory.Measure.not_exists_eLpNorm_le_mul_eLpNorm`).

For `t ≠ 0`, suppose that `‖W₊(t) g‖_∞ ≤ C ‖g‖₁`.

* **Scaling.** Time and space scale alike for the wave equation:
  `W₊(t) (D_l g) = D_l (W₊(t / l) g)` (`TauCeti.halfWavePropagator_dilateLp`). Testing the
  estimate on `D_l g` therefore gives `‖W₊(s) g‖_∞ ≤ C |t|ⁿ |s|^{-n} ‖g‖₁` at every time `s` of the
  sign of `t`, and at the times of the other sign by duality, since `W₊(s)* = W₊(-s)`
  (`ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le`).
* **Strichartz estimates.** This is a dispersive estimate with the decay rate `σ = n`, so the
  abstract Strichartz theorem (`TauCeti.exists_enorm_integral_inner_apply_le_of_dispersive`) gives
  `‖W₊(s) f‖_{L^q_s L^r_x} ≤ C' ‖f‖₂` along the `σ`-admissible pair `(q, r) = (4, r)` with
  `1 / 4 + n / r = n / 2`.
* **The Knapp example.** The Knapp example
  (`TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le`) shows that any such estimate
  needs `2 / q + (n - 1) / r ≤ (n - 1) / 2`. Here `1 / r = 1 / 2 - 1 / (4n)`, and the condition
  would read `1 / 2 ≤ (n - 1) / (4n)`, which is false.

The genuine decay rate of the wave equation is `(n - 1) / 2 < n`, at frequencies `‖ξ‖ ≈ 1`; a
bound for `W₊(t)` on all of `L¹` would force the decay rate `n` that scaling dictates, and the Knapp
wave packets, which travel without dispersing over times of order `δ⁻²`, rule it out.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2 (the frequency-localized dispersive estimate
  (2.19) for the wave equation) and Section 2.3 (the Knapp example).
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace InnerProduct
open MeasureTheory MeasureTheory.Measure Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Scaling an `L¹ → L^∞` bound.** If `‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for every `g ∈ L²`, then testing
on the dilates `D_l g` gives `‖W₊(t / l) g‖_∞ ≤ C lⁿ ‖g‖₁` for every `l > 0`. -/
private theorem eLpNorm_halfWavePropagator_div_le {t : ℝ} {C : ℝ≥0∞}
    (h : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (halfWavePropagator ℂ t g) ∞ volume ≤ C * eLpNorm g 1 volume)
    {l : ℝ} (hl : 0 < l) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (halfWavePropagator ℂ (t / l) g) ∞ volume ≤
      C * ENNReal.ofReal (l ^ (finrank ℝ E : ℝ)) * eLpNorm g 1 volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have h1 := h (dilateLp volume ℝ 2 l hl g)
  rw [halfWavePropagator_dilateLp hl, eLpNorm_dilateLp, eLpNorm_dilateLp] at h1
  simp only [ENNReal.toReal_top, div_zero, zero_sub, ENNReal.toReal_one, div_one,
    ENNReal.toReal_ofNat] at h1
  -- Multiply by `l ^ (n / 2)`, which cancels `l ^ (-(n / 2))` and turns `l ^ (n - n / 2)`
  -- into `lⁿ`.
  have hcancel : ENNReal.ofReal (l ^ (n / 2)) * ENNReal.ofReal (l ^ (-(n / 2))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  have hcomb : ENNReal.ofReal (l ^ (n / 2)) * ENNReal.ofReal (l ^ (n - n / 2)) =
      ENNReal.ofReal (l ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl]
    ring_nf
  calc eLpNorm (halfWavePropagator ℂ (t / l) g) ∞ volume
      = ENNReal.ofReal (l ^ (n / 2)) * (ENNReal.ofReal (l ^ (-(n / 2))) *
          eLpNorm (halfWavePropagator ℂ (t / l) g) ∞ volume) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (l ^ (n / 2)) *
          (C * (ENNReal.ofReal (l ^ (n - n / 2)) * eLpNorm g 1 volume)) := by gcongr
    _ = C * ENNReal.ofReal (l ^ n) * eLpNorm g 1 volume := by
        rw [← hcomb]
        ring

/-- **The decay forced by an `L¹ → L^∞` bound, at times of the same sign.** If
`‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for every `g ∈ L²`, then `‖W₊(s) g‖_∞ ≤ C |t|ⁿ |s|^{-n} ‖g‖₁` at every
time `s` with `t / s > 0`. -/
private theorem eLpNorm_halfWavePropagator_le_of_div_pos {t : ℝ} {C : ℝ≥0}
    (h : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (halfWavePropagator ℂ t g) ∞ volume ≤ C * eLpNorm g 1 volume)
    {s : ℝ} (hts : 0 < t / s) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (halfWavePropagator ℂ s g) ∞ volume ≤
      ↑(C * ‖t‖₊ ^ finrank ℝ E) * ‖s‖ₑ ^ (-(finrank ℝ E : ℝ)) * eLpNorm g 1 volume := by
  set n := finrank ℝ E
  have hs : s ≠ 0 := by rintro rfl; simp at hts
  have ht : t ≠ 0 := by rintro rfl; simp at hts
  have hts' : t / (t / s) = s := div_div_cancel₀ ht
  have h1 := eLpNorm_halfWavePropagator_div_le h hts g
  rw [hts'] at h1
  -- `(t / s)ⁿ = |t|ⁿ |s|^{-n}`, since `t / s = |t| / |s|`.
  have hpow : ENNReal.ofReal ((t / s) ^ (n : ℝ)) = ‖t‖ₑ ^ n * ‖s‖ₑ ^ (-(n : ℝ)) := by
    rw [← abs_of_pos hts, abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _),
      div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (Nat.cast_nonneg _),
      ← ENNReal.ofReal_rpow_of_pos (abs_pos.2 hs), ← Real.eNorm_eq_ofReal_abs,
      ← Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast]
  rw [hpow] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_pow, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  ring

/-- **The decay forced by an `L¹ → L^∞` bound.** If `‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for every `g ∈ L²` at
some time `t ≠ 0`, then `‖W₊(s) g‖_∞ ≤ C |t|ⁿ |s|^{-n} ‖g‖₁` at every time `s ≠ 0`: at the times of
the sign of `t` by scaling, and at the others by duality, since `W₊(s)* = W₊(-s)`. -/
private theorem eLpNorm_halfWavePropagator_le_of_ne_zero {t : ℝ} (ht : t ≠ 0) {C : ℝ≥0}
    (h : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (halfWavePropagator ℂ t g) ∞ volume ≤ C * eLpNorm g 1 volume)
    {s : ℝ} (hs : s ≠ 0) (g : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (halfWavePropagator ℂ s g) ∞ volume ≤
      ↑(C * ‖t‖₊ ^ finrank ℝ E) * ‖s‖ₑ ^ (-(finrank ℝ E : ℝ)) * eLpNorm g 1 volume := by
  rcases (div_ne_zero ht hs).lt_or_gt with hts | hts
  · -- The adjoint `W₊(s)* = W₊(-s)` runs at a time of the sign of `t`.
    have hts' : 0 < t / -s := by rw [div_neg]; exact neg_pos.2 hts
    refine (halfWavePropagator ℂ s).eLpNorm_le_of_eLpNorm_adjoint_le (p := 1) (p' := ∞) (q := ∞)
      (q' := 1) (fun g ↦ ?_) g
    rw [adjoint_halfWavePropagator, ← eNorm_neg s]
    exact eLpNorm_halfWavePropagator_le_of_div_pos h hts' g
  · exact eLpNorm_halfWavePropagator_le_of_div_pos h hts g

/-- **The Strichartz estimates forced by an `L¹ → L^∞` bound.** If `‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for
every `g ∈ L²` at some time `t ≠ 0`, then `W₊` has the dispersive estimate with decay rate `n`, and
the abstract Strichartz theorem gives `‖W₊(s) f‖_{L^q_s L^r_x} ≤ C' ‖f‖₂` along every pair with
`2 ≤ q` and `1 / q + n / r = n / 2`, with `n > 1` when `q = 2`. -/
private theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_of_ne_zero [Nontrivial E] {t : ℝ}
    (ht : t ≠ 0) {C : ℝ≥0} (hC : ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (halfWavePropagator ℂ t g) ∞ volume ≤ C * eLpNorm g 1 volume)
    {q r : ℝ≥0∞} (hq : 2 ≤ q) (hq2 : q = 2 → 1 < (finrank ℝ E : ℝ)) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + finrank ℝ E * (r⁻¹).toReal = finrank ℝ E / 2) :
    ∃ C' : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun s ↦ eLpNorm (halfWavePropagator ℂ s f) r volume) q volume ≤ C' * ‖f‖ₑ := by
  have : ((1 - q⁻¹)⁻¹).HolderConjugate q :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hq)).symm
  have : ((1 - r⁻¹)⁻¹).HolderConjugate r := (ENNReal.HolderConjugate.inv_one_sub_inv' hr).symm
  have hM (s : ℝ) : ‖halfWavePropagator (E := E) ℂ s‖ₑ ≤ (1 : ℝ≥0) := by
    rw [ENNReal.coe_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (norm_phasePropagator_le _ _)
  -- The time pairings `W₊(s) W₊(s')* = W₊(s - s')` decay like `|s - s'|^{-n}`.
  have hD (s s' : ℝ) (hss' : s ≠ s') (g : Lp ℂ 2 (volume : Measure E)) :
      eLpNorm (halfWavePropagator ℂ s (((halfWavePropagator ℂ s')†) g)) ∞ volume ≤
        ↑(C * ‖t‖₊ ^ finrank ℝ E) * ‖s - s'‖ₑ ^ (-(finrank ℝ E : ℝ)) * eLpNorm g 1 volume := by
    rw [adjoint_halfWavePropagator, ← halfWavePropagator_add_apply, ← sub_eq_add_neg]
    exact eLpNorm_halfWavePropagator_le_of_ne_zero ht hC (sub_ne_zero.2 hss') g
  have hUm (G : ℝ → Lp ℂ 2 (volume : Measure E)) (hG : AEStronglyMeasurable G) :
      AEStronglyMeasurable fun s ↦ ((halfWavePropagator ℂ s)†) (G s) := by
    simp_rw [adjoint_halfWavePropagator]
    exact aestronglyMeasurable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG
  -- The weak estimate, tested against `L^{q'}_t L^{r'}_x`, gives the mixed norm by duality.
  obtain ⟨C', hC'⟩ := exists_enorm_integral_inner_apply_le_of_dispersive
    (H := Lp ℂ 2 (volume : Measure E)) (μ := (volume : Measure E)) (σ := finrank ℝ E)
    (p := (1 - q⁻¹)⁻¹) (r' := (1 - r⁻¹)⁻¹) (Nat.cast_pos.2 finrank_pos) hq hq2 hqr
    (C * ‖t‖₊ ^ finrank ℝ E) 1
  refine ⟨C', fun f ↦ (continuous_phasePropagator_apply sqrtNegLaplacianSymbol f)
    |>.aestronglyMeasurable |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
      (p' := (1 - q⁻¹)⁻¹) (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ ?_⟩
  refine hC' _ hM hD hUm f G hG.aestronglyMeasurable ?_
  simp_rw [adjoint_halfWavePropagator]
  exact integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG

/-- **The half-wave propagator has no dispersive estimate from `L¹` to `L^∞`.** On a nontrivial
finite-dimensional real inner product space `E`, for no time `t` and no constant `C` does the
half-wave propagator `W₊(t) = exp(itD)` satisfy

`‖W₊(t) g‖_∞ ≤ C ‖g‖₁` for every `g ∈ L²(E)`.

Unlike the Schrödinger propagator, `W₊(t)` therefore has a dispersive estimate only on the
frequency-localized pieces `Pⱼ g`. At `t = 0` the propagator is the identity. For `t ≠ 0`, scaling
would turn such a bound into the decay `|s|^{-n}` at every time `s ≠ 0`, the abstract Strichartz
theorem would then give a Strichartz estimate along a pair above the wave admissibility line, and
the Knapp example (`TauCeti.waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le`) rules that
out. -/
theorem not_exists_eLpNorm_halfWavePropagator_le [Nontrivial E] (t : ℝ) :
    ¬ ∃ C : ℝ≥0, ∀ g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (halfWavePropagator ℂ t g) ∞ volume ≤ C * eLpNorm g 1 volume := by
  rintro ⟨C, hC⟩
  rcases eq_or_ne t 0 with rfl | ht
  · -- `W₊(0)` is the identity, and no two `Lᵖ` norms are comparable on `L²`.
    refine Measure.not_exists_eLpNorm_le_mul_eLpNorm (F := ℂ) (volume : Measure E) 2
      ENNReal.top_ne_zero ENNReal.one_ne_top ⟨C, fun g ↦ ?_⟩
    simpa [halfWavePropagator_def] using hC g
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 finrank_pos
  -- The pair `(4, r)` with `1 / r = 1 / 2 - 1 / (4n)`, admissible for the decay rate `σ = n`.
  set a : ℝ := 1 / 2 - 1 / (4 * n)
  have h4n : 1 / (4 * n) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h4n0 : 0 < 1 / (4 * n) := by positivity
  have ha0 : 0 < a := by simp only [a]; linarith
  set r : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hrinv : r⁻¹ = ENNReal.ofReal a := inv_inv _
  have h4 : ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by rw [ENNReal.toReal_inv]; norm_num
  obtain ⟨C', hC'⟩ := exists_eLpNorm_eLpNorm_halfWavePropagator_le_of_ne_zero ht hC (q := 4)
    (r := r) (by norm_num) (fun h ↦ absurd h (by norm_num))
    (ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (by simp only [a]; linarith))) (by
      rw [h4, hrinv, ENNReal.toReal_ofReal ha0.le]
      simp only [a]
      field_simp
      ring)
  -- The Knapp example: the pair `(4, r)` lies above the wave admissibility line.
  have hK := waveAdmissible_of_eLpNorm_eLpNorm_halfWavePropagator_le (U := Set.univ)
    (by simp) (q := 4) (r := r) (by norm_num) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    ENNReal.coe_ne_top fun f _ ↦ hC' f
  rw [h4, hrinv, ENNReal.toReal_ofReal ha0.le] at hK
  have e : (n - 1) * a = (n - 1) / 2 - (n - 1) / (4 * n) := by simp only [a]; ring
  have hlt : (n - 1) / (4 * n) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end TauCeti
