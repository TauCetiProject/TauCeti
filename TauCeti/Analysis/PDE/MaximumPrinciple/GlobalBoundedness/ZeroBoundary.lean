/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounds by the data for weak solutions with zero boundary values

Let `Ω ⊆ ℝⁿ` be open with finite measure and let `w ∈ H¹₀(Ω)` be the weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼw) + c w = f + ∂ᵢFⁱ` in `Ω`, `w = 0` on `∂Ω`,

with `a` measurable and uniformly elliptic with constants `λ ≤ Λ`, `c ≥ 0` bounded and measurable,
`f ∈ L^q(Ω)` with `q > n`, and `F` bounded. This file bounds both the supremum and the `H¹` norm of
`w` by the data (`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`):

`|w| ≤ C (‖f‖_{L^q} + ‖F‖_{L^∞}) / λ` and `‖w‖_{H¹(Ω)} ≤ C (‖f‖_{L^q} + ‖F‖_{L^∞}) / λ`,

with `C` depending only on `n`, `q`, `|Ω|` and the normalization of the Haar measure. Neither `Λ`
nor the bound for `c` enters. The regularity estimates up to the boundary carry the supremum and the
`H¹` norm of the solution on their right-hand side; this bound removes them.

## The argument

The supremum bound is Stampacchia's
(`TauCeti.PDE.exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule`, Gilbarg–Trudinger, Theorem 8.16)
at an exponent `r > max 2 n` with `r / 2 ≤ q`. Testing the equation with `w` itself gives

`λ ‖∇w‖²_{L²} ≤ ‖f‖_{L¹} ‖w‖_{L^∞} + ‖F‖_{L²} ‖∇w‖_{L²}`,

and the supremum bound turns this into a bound for `‖∇w‖_{L²}`. Pairing `f` with the supremum of `w`
avoids asking for `f ∈ L²(Ω)`, which `q > n` does not give on the line.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer 2001, Theorems 8.3 and 8.16.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- A quadratic inequality `t² ≤ A Q² + B Q t` bounds `t` linearly in `Q`. -/
private theorem le_mul_of_sq_le {t A B Q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (h : t ^ 2 ≤ A * Q ^ 2 + B * Q * t) : t ≤ (A + B + 1) * Q := by
  by_contra! hlt
  have hAB : 0 ≤ (A + B) * Q := by positivity
  have hQt : Q ≤ t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hQt (mul_nonneg hA hQ),
    mul_pos (hAB.trans_lt (by linarith : (A + B) * Q < t)) (by linarith : 0 < t - (A + B) * Q)]

/-- For `d ≥ 1` and `q > d` there is an exponent `r > max 2 d` with `r / 2 ≤ q`: `r = 2q` if
`q < ∞`, and `r = d + 2` if `q = ∞`. Stampacchia's bound for a datum in `L^q` applies at this
exponent. -/
theorem exists_two_lt_and_natCast_lt_and_div_two_le {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞}
    (hdq : (d : ℝ≥0∞) < q) :
    ∃ r : ℝ≥0, 2 < (r : ℝ) ∧ (d : ℝ) < r ∧ ((r / 2 : ℝ≥0) : ℝ≥0∞) ≤ q := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases eq_or_ne q ⊤ with rfl | hq
  · exact ⟨d + 2, by push_cast; linarith, by push_cast; linarith, le_top⟩
  have hdq' : (d : ℝ) < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hdq
  refine ⟨2 * q.toNNReal, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · rw [mul_div_cancel_left₀ _ two_ne_zero, ENNReal.coe_toNNReal hq]

/-- The right-hand side of the equation tested with a function `w` with `|w| ≤ S`:
`∫_Ω f w - ∫_Ω ⟪F, ∇w⟫ ≤ ‖f‖_{L¹} S + ‖F‖_{L²} ‖∇w‖_{L²}`. -/
private theorem setIntegral_mul_sub_setIntegral_inner_le [mu.IsAddHaarMeasure]
    {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {w : W1p mu Ω 2} {S : ℝ}
    (hf : MemLp f 1 (mu.restrict Ω)) (hF : MemLp F 2 (mu.restrict Ω))
    (hw : ∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤ S) :
    (∫ x in Ω, f x * W1p.value w x ∂mu) - ∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu ≤
      (eLpNorm f 1 (mu.restrict Ω)).toReal * S +
        (eLpNorm F 2 (mu.restrict Ω)).toReal * ‖W1p.gradient w‖ := by
  have h₁ : ∫ x in Ω, f x * W1p.value w x ∂mu ≤ (eLpNorm f 1 (mu.restrict Ω)).toReal * S := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, ← integral_mul_const]
    have hfi := memLp_one_iff_integrable.1 hf
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hfi.norm.mul_const S) (hw.mono fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have h₂ : -∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu ≤
      (eLpNorm F 2 (mu.restrict Ω)).toReal * ‖W1p.gradient w‖ := by
    have hinner : ⟪hF.toLp F, W1p.gradient w⟫_ℝ =
        ∫ x in Ω, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu := by
      rw [L2.inner_def]
      exact integral_congr_ae (hF.coeFn_toLp.mono fun x hx => by simp only [hx])
    rw [← hinner, ← Lp.norm_toLp F hF]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  linarith

/-- On a finite measure space and for `p ≤ q`, a function in `L^q` lies in `L^p`, with real-valued
seminorm at most a constant multiple of the one in `L^q`. -/
private theorem exists_memLp_and_toReal_eLpNorm_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {ν : Measure X} [IsFiniteMeasure ν] {p q : ℝ≥0∞} (hpq : p ≤ q) :
    ∃ k : ℝ≥0, ∀ {f : X → E}, MemLp f q ν → MemLp f p ν ∧
      (eLpNorm f p ν).toReal ≤ k * (eLpNorm f q ν).toReal := by
  obtain ⟨k, hk⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (E := E) (μ := ν) hpq
  refine ⟨k, fun {f} hf => ⟨hf.mono_exponent hpq, ?_⟩⟩
  simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top) (hk f)

variable [DecidableEq ι]

/-- The supremum bound of
`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`. -/
private theorem exists_ae_abs_value_le_of_mem_w1p0Submodule [mu.IsAddHaarMeasure] [Nonempty ι]
    {q : ℝ≥0∞} (hq : (Fintype.card ι : ℝ≥0∞) < q) (hΩ : mu Ω ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam gamma : ℝ} {w : W1p mu Ω 2},
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Ω) → AEStronglyMeasurable c (mu.restrict Ω) →
      (∀ x ∈ Ω, ‖c x‖ ≤ gamma) → (∀ x ∈ Ω, 0 ≤ c x) →
      MemLp f q (mu.restrict Ω) → MemLp F ⊤ (mu.restrict Ω) → w ∈ w1p0Submodule mu Ω 2 →
      (∀ v : W1p0 mu Ω 2, energyFormH1 a 0 c w (v : W1p mu Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p mu Ω 2) x ∂mu -
          ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) →
      ∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤ C * (((eLpNorm f q (mu.restrict Ω)).toReal +
        (eLpNorm F ⊤ (mu.restrict Ω)).toReal) / lam) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hΩ
  obtain ⟨r, hr2, hrd, hrq⟩ := exists_two_lt_and_natCast_lt_and_div_two_le Fintype.card_pos hq
  obtain ⟨CS, hCS, HS⟩ :=
    exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule (mu := mu) (ι := ι) hr2 hrd 0
  obtain ⟨k₁, hk₁⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (ν := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) hrq
  obtain ⟨k₂, hk₂⟩ := exists_memLp_and_toReal_eLpNorm_le (E := EuclideanSpace ℝ ι)
    (ν := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) (le_top (a := (r : ℝ≥0∞)))
  set V₁ := mu.real Ω ^ (2 / (Fintype.card ι : ℝ) - 2 / (r : ℝ))
  set V₂ := mu.real Ω ^ ((Fintype.card ι : ℝ)⁻¹ - (r : ℝ)⁻¹)
  have hV₁ : 0 ≤ V₁ := by positivity
  have hV₂ : 0 ≤ V₂ := by positivity
  refine ⟨CS * (k₁ * V₁ + k₂ * V₂), by positivity,
    fun {a c f F lam Lam gamma w} hell ha hc hcb hc0 hf hF hw0 hw => ?_⟩
  obtain ⟨hfr, hfk⟩ := hk₁ hf
  obtain ⟨hFr, hFk⟩ := hk₂ hF
  have hlam := hell.pos
  have hzero : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      |W1p.value (0 : W1p mu Ω 2) x| ≤ 0 := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ ι)))] with x hx
    rw [hx, Pi.zero_apply, abs_zero]
  filter_upwards [HS (b := 0) (beta := 0) (g := 0) hΩ hell ha aestronglyMeasurable_zero hc
    (fun _ _ => by simp) hcb hc0 (by simp) hfr hFr hw (by rwa [sub_zero]) hzero] with x hx
  refine hx.trans ?_
  rw [zero_add, mul_assoc CS, ← mul_div_assoc (_ + _)]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hfk hV₁, mul_le_mul_of_nonneg_right hFk hV₂,
    mul_nonneg (mul_nonneg k₁.coe_nonneg hV₁)
      (ENNReal.toReal_nonneg (a := eLpNorm F ⊤ (mu.restrict Ω))),
    mul_nonneg (mul_nonneg k₂.coe_nonneg hV₂)
      (ENNReal.toReal_nonneg (a := eLpNorm f q (mu.restrict Ω)))]

/-- **A weak solution with zero boundary values is bounded by its data.** Let `n ≥ 1` be the
dimension, let `q > n`, and let `Ω` be open with finite measure. There is `C ≥ 0`, depending only on
`n`, `q`, the measure of `Ω` and the normalization of the additive Haar measure `mu`, with the
following property. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ`, let
`c` be bounded, measurable and nonnegative, let `f ∈ L^q(Ω)`, and let `F` be essentially bounded. If
`w ∈ H¹₀(Ω)` satisfies

`a(w, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`,

that is, `w` is the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) + c w = f + ∂ᵢFⁱ` with zero boundary values, then

`|w| ≤ C (‖f‖_{L^q} + ‖F‖_{L^∞}) / λ` almost everywhere, and
`‖w‖_{H¹(Ω)} ≤ C (‖f‖_{L^q} + ‖F‖_{L^∞}) / λ`.

The constant depends neither on `Λ` nor on the bound for `c`. -/
theorem exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule [mu.IsAddHaarMeasure] [Nonempty ι]
    {q : ℝ≥0∞} (hq : (Fintype.card ι : ℝ≥0∞) < q) (hΩ : mu Ω ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam gamma : ℝ} {w : W1p mu Ω 2},
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Ω) → AEStronglyMeasurable c (mu.restrict Ω) →
      (∀ x ∈ Ω, ‖c x‖ ≤ gamma) → (∀ x ∈ Ω, 0 ≤ c x) →
      MemLp f q (mu.restrict Ω) → MemLp F ⊤ (mu.restrict Ω) → w ∈ w1p0Submodule mu Ω 2 →
      (∀ v : W1p0 mu Ω 2, energyFormH1 a 0 c w (v : W1p mu Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p mu Ω 2) x ∂mu -
          ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤ C * (((eLpNorm f q (mu.restrict Ω)).toReal +
        (eLpNorm F ⊤ (mu.restrict Ω)).toReal) / lam)) ∧
      ‖w‖ ≤ C * (((eLpNorm f q (mu.restrict Ω)).toReal +
        (eLpNorm F ⊤ (mu.restrict Ω)).toReal) / lam) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hΩ
  obtain ⟨C₀, hC₀, H₀⟩ := exists_ae_abs_value_le_of_mem_w1p0Submodule hq hΩ
  have h1q : 1 ≤ q := le_trans (by exact_mod_cast Fintype.card_pos (α := ι)) hq.le
  obtain ⟨k₁, hk₁⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (ν := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) h1q
  obtain ⟨k₂, hk₂⟩ := exists_memLp_and_toReal_eLpNorm_le (E := EuclideanSpace ℝ ι)
    (ν := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) (le_top (a := (2 : ℝ≥0∞)))
  set V : ℝ := measureUnivNNReal (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) ^
    (2 : ℝ≥0∞).toReal⁻¹
  have hV : 0 ≤ V := by positivity
  refine ⟨C₀ + V * C₀ + (k₁ * C₀ + k₂ + 1), by positivity,
    fun {a c f F lam Lam gamma w} hell ha hc hcb hc0 hf hF hw0 hw => ?_⟩
  have hlam := hell.pos
  have hsup := H₀ hell ha hc hcb hc0 hf hF hw0 hw
  set Nf := (eLpNorm f q (mu.restrict Ω)).toReal
  set NF := (eLpNorm F ⊤ (mu.restrict Ω)).toReal
  have hNf : 0 ≤ Nf := ENNReal.toReal_nonneg
  have hNF : 0 ≤ NF := ENNReal.toReal_nonneg
  set Q := (Nf + NF) / lam with hQdef
  have hQ : 0 ≤ Q := by positivity
  have hNQ : Nf + NF = lam * Q := by rw [hQdef, mul_div_cancel₀ _ hlam.ne']
  -- Test the equation with `w` itself.
  have henergy := (hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift ha hc
    (fun _ _ => rfl) hcb hc0 w).trans ((hw ⟨w, hw0⟩).trans_le
      (setIntegral_mul_sub_setIntegral_inner_le (hk₁ hf).1 (hk₂ hF).1 hsup))
  have hgrad : ‖W1p.gradient w‖ ≤ (k₁ * C₀ + k₂ + 1) * Q := by
    refine le_mul_of_sq_le (by positivity) k₂.coe_nonneg hQ (le_of_mul_le_mul_left ?_ hlam)
    calc _ ≤ _ := henergy
      _ ≤ k₁ * (lam * Q) * (C₀ * Q) + k₂ * (lam * Q) * ‖W1p.gradient w‖ := by
        gcongr
        · exact (hk₁ hf).2.trans (by gcongr; linarith)
        · exact (hk₂ hF).2.trans (by gcongr; linarith)
      _ = _ := by ring
  have hval : ‖W1p.value w‖ ≤ V * (C₀ * Q) := Lp.norm_le_of_ae_bound (by positivity) hsup
  refine ⟨hsup.mono fun x hx => hx.trans ?_, (W1p.norm_le_norm_value_add_norm_gradient w).trans ?_⟩
  · gcongr
    linarith [mul_nonneg hV hC₀, mul_nonneg k₁.coe_nonneg hC₀, k₂.coe_nonneg]
  · nlinarith [mul_nonneg hC₀ hQ]

end TauCeti.PDE
