/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.MaximumPrinciple.Drift
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bounds by the data for weak solutions with zero boundary values

Let `Ω ⊆ ℝⁿ` be open with finite measure and let `w ∈ H¹₀(Ω)` be the weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ` in `Ω`, `w = 0` on `∂Ω`,

with `a` measurable and uniformly elliptic with constants `λ ≤ Λ`, `b` measurable with `|b| ≤ B λ`
for some `B` of any size, `c ≥ 0` bounded and measurable, and, for an exponent `r > max 2 n`,
`f ∈ L^{r/2}(Ω)` and `F ∈ L^r(Ω)`. This file bounds both the supremum and the `H¹` norm of `w` by
the data
(`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`):

`|w| ≤ C (‖f‖_{L^{r/2}} + ‖F‖_{L^r}) / λ` and `‖w‖_{H¹(Ω)} ≤ C (‖f‖_{L^{r/2}} + ‖F‖_{L^r}) / λ`,

with `C` depending only on `n`, `r`, `Ω`, `B` and the additive Haar measure. Neither `Λ` nor the
bound for `c` enters. The regularity estimates up to the boundary carry the supremum and the `H¹`
norm of the solution on their right-hand side; this bound removes them. For `f ∈ L^q` with `q > n`
and `F` essentially bounded, a suitable exponent `r` exists
(`ENNReal.exists_two_lt_and_natCast_lt_and_div_two_le`).

## The argument

The supremum bound is Stampacchia's
(`TauCeti.PDE.exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule`, Gilbarg–Trudinger, Theorem 8.16)
at the exponent `r`. Testing the equation with `w` itself gives

`λ ‖∇w‖²_{L²} ≤ ‖f‖_{L¹} ‖w‖_{L^∞} + ‖F‖_{L²} ‖∇w‖_{L²} + B λ ‖w‖_{L²} ‖∇w‖_{L²}`,

and the supremum bound turns this into a bound for `‖∇w‖_{L²}`. Pairing `f` with the supremum of `w`
avoids asking for `f ∈ L²(Ω)`, which `f ∈ L^{r/2}(Ω)` does not give for `r < 4`.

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

variable [DecidableEq ι]

/-- The supremum bound of
`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`. -/
private theorem exists_ae_abs_value_le_of_mem_w1p0Submodule [mu.IsAddHaarMeasure] [Nonempty ι]
    {r : ℝ≥0} (hr2 : 2 < (r : ℝ)) (hrd : (Fintype.card ι : ℝ) < r) (hΩ : mu Ω ≠ ∞) (B : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
      {b F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam gamma : ℝ} {w : W1p mu Ω 2},
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Ω) → AEStronglyMeasurable b (mu.restrict Ω) →
      AEStronglyMeasurable c (mu.restrict Ω) → (∀ x ∈ Ω, ‖b x‖ ≤ B * lam) →
      (∀ x ∈ Ω, ‖c x‖ ≤ gamma) → (∀ x ∈ Ω, 0 ≤ c x) →
      MemLp f (r / 2 : ℝ≥0) (mu.restrict Ω) → MemLp F r (mu.restrict Ω) →
      w ∈ w1p0Submodule mu Ω 2 →
      (∀ v : W1p0 mu Ω 2, energyFormH1 a b c w (v : W1p mu Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p mu Ω 2) x ∂mu -
          ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) →
      ∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤
        C * (((eLpNorm f (r / 2 : ℝ≥0) (mu.restrict Ω)).toReal +
          (eLpNorm F r (mu.restrict Ω)).toReal) / lam) := by
  obtain ⟨CS, hCS, HS⟩ :=
    exists_ae_abs_value_le_add_of_sub_mem_w1p0Submodule (mu := mu) (ι := ι) hr2 hrd
      (B * mu.real Ω ^ (Fintype.card ι : ℝ)⁻¹)
  set V₁ := mu.real Ω ^ (2 / (Fintype.card ι : ℝ) - 2 / (r : ℝ))
  set V₂ := mu.real Ω ^ ((Fintype.card ι : ℝ)⁻¹ - (r : ℝ)⁻¹)
  have hV₁ : 0 ≤ V₁ := by positivity
  have hV₂ : 0 ≤ V₂ := by positivity
  refine ⟨CS * (V₁ + V₂), by positivity,
    fun {a c f b F lam Lam gamma w} hell ha hb hc hbB hcb hc0 hf hF hw0 hw => ?_⟩
  have hlam := hell.pos
  have hzero : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      |W1p.value (0 : W1p mu Ω 2) x| ≤ 0 := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ ι)))] with x hx
    rw [hx, Pi.zero_apply, abs_zero]
  filter_upwards [HS (g := 0) hΩ hell ha hb hc hbB hcb hc0 (mul_right_comm _ _ _).le hf hF hw
    (by rwa [sub_zero]) hzero] with x hx
  refine hx.trans ?_
  rw [zero_add, mul_assoc CS, ← mul_div_assoc (_ + _)]
  gcongr
  nlinarith [mul_nonneg hV₁ (ENNReal.toReal_nonneg (a := eLpNorm F r (mu.restrict Ω))),
    mul_nonneg hV₂ (ENNReal.toReal_nonneg (a := eLpNorm f (r / 2 : ℝ≥0) (mu.restrict Ω)))]

/-- The gradient bound of
`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`: a supremum bound `C₀ Q` for
the weak solution `w`, together with `‖w‖_{L²} ≤ k₀ Q`, `‖f‖_{L¹} ≤ k₁ λ Q` and
`‖F‖_{L²} ≤ k₂ λ Q`, bounds `‖∇w‖_{L²}` by a multiple of `Q`. -/
private theorem norm_gradient_le_of_ae_abs_value_le [mu.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
    {b F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {B : ℝ≥0} {lam Lam gamma C₀ k₀ k₁ k₂ Q : ℝ}
    {w : W1p mu Ω 2}
    (hell : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Ω)) (hb : AEStronglyMeasurable b (mu.restrict Ω))
    (hc : AEStronglyMeasurable c (mu.restrict Ω)) (hbB : ∀ x ∈ Ω, ‖b x‖ ≤ B * lam)
    (hcb : ∀ x ∈ Ω, ‖c x‖ ≤ gamma) (hc0 : ∀ x ∈ Ω, 0 ≤ c x)
    (hf : MemLp f 1 (mu.restrict Ω)) (hF : MemLp F 2 (mu.restrict Ω))
    (hw0 : w ∈ w1p0Submodule mu Ω 2)
    (hw : ∀ v : W1p0 mu Ω 2, energyFormH1 a b c w (v : W1p mu Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p mu Ω 2) x ∂mu -
        ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu)
    (hC₀ : 0 ≤ C₀) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hQ : 0 ≤ Q)
    (hsup : ∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤ C₀ * Q)
    (hval : ‖W1p.value w‖ ≤ k₀ * Q)
    (hfQ : (eLpNorm f 1 (mu.restrict Ω)).toReal ≤ k₁ * (lam * Q))
    (hFQ : (eLpNorm F 2 (mu.restrict Ω)).toReal ≤ k₂ * (lam * Q)) :
    ‖W1p.gradient w‖ ≤ (k₁ * C₀ + (k₂ + B * k₀) + 1) * Q := by
  have hlam := hell.pos
  -- Test the equation with `w` itself.
  have henergy := (mul_norm_gradient_sq_sub_le_energyFormH1_self hell
    (memLp_energyIntegrand_of_bounds hell.upper_nonneg ha hb hc (fun _ hx => hell.upper_bound hx)
      hbB hcb) hbB hc0 w).trans ((hw ⟨w, hw0⟩).trans_le
        (setIntegral_mul_sub_setIntegral_inner_le hf hF hsup))
  -- The drift term is linear in `‖∇w‖`, since `‖w‖_{L²}` is already bounded.
  have hdrift : B * lam * ∫ x in Ω, ‖W1p.gradient w x‖ * ‖W1p.value w x‖ ∂mu ≤
      B * lam * (‖W1p.gradient w‖ * (k₀ * Q)) := by
    gcongr
    exact (Lp.integral_norm_mul_norm_le _ _).trans (by gcongr)
  -- Absorb the terms linear in `‖∇w‖`.
  have h := le_mul_of_mul_sq_le (S := ‖W1p.gradient w‖) (M := k₂ + B * k₀) one_pos
    (mul_nonneg hk₁ hC₀) (by positivity) hQ ?_
  · rwa [div_one, add_comm (k₂ + _)] at h
  rw [one_mul]
  refine le_of_mul_le_mul_left ?_ hlam
  calc _ ≤ _ := sub_le_iff_le_add.1 henergy
    _ ≤ k₁ * (lam * Q) * (C₀ * Q) + k₂ * (lam * Q) * ‖W1p.gradient w‖ +
        B * lam * (‖W1p.gradient w‖ * (k₀ * Q)) := by gcongr
    _ = _ := by ring

/-- **A weak solution with zero boundary values is bounded by its data.** Let `n ≥ 1` be the
dimension, let `r > max 2 n`, let `B ≥ 0`, and let `Ω` be open with finite measure. There is
`C ≥ 0`, depending only on `n`, `r`, `Ω`, `B` and the additive Haar measure `mu`, with the following
property. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ`, let `b` be
measurable with `|b| ≤ B λ`, let `c` be bounded, measurable and nonnegative, let `f ∈ L^{r/2}(Ω)`,
and let `F ∈ L^r(Ω)`. If `w ∈ H¹₀(Ω)` satisfies

`a(w, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`,

that is, `w` is the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) + bⁱ ∂ᵢw + c w = f + ∂ᵢFⁱ` with zero boundary
values, then

`|w| ≤ C (‖f‖_{L^{r/2}} + ‖F‖_{L^r}) / λ` almost everywhere, and
`‖w‖_{H¹(Ω)} ≤ C (‖f‖_{L^{r/2}} + ‖F‖_{L^r}) / λ`.

The constant depends neither on `Λ` nor on the bound for `c`, and no smallness of `B` is needed. -/
theorem exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule [mu.IsAddHaarMeasure] [Nonempty ι]
    {r : ℝ≥0} (hr2 : 2 < (r : ℝ)) (hrd : (Fintype.card ι : ℝ) < r) (hΩ : mu Ω ≠ ∞) (B : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
      {b F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {lam Lam gamma : ℝ} {w : W1p mu Ω 2},
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Ω) → AEStronglyMeasurable b (mu.restrict Ω) →
      AEStronglyMeasurable c (mu.restrict Ω) → (∀ x ∈ Ω, ‖b x‖ ≤ B * lam) →
      (∀ x ∈ Ω, ‖c x‖ ≤ gamma) → (∀ x ∈ Ω, 0 ≤ c x) →
      MemLp f (r / 2 : ℝ≥0) (mu.restrict Ω) → MemLp F r (mu.restrict Ω) →
      w ∈ w1p0Submodule mu Ω 2 →
      (∀ v : W1p0 mu Ω 2, energyFormH1 a b c w (v : W1p mu Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p mu Ω 2) x ∂mu -
          ∫ x in Ω, ⟪F x, W1p.gradient (v : W1p mu Ω 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict Ω, |W1p.value w x| ≤
        C * (((eLpNorm f (r / 2 : ℝ≥0) (mu.restrict Ω)).toReal +
          (eLpNorm F r (mu.restrict Ω)).toReal) / lam)) ∧
      ‖w‖ ≤ C * (((eLpNorm f (r / 2 : ℝ≥0) (mu.restrict Ω)).toReal +
        (eLpNorm F r (mu.restrict Ω)).toReal) / lam) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hΩ
  obtain ⟨C₀, hC₀, H₀⟩ := exists_ae_abs_value_le_of_mem_w1p0Submodule hr2 hrd hΩ B
  have h1r : (1 : ℝ≥0∞) ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (one_le_div₀ (zero_lt_two' ℝ)).2 hr2.le
  have h2r : (2 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := by exact_mod_cast hr2.le
  obtain ⟨k₁, hk₁⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (μ := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) h1r
  obtain ⟨k₂, hk₂⟩ := exists_memLp_and_toReal_eLpNorm_le (E := EuclideanSpace ℝ ι)
    (μ := mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) h2r
  set V : ℝ := measureUnivNNReal (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) ^
    (2 : ℝ≥0∞).toReal⁻¹
  have hV : 0 ≤ V := by positivity
  refine ⟨C₀ + V * C₀ + (k₁ * C₀ + (k₂ + B * (V * C₀)) + 1), by positivity,
    fun {a c f b F lam Lam gamma w} hell ha hb hc hbB hcb hc0 hf hF hw0 hw => ?_⟩
  have hlam := hell.pos
  have hsup := H₀ hell ha hb hc hbB hcb hc0 hf hF hw0 hw
  set Nf := (eLpNorm f (r / 2 : ℝ≥0) (mu.restrict Ω)).toReal
  set NF := (eLpNorm F r (mu.restrict Ω)).toReal
  have hNf : 0 ≤ Nf := ENNReal.toReal_nonneg
  have hNF : 0 ≤ NF := ENNReal.toReal_nonneg
  set Q := (Nf + NF) / lam with hQdef
  have hQ : 0 ≤ Q := by positivity
  have hNQ : Nf + NF = lam * Q := by rw [hQdef, mul_div_cancel₀ _ hlam.ne']
  have hval : ‖W1p.value w‖ ≤ V * C₀ * Q :=
    (Lp.norm_le_of_ae_bound (by positivity) hsup).trans_eq (mul_assoc _ _ _).symm
  have hgrad : ‖W1p.gradient w‖ ≤ (k₁ * C₀ + (k₂ + B * (V * C₀)) + 1) * Q :=
    norm_gradient_le_of_ae_abs_value_le hell ha hb hc hbB hcb hc0 (hk₁ hf).1 (hk₂ hF).1 hw0 hw hC₀
      (mul_nonneg hV hC₀) k₁.coe_nonneg k₂.coe_nonneg hQ hsup hval
      ((hk₁ hf).2.trans (by gcongr; linarith))
      ((hk₂ hF).2.trans (by gcongr; linarith))
  refine ⟨hsup.mono fun x hx => hx.trans ?_, (W1p.norm_le_norm_value_add_norm_gradient w).trans ?_⟩
  · gcongr
    have : 0 ≤ V * C₀ + (k₁ * C₀ + (k₂ + B * (V * C₀)) + 1) := by positivity
    linarith
  · nlinarith [mul_nonneg hC₀ hQ]

end TauCeti.PDE
