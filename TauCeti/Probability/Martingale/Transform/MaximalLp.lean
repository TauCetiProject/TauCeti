/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.GoodLambda
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# `Lᵖ` bounds for maximal martingale transforms with a predictable majorant

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`) of a filtration `ℱ` indexed by
`ℤ`, with values in a Banach space `E`, and let `g` be a martingale transform of `f` on a window
`[a, b]`: `g` is adapted, `‖g a‖ ≤ L ‖f a‖`, and `g j - g (j - 1) = v j (f j - f (j - 1))` with
`‖v j (f j - f (j - 1))‖ ≤ L ‖f j - f (j - 1)‖` for `a < j ≤ b`. Let `w j` be an
`ℱ (j - 1)`-measurable majorant of `‖f j - f (j - 1)‖`. Write

`M = max_{a ≤ j ≤ b} ‖g j‖` and `B = max (max_{a ≤ j ≤ b} ‖f j‖) (max_{a < j ≤ b} w j)`.

This file integrates Burkholder's good-λ inequality `TauCeti.StartedDistributionBound.goodLambda`
into `Lᵖ` bounds of `M` by `B`:

* `TauCeti.StartedDistributionBound.eLpNorm_iSup_le`: if the coefficients satisfy a started
  distribution bound with constants `α` and `η ≠ 0`, `1 + δ (3 α + L) ≤ θ` and `η θ ^ p < 1`, then
  `‖M‖_p ≤ (1 - η θ ^ p) ^ (-1 / p) (θ / δ) ‖B‖_p` for `0 < p < ∞`. No finiteness of `‖M‖_p` is
  assumed: it follows from the pointwise bound of `M` by a multiple of `B` on a finite window.
* `TauCeti.MartingaleOnCover.eLpNorm_iSup_transform_le`: **the maximal transform estimate with a
  predictable majorant.** On a σ-finite filtration, if the transforms of finite tests `u` satisfy
  the weak-type bound `‖∑_{a < j ≤ b} v j (u j - u (j - 1))‖_{q, ∞} ≤ K ‖u★‖_q` from `H^q` to
  `L^{q, ∞}`, `0 < q < ∞`, then for `0 < p < ∞`
  `‖M‖_p ≤ 2 ^ (1 / p) (1 + p / q) (3 · 2 ^ (1 / q) e K + L) ‖B‖_p`.
* `TauCeti.MartingaleOnCover.eLpNorm_iSup_transform_le_of_le`: when `L ≤ 2 ^ (1 / q) K`, the bound
  that `TauCeti.exists_normalized_coefficients` gives vector by vector for normalized coefficients,
  this is `‖M‖_p ≤ 2 ^ (1 / p + 1 / q) (3 e + 1) (1 + p / q) K ‖B‖_p`.

## Implementation notes

For `K > 0` take `θ = 1 + q / p`, `α = 2 ^ (1 / q) K θ ^ (p / q)` and `δ = (θ - 1) / (3 α + L)`.
The weak-type bound gives a started distribution bound with `η = (K / α) ^ q`
(`TauCeti.startedDistributionBound_of_eLorentzNorm_le`), so that `η θ ^ p = 1 / 2`, and
`TauCeti.eLpNorm_le_of_goodLambda` gives the constant `2 ^ (1 / p) θ / δ`. Since
`θ ^ (p / q) ≤ e` by `Real.add_one_le_exp`, this is at most the stated constant. A general `K`
is the limit of bounds `K' > K`; if `L = 0` then `g` vanishes on the window.

## References

* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. 1 (1973),
  19–42.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.5.c, pp. 229–235.
-/

public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [Semiring 𝕜] [Module 𝕜 E]
  [Module 𝕜 Y] {ℱ : Filtration ℤ m} {v : ℤ → Ω → E →L[𝕜] Y}

section Pointwise

omit [NormedSpace ℝ E] in
/-- On a finite window, the maximal function of a transform with coefficients bounded by `L` is at
most `L (2 (b - a) + 1)` times the maximal function of the martingale. -/
private theorem ae_iSup_enorm_le_mul {L : ℝ≥0} {a b : ℤ} {f : ℤ → Ω → E} {g : ℤ → Ω → Y}
    (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖) :
    ∀ᵐ ω ∂μ, ⨆ j ∈ Icc a b, ‖g j ω‖ₑ ≤
      (L * (2 * (b - a).toNat + 1) : ℝ≥0∞) * ⨆ j ∈ Icc a b, ‖f j ω‖ₑ := by
  filter_upwards [hga, (eventually_all_finset _).2 hgv, (eventually_all_finset _).2 hvL]
    with ω h₀ h₁ h₂
  set F := ⨆ j ∈ Icc a b, ‖f j ω‖ₑ
  have hfF (j : ℤ) (hj : j ∈ Icc a b) : ‖f j ω‖ₑ ≤ F :=
    le_iSup₂ (f := fun j (_ : j ∈ Icc a b) ↦ ‖f j ω‖ₑ) j hj
  -- A real bound `‖x‖ ≤ L ‖y‖` is the same bound for extended norms.
  have henorm {x : Y} {y : E} (h : ‖x‖ ≤ L * ‖y‖) : ‖x‖ₑ ≤ L * ‖y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul L.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  have hinc (j : ℤ) (hj : j ∈ Ioc a b) : ‖g j ω - g (j - 1) ω‖ₑ ≤ L * (2 * F) := by
    rw [h₁ j hj]
    obtain ⟨haj, hjb⟩ := mem_Ioc.1 hj
    calc _ ≤ L * ‖f j ω - f (j - 1) ω‖ₑ := henorm (h₂ j hj)
      _ ≤ L * (F + F) := by
        gcongr
        exact eNorm_sub_le.trans (add_le_add (hfF j (mem_Icc.2 ⟨haj.le, hjb⟩))
          (hfF (j - 1) (mem_Icc.2 ⟨by omega, by omega⟩)))
      _ = L * (2 * F) := by rw [two_mul]
  -- Telescoping from time `a`.
  have hle (n : ℕ) : a + n ≤ b → ‖g (a + n) ω‖ₑ ≤ L * F + n * (L * (2 * F)) := by
    induction n with
    | zero =>
      intro hab
      simpa using (henorm h₀).trans (by gcongr; exact hfF a (mem_Icc.2 ⟨le_rfl, by omega⟩))
    | succ n ih =>
      intro hnb
      have hstep := hinc (a + (n + 1 : ℕ)) (mem_Ioc.2 ⟨by omega, hnb⟩)
      rw [show a + ((n + 1 : ℕ) : ℤ) - 1 = a + n by push_cast; ring] at hstep
      calc ‖g (a + (n + 1 : ℕ)) ω‖ₑ = ‖g (a + n) ω + (g (a + (n + 1 : ℕ)) ω - g (a + n) ω)‖ₑ := by
            rw [add_sub_cancel]
        _ ≤ ‖g (a + n) ω‖ₑ + ‖g (a + (n + 1 : ℕ)) ω - g (a + n) ω‖ₑ := eNorm_add_le _ _
        _ ≤ L * F + n * (L * (2 * F)) + L * (2 * F) := add_le_add (ih (by omega)) hstep
        _ = L * F + (n + 1 : ℕ) * (L * (2 * F)) := by push_cast; ring
  refine iSup₂_le fun j hj ↦ ?_
  obtain ⟨haj, hjb⟩ := mem_Icc.1 hj
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = a + n := ⟨(j - a).toNat, by omega⟩
  calc ‖g (a + n) ω‖ₑ ≤ L * F + n * (L * (2 * F)) := hle n hjb
    _ ≤ L * F + (b - a).toNat * (L * (2 * F)) := by
      gcongr
      exact_mod_cast (by omega : n ≤ (b - a).toNat)
    _ = (L * (2 * (b - a).toNat + 1) : ℝ≥0∞) * F := by ring

end Pointwise

/-- The maximal function of `g` on `[a, b]`, as an extended real, is measurable. -/
private theorem measurable_iSup_enorm {a b : ℤ} {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) :
    Measurable fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ :=
  Measurable.biSup _ (Icc a b).countable_toSet fun j hj ↦
    ((hg j hj).mono (ℱ.le j)).eNorm

omit [NormedSpace ℝ E] in
/-- On a finite window, `‖M‖_p ≤ L (2 (b - a) + 1) ‖B‖_p`. In particular `‖M‖_p` is finite when
`‖B‖_p` is, and vanishes when `L = 0`. -/
private theorem eLpNorm_iSup_enorm_le_mul {p : ℝ≥0∞} {L : ℝ≥0} {a b : ℤ} {f : ℤ → Ω → E}
    {g : ℤ → Ω → Y} (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j))
    (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    {w : ℤ → Ω → ℝ≥0} :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤ (L * (2 * (b - a).toNat + 1) : ℝ≥0∞) *
      eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (measurable_iSup_enorm hg).aestronglyMeasurable <|
    (ae_iSup_enorm_le_mul hga hgv hvL).mono fun ω hω ↦ by
      simpa only [eNorm_eq_self] using hω.trans (by gcongr; exact le_max_left _ _)

/-- **Burkholder's good-λ inequality, integrated.** Let `f` be a martingale on a cover and let `g`
be strongly adapted on `[a, b]` with increments `g j - g (j - 1) = v j (f j - f (j - 1))` for
`a < j ≤ b`, where `‖v j (f j - f (j - 1))‖ ≤ L ‖f j - f (j - 1)‖` and `‖g a‖ ≤ L ‖f a‖`. Let `w j`
be `ℱ (j - 1)`-measurable with `‖f j - f (j - 1)‖ ≤ w j`. If the coefficients satisfy a started
distribution bound with constants `α` and `η ≠ 0`, `1 + δ (3 α + L) ≤ θ` and `η θ ^ p < 1` for some
`0 < p < ∞`, then the maximal function `M = max_{a ≤ j ≤ b} ‖g j‖` and
`B = max (max_{a ≤ j ≤ b} ‖f j‖) (max_{a < j ≤ b} w j)` satisfy
`‖M‖_p ≤ (1 - η θ ^ p) ^ (-1 / p) (θ / δ) ‖B‖_p`. -/
theorem StartedDistributionBound.eLpNorm_iSup_le [CompleteSpace E] {η : ℝ≥0∞} {α δ θ L : ℝ≥0}
    (hd : StartedDistributionBound μ ℱ v α η) (hη : η ≠ 0) (hscale : 1 + δ * (3 * α + L) ≤ θ)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hηθ : η * (θ : ℝ≥0∞) ^ p.toReal < 1) {a b : ℤ}
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      (1 - η * (θ : ℝ≥0∞) ^ p.toReal)⁻¹ ^ p.toReal⁻¹ * (θ / δ) *
        eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ := by
  set B := fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))
  have hθ₀ : (θ : ℝ≥0∞) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ θ := le_self_add.trans hscale
    exact_mod_cast (zero_lt_one.trans_le this).ne'
  have hM := measurable_iSup_enorm hg
  have hB : Measurable B :=
    (measurable_iSup_enorm (ℱ := ℱ) fun j _ ↦ hf.stronglyAdapted j).max
      (Measurable.biSup _ (Ioc a b).countable_toSet fun j hj ↦
        ((hw j hj).mono (ℱ.le _)).measurable.coe_nnreal_ennreal)
  rcases eq_or_ne (eLpNorm B p μ) ∞ with hBp | hBp
  · -- The constant is nonzero, so the right side is infinite.
    have hc : (1 - η * (θ : ℝ≥0∞) ^ p.toReal)⁻¹ ^ p.toReal⁻¹ * (θ / δ) ≠ 0 := by
      refine mul_ne_zero (ENNReal.rpow_pos (ENNReal.inv_pos.2 (by simp)) ?_).ne'
        (ENNReal.div_ne_zero.2 ⟨hθ₀, ENNReal.coe_ne_top⟩)
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hηθ).ne'
    rw [hBp, ENNReal.mul_top hc]
    exact le_top
  -- On the finite window `‖M‖_p` is finite, so the good-λ inequality integrates.
  have hMB := eLpNorm_iSup_enorm_le_mul (p := p) (w := w) hg hga hgv hvL
  refine eLpNorm_le_of_goodLambda hM.aemeasurable hB.aemeasurable hp₀ hp hθ₀
    ENNReal.coe_ne_top (fun t _ ↦ hd.goodLambda hη hscale hf hg hga hgv hvL hw hfw) hηθ ?_
  exact (hMB.trans_lt (ENNReal.mul_ne_top (by finiteness) hBp).lt_top).ne

/-- **The parameters of the good-λ method.** For `0 < p, q < ∞`, `K ≠ 0` and `L`, the choice
`θ = 1 + q / p`, `α = 2 ^ (1 / q) K θ ^ (p / q)` and `δ = (θ - 1) / (3 α + L)` satisfies
`1 + δ (3 α + L) ≤ θ` and `(K / α) ^ q θ ^ p = 1 / 2`, and, since `θ ^ (p / q) ≤ e`,
`2 ^ (1 / p) θ / δ ≤ 2 ^ (1 / p) (1 + p / q) (3 · 2 ^ (1 / q) e K + L)`. -/
private theorem exists_goodLambda_parameters {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {K : ℝ≥0}
    (hK₀ : K ≠ 0) (L : ℝ≥0) :
    ∃ α δ θ : ℝ≥0, α ≠ 0 ∧ 1 + δ * (3 * α + L) ≤ θ ∧
      ((K : ℝ≥0∞) / α) ^ Q * (θ : ℝ≥0∞) ^ P = 2⁻¹ ∧
      2 ^ P⁻¹ * ((θ : ℝ≥0∞) / δ) ≤
        ENNReal.ofReal (2 ^ P⁻¹ * (1 + P / Q) * (3 * 2 ^ Q⁻¹ * Real.exp 1 * K + L)) := by
  have hK : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK₀)
  set θ : ℝ := 1 + Q / P
  have hθ : 0 < θ := by positivity
  set α : ℝ := 2 ^ Q⁻¹ * K * θ ^ (P / Q)
  have hα : 0 < α := by positivity
  set δ : ℝ := Q / P / (3 * α + L)
  have hδ : 0 < δ := by positivity
  refine ⟨α.toNNReal, δ.toNNReal, θ.toNNReal, (Real.toNNReal_pos.2 hα).ne', ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ hδ.le, Real.coe_toNNReal _ hθ.le,
      div_mul_cancel₀ _ (by positivity)]
  · have hreal : (K / α) ^ Q * θ ^ P = 2⁻¹ := by
      rw [Real.div_rpow hK.le hα.le, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hK.le, Real.rpow_inv_rpow zero_le_two hQ.ne',
        ← Real.rpow_mul hθ.le, div_mul_cancel₀ P hQ.ne']
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal (p := K), ENNReal.ofNNReal_toNNReal,
      ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_div_of_pos hα,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hQ.le,
      ENNReal.ofReal_rpow_of_nonneg hθ.le hP.le, ← ENNReal.ofReal_mul (by positivity), hreal,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · -- `θ ^ (p / q) ≤ e`, because `1 + q / p ≤ exp (q / p)`.
    have hexp : θ ^ (P / Q) ≤ Real.exp 1 := by
      calc θ ^ (P / Q) ≤ Real.exp (Q / P) ^ (P / Q) :=
            Real.rpow_le_rpow hθ.le (by linarith [Real.add_one_le_exp (Q / P)]) (by positivity)
        _ = Real.exp 1 := by rw [← Real.exp_mul, show Q / P * (P / Q) = 1 by field_simp]
    have hαe : α ≤ 2 ^ Q⁻¹ * K * Real.exp 1 := by
      simp only [α]
      gcongr
    have hθδ : θ / δ = (1 + P / Q) * (3 * α + L) := by
      simp only [θ, δ]
      field_simp
      ring
    rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_div_of_pos hδ,
      ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
      ← ENNReal.ofReal_mul (by positivity), hθδ, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **The maximal transform estimate with a predictable majorant.** Let `ℱ` be σ-finite and
`0 < q < ∞`, and suppose that the transforms `∑_{a < j ≤ b} v j (u j - u (j - 1))` of all
martingales on a cover `u` that vanish up to time `a`, are constant from time `b` on and have
`u b ∈ L^q` satisfy the weak-type bound `‖∑_{a < j ≤ b} v j (u j - u (j - 1))‖_{q, ∞} ≤ K ‖u★‖_q`
from `H^q` to `L^{q, ∞}`, where `u★` is the running maximum up to time `b`. Let `f` be a martingale
on a cover and let `g` be strongly adapted on `[a, b]` with increments
`g j - g (j - 1) = v j (f j - f (j - 1))` for `a < j ≤ b`, where
`‖v j (f j - f (j - 1))‖ ≤ L ‖f j - f (j - 1)‖` and `‖g a‖ ≤ L ‖f a‖`, and let `w j` be
`ℱ (j - 1)`-measurable with `‖f j - f (j - 1)‖ ≤ w j`. Then for `0 < p < ∞` the maximal function
`M = max_{a ≤ j ≤ b} ‖g j‖` and `B = max (max_{a ≤ j ≤ b} ‖f j‖) (max_{a < j ≤ b} w j)` satisfy

`‖M‖_p ≤ 2 ^ (1 / p) (1 + p / q) (3 · 2 ^ (1 / q) e K + L) ‖B‖_p`. -/
theorem MartingaleOnCover.eLpNorm_iSup_transform_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {q p : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) {K L : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) *
        (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L)) *
        eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ := by
  set B := fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))
  set C : ℝ≥0 → ℝ := fun K' ↦ 2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) *
    (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K' + L)
  rcases eq_or_ne L 0 with rfl | hL
  · -- With `L = 0` the process `g` vanishes on the window.
    refine (eLpNorm_iSup_enorm_le_mul (p := p) (w := w) hg hga hgv hvL).trans ?_
    simp
  -- The bound for every `K' > K`, from the good-λ inequality with the parameters for `K'`.
  have hbound (K' : ℝ≥0) (hK' : K < K') : eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (C K') * eLpNorm B p μ := by
    obtain ⟨α, δ, θ, hα, hscale, hηθ, hC⟩ := exists_goodLambda_parameters
      (ENNReal.toReal_pos hp₀ hp) (ENNReal.toReal_pos hq₀ hq) (pos_of_gt hK').ne' L
    have hd := startedDistributionBound_of_eLorentzNorm_le (v := v) (K := K') hq₀ hq
      (fun a b hab u hu h₀ hb hub ↦ (hK hab hu h₀ hb hub).trans (by gcongr))
      (α := (α : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 hα)
    have hη : ((K' : ℝ≥0∞) / α) ^ q.toReal ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hηθ
      exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top hηθ.symm
    have hηθ' : ((K' : ℝ≥0∞) / α) ^ q.toReal * (θ : ℝ≥0∞) ^ p.toReal < 1 := by
      rw [hηθ]
      exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two
    refine (hd.eLpNorm_iSup_le hη hscale hp₀ hp hηθ' hf hg hga hgv hvL hw hfw).trans ?_
    rw [hηθ, ENNReal.one_sub_inv_two, inv_inv]
    gcongr
  -- Let `K'` decrease to `K`.
  have hC : 0 < C K := by
    have := ENNReal.toReal_nonneg (a := p)
    have := ENNReal.toReal_nonneg (a := q)
    have : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
    positivity
  have hlim : Tendsto (fun K' ↦ ENNReal.ofReal (C K') * eLpNorm B p μ) (𝓝[>] K)
      (𝓝 (ENNReal.ofReal (C K) * eLpNorm B p μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (.inl (ENNReal.ofReal_pos.2 hC).ne')
    refine (ENNReal.continuous_ofReal.comp ?_).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    fun_prop
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)

/-- **The maximal transform estimate with normalized coefficients.** Under the hypotheses of
`TauCeti.MartingaleOnCover.eLpNorm_iSup_transform_le`, if moreover the coefficient bound satisfies
`L ≤ 2 ^ (1 / q) K`, the bound that `TauCeti.exists_normalized_coefficients` gives vector by vector
for normalized coefficients, then

`‖M‖_p ≤ 2 ^ (1 / p + 1 / q) (3 e + 1) (1 + p / q) K ‖B‖_p`. -/
theorem MartingaleOnCover.eLpNorm_iSup_transform_le_of_le [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] {q p : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) {K L : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u b) q μ)
    (hLK : (L : ℝ) ≤ 2 ^ q.toReal⁻¹ * K)
    {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) p μ ≤
      ENNReal.ofReal (2 ^ (p.toReal⁻¹ + q.toReal⁻¹) * (3 * Real.exp 1 + 1) *
        (1 + p.toReal / q.toReal)) * K *
        eLpNorm (fun ω ↦ max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞))) p μ := by
  refine (hf.eLpNorm_iSup_transform_le hq₀ hq hp₀ hp hK hg hga hgv hvL hw hfw).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  -- `3 · 2 ^ (1 / q) e K + L ≤ 2 ^ (1 / q) (3 e + 1) K`.
  have hle : 3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L ≤
      2 ^ q.toReal⁻¹ * ((3 * Real.exp 1 + 1) * K) := by
    linarith
  calc 2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) * (3 * 2 ^ q.toReal⁻¹ * Real.exp 1 * K + L)
      ≤ 2 ^ p.toReal⁻¹ * (1 + p.toReal / q.toReal) *
          (2 ^ q.toReal⁻¹ * ((3 * Real.exp 1 + 1) * K)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
        rw [Real.rpow_add two_pos]
        ring

end TauCeti
