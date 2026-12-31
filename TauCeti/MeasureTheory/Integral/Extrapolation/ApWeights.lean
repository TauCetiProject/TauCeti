/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Doubling
public import TauCeti.MeasureTheory.Measure.Muckenhoupt.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import TauCeti.MeasureTheory.Integral.Extrapolation.RubioDeFrancia
import TauCeti.MeasureTheory.Measure.Muckenhoupt.StrongType

/-!
# Rubio de Francia extrapolation for Muckenhoupt weights

Let `μ` be a doubling measure with constant `D` on a pseudometric Borel space. Rubio de Francia's
extrapolation theorem says that an inequality `∫ f^{p₀} W dμ ≤ N ∫ g^{p₀} W dμ` which holds for
every Muckenhoupt weight `W ∈ A_{p₀}`, with `N` controlled by `[W]_{A_{p₀}}`, holds for every
exponent `1 < p < ∞` in the form `∫ f^p w dμ ≤ C ∫ g^p w dμ` for every `w ∈ A_p`, with `C`
controlled by `[w]_{A_p}`. Here `f` and `g` are arbitrary a.e.-measurable functions with values in
`ℝ≥0∞`, so the theorem applies to `f = ‖T u‖`, `g = ‖u‖` for an operator `T`, or to any other
pair; the conclusion is asserted when its left side is finite.

The control of the constants is stated as in Muckenhoupt's theorem
(`TauCeti.exists_lintegral_rpow_uncenteredMaximalFunction_le`): the hypothesis gives, for every
bound `K₀` of `[W]_{A_{p₀}}`, the constant `Φ K₀`, and the conclusion gives, for every bound `K` of
`[w]_{A_p}`, a constant `C` that depends only on `D`, `p₀`, `p`, `Φ` and `K`, and not on the space,
the measure, the weight or the functions.

## Main results

* `TauCeti.exists_lintegral_rpow_mul_le_of_forall_isMuckenhouptAp`: extrapolation from an exponent
  `1 < p₀`.
* `TauCeti.exists_lintegral_rpow_mul_le_of_forall_isMuckenhouptA1`: extrapolation from `p₀ = 1`,
  where the hypothesis is for the `A₁` weights.
* `TauCeti.exists_lintegral_rpow_tsum_rpow_mul_le_of_forall_isMuckenhouptAp`: the vector-valued
  form, for the `ℓ^{p₀}` norms `(∑ᵢ fᵢ^{p₀})^{1/p₀}` of countable families, from `1 < p₀`.

## Proof

These are the abstract theorems `TauCeti.lintegral_rpow_mul_le_of_extrapolation`,
`TauCeti.lintegral_rpow_mul_le_of_extrapolation_one` and
`TauCeti.lintegral_rpow_tsum_rpow_mul_le_of_extrapolation` for the uncentred maximal function. Their
two hypotheses on the operator are its boundedness on `Lᵖ(w dμ)` and on `L^q(w^{1-q} dμ)`, `q` the
conjugate exponent; Muckenhoupt's theorem gives both, since `w^{1-q} ∈ A_q` with
`[w^{1-q}]_{A_q} = [w]_{A_p}^{q-1}`. Their hypothesis on the pair `(f, g)` is the inequality for
the weights `v₀ v₁^{1-p₀}` whose factors satisfy `M v ≤ c v`. Such a factor vanishes a.e., is
infinite a.e., or is an `A₁` weight
(`MeasureTheory.Measure.ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1`). In the last case the easy half
of Jones's factorization puts `v₀ v₁^{1-p₀}` in `A_{p₀}` with constant at most `c₀ c₁^{p₀-1}`
(`MeasureTheory.Measure.muckenhouptApConst_mul_rpow_one_sub_le`), so the assumed inequality applies;
in the others the left side vanishes. The scalar form from `1 < p₀` is the vector-valued form for a
family with one member.

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Chapter 3.
-/

public section

open MeasureTheory Metric
open scoped ENNReal NNReal

universe u v

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A bound `∫ (M_u u)^r w dμ ≤ C ∫ u^r w dμ` for the uncentred maximal function gives
`‖M_u u‖_{Lʳ(w dμ)} ≤ (C + 1)^(1/r) ‖u‖_{Lʳ(w dμ)}`, with a nonzero constant. -/
private theorem eLpNorm_uncenteredMaximalFunction_withDensity_le_of_lintegral
    [OpensMeasurableSpace X] {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {r : ℝ} (hr : 0 < r) {C : ℝ≥0}
    (hC : ∀ u : X → ℝ≥0∞, ∫⁻ x, uncenteredMaximalFunction μ u x ^ r * w x ∂μ ≤
      C * ∫⁻ x, ‖u x‖ₑ ^ r * w x ∂μ)
    (u : X → ℝ≥0∞) (hu : AEMeasurable u (μ.withDensity w)) :
    eLpNorm (uncenteredMaximalFunction μ u) (.ofReal r) (μ.withDensity w) ≤
      ((C : ℝ≥0∞) + 1) ^ (1 / r) * eLpNorm u (.ofReal r) (μ.withDensity w) := by
  have hM : ∫⁻ x, uncenteredMaximalFunction μ u x ^ r * w x ∂μ =
      eLpNorm (uncenteredMaximalFunction μ u) (.ofReal r) (μ.withDensity w) ^ r := by
    simpa only [eNorm_eq_self] using lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw
      (measurable_uncenteredMaximalFunction μ u).aestronglyMeasurable hr
  have h := hC u
  rw [hM, lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw hu.aestronglyMeasurable hr] at h
  have hroot (a : ℝ≥0∞) : (a ^ r) ^ (1 / r) = a := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  calc eLpNorm (uncenteredMaximalFunction μ u) (.ofReal r) (μ.withDensity w)
      = (eLpNorm (uncenteredMaximalFunction μ u) (.ofReal r) (μ.withDensity w) ^ r) ^ (1 / r) :=
        (hroot _).symm
    _ ≤ (((C : ℝ≥0∞) + 1) * eLpNorm u (.ofReal r) (μ.withDensity w) ^ r) ^ (1 / r) := by
        gcongr
        exact h.trans (by gcongr; exact le_self_add)
    _ = ((C : ℝ≥0∞) + 1) ^ (1 / r) * eLpNorm u (.ofReal r) (μ.withDensity w) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr).le, hroot]

/-- Muckenhoupt's theorem in the form used by the abstract extrapolation theorems: for Hölder
conjugate `p, q` and a bound `K`, there are finite nonzero constants `K₁, K₂` such that the
uncentred maximal function of a doubling measure with constant `D` is bounded by `K₁` on
`Lᵖ(w dμ)` and by `K₂` on `L^q(w^{1-q} dμ)` for every `w ∈ A_p` with `[w]_{A_p} ≤ K`. -/
private theorem exists_eLpNorm_uncenteredMaximalFunction_withDensity_le (D : ℝ≥0) {p q : ℝ}
    (hpq : p.HolderConjugate q) (K : ℝ≥0) :
    ∃ K₁ K₂ : ℝ≥0∞, K₁ ≠ 0 ∧ K₁ ≠ ∞ ∧ K₂ ≠ 0 ∧ K₂ ≠ ∞ ∧ ∀ {X : Type u} [PseudoMetricSpace X]
      [MeasurableSpace X] [BorelSpace X] {μ : Measure X}, IsDoubling μ D → ∀ {w : X → ℝ≥0∞},
        μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K →
        (∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity w) →
          eLpNorm (uncenteredMaximalFunction μ u) (.ofReal p) (μ.withDensity w) ≤
            K₁ * eLpNorm u (.ofReal p) (μ.withDensity w)) ∧
        (∀ u : X → ℝ≥0∞, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
          eLpNorm (uncenteredMaximalFunction μ u) (.ofReal q)
              (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
            K₂ * eLpNorm u (.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q))) := by
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le.{u, 0} D p K
  obtain ⟨C₂, hC₂⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_le.{u, 0} D q (K ^ (q - 1))
  have hne {r : ℝ} (hr : 0 < r) (C : ℝ≥0) :
      ((C : ℝ≥0∞) + 1) ^ (1 / r) ≠ 0 ∧ ((C : ℝ≥0∞) + 1) ^ (1 / r) ≠ ∞ :=
    ⟨(ENNReal.rpow_pos (by simp) (by simp)).ne',
      ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hr).le (by simp)⟩
  refine ⟨_, _, (hne hpq.pos C₁).1, (hne hpq.pos C₁).2, (hne hpq.symm.pos C₂).1,
    (hne hpq.symm.pos C₂).2, fun {X} _ _ _ {μ} hD {w} hw hK ↦ ⟨fun u hu ↦
      eLpNorm_uncenteredMaximalFunction_withDensity_le_of_lintegral hw.aemeasurable hpq.pos
        (fun u ↦ hC₁ hD hw hK u) u hu, fun u hu ↦ ?_⟩⟩
  have hσ := (Measure.isMuckenhouptAp_rpow_one_sub_iff hpq).2 hw
  have hσK : μ.muckenhouptApConst q (fun x ↦ w x ^ (1 - q)) ≤ (K ^ (q - 1) : ℝ≥0) := by
    rw [Measure.muckenhouptApConst_rpow_one_sub hpq,
      ENNReal.coe_rpow_of_nonneg _ hpq.symm.sub_one_pos.le]
    exact ENNReal.rpow_le_rpow hK hpq.symm.sub_one_pos.le
  exact eLpNorm_uncenteredMaximalFunction_withDensity_le_of_lintegral hσ.aemeasurable hpq.symm.pos
    (fun u ↦ hC₂ hD hσ hσK u) u hu

/-- The hypothesis of the abstract extrapolation theorem from `1 < p₀`, deduced from an inequality
for the `A_{p₀}` weights. Let `v₀, v₁` be a.e.-measurable and a.e. finite with `M_u vᵢ ≤ cᵢ vᵢ`
for finite `cᵢ`. If `∫ f^{p₀} W ≤ N ∫ g^{p₀} W` for every `W ∈ A_{p₀}` with
`[W]_{A_{p₀}} ≤ c₀ c₁^{p₀-1}` and finite left side, then the same holds for `W = v₀ v₁^{1-p₀}`. -/
private theorem lintegral_rpow_mul_mul_rpow_le (hball : ∀ (x : X) (r : ℝ), μ (ball x r) < ∞)
    {p₀ : ℝ} (hp₀ : 1 < p₀) {c₀ c₁ N : ℝ≥0∞} (hc₀ : c₀ ≠ ∞) (hc₁ : c₁ ≠ ∞)
    {f g v₀ v₁ : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hv₀ : AEMeasurable v₀ μ)
    (hv₁ : AEMeasurable v₁ μ) (hv₀t : ∀ᵐ x ∂μ, v₀ x < ∞) (hv₁t : ∀ᵐ x ∂μ, v₁ x < ∞)
    (hMv₀ : ∀ x, uncenteredMaximalFunction μ v₀ x ≤ c₀ * v₀ x)
    (hMv₁ : ∀ x, uncenteredMaximalFunction μ v₁ x ≤ c₁ * v₁ x)
    (H : ∀ W : X → ℝ≥0∞, μ.IsMuckenhouptAp p₀ W →
      μ.muckenhouptApConst p₀ W ≤ c₀ * c₁ ^ (p₀ - 1) → ∫⁻ x, f x ^ p₀ * W x ∂μ ≠ ∞ →
        ∫⁻ x, f x ^ p₀ * W x ∂μ ≤ N * ∫⁻ x, g x ^ p₀ * W x ∂μ)
    (hfin : ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
      N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ := by
  -- Unless both factors are `A₁` weights, the integrand on the left vanishes almost everywhere.
  suffices h : (∀ᵐ x ∂μ, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) = 0) ∨
      (μ.IsMuckenhouptA1 v₀ ∧ μ.IsMuckenhouptA1 v₁) by
    rcases h with h | ⟨h₀, h₁⟩
    · rw [lintegral_congr_ae h, lintegral_zero]
      exact bot_le
    refine H _ (h₀.isMuckenhouptAp_mul_rpow_one_sub hp₀ h₁)
      ((Measure.muckenhouptApConst_mul_rpow_one_sub_le hp₀ h₀ h₁).trans ?_) hfin
    gcongr
    · exact Measure.muckenhouptA1Const_le_of_ae_le (.of_forall hMv₀)
    · exact Measure.muckenhouptA1Const_le_of_ae_le (.of_forall hMv₁)
  rcases Measure.ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1 hball hc₀ hv₀ (.of_forall hMv₀)
    with h0 | htop | h₀
  · exact .inl (h0.mono fun x hx ↦ by simp [hx])
  · exact .inl ((htop.and hv₀t).mono fun x hx ↦ (hx.2.ne hx.1).elim)
  rcases Measure.ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1 hball hc₁ hv₁ (.of_forall hMv₁)
    with h0 | htop | h₁
  · -- The weight is infinite where `v₀ > 0`, so the finite left side forces `f = 0` there.
    have hW : AEMeasurable (fun x ↦ f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀))) μ :=
      (hf.pow_const p₀).mul (hv₀.mul (hv₁.pow_const _))
    refine .inl ?_
    filter_upwards [ae_lt_top' hW hfin, h0, h₀.ae_pos] with x hx hx0 hpos
    rw [hx0, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hpos.ne'] at hx ⊢
    rcases eq_or_ne (f x ^ p₀) 0 with hfx | hfx
    · rw [hfx, zero_mul]
    · exact absurd hx (by simp [ENNReal.mul_top hfx])
  · exact .inl ((htop.and hv₁t).mono fun x hx ↦ (hx.2.ne hx.1).elim)
  · exact .inr ⟨h₀, h₁⟩

/-- **Rubio de Francia's extrapolation theorem from `A₁` weights.** Let `Φ : ℝ≥0 → ℝ≥0`. For `D`,
`p` and `K` there is a finite constant `C` with the following property. Let `μ` be a doubling
measure with constant `D` on a pseudometric Borel space (in a fixed universe), and let
`f, g : X → ℝ≥0∞` be a.e. measurable with `∫ f W dμ ≤ Φ K₀ * ∫ g W dμ` for every `W ∈ A₁` with
`[W]_{A₁} ≤ K₀` and finite left side. Then `∫ f^p w dμ ≤ C * ∫ g^p w dμ` for every `w ∈ A_p`
(so `1 < p`) with `[w]_{A_p} ≤ K` and `∫ f^p w dμ < ∞`. The constant depends only on `D`, `p`,
`Φ` and `K`. -/
theorem exists_lintegral_rpow_mul_le_of_forall_isMuckenhouptA1 (D : ℝ≥0) (p : ℝ)
    (Φ : ℝ≥0 → ℝ≥0) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X}, IsDoubling μ D → ∀ {f g : X → ℝ≥0∞}, AEMeasurable f μ →
        AEMeasurable g μ →
        (∀ (K₀ : ℝ≥0) (W : X → ℝ≥0∞), μ.IsMuckenhouptA1 W → μ.muckenhouptA1Const W ≤ K₀ →
          ∫⁻ x, f x * W x ∂μ ≠ ∞ → ∫⁻ x, f x * W x ∂μ ≤ Φ K₀ * ∫⁻ x, g x * W x ∂μ) →
        ∀ {w : X → ℝ≥0∞}, μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K →
          ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞ → ∫⁻ x, f x ^ p * w x ∂μ ≤ C * ∫⁻ x, g x ^ p * w x ∂μ := by
  by_cases hp : 1 < p
  swap
  · exact ⟨0, fun {_} _ _ _ {_} _ {_ _} _ _ _ {_} hw ↦ absurd hw.one_lt hp⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨_, K₂, _, _, hK₂0, hK₂, hbd⟩ :=
    exists_eLpNorm_uncenteredMaximalFunction_withDensity_le.{u} D hpq K
  have h2K₂ : 2 * K₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK₂
  have hC : (2 * (Φ (2 * K₂).toNNReal : ℝ≥0∞)) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans hp).le
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
  refine ⟨((2 * (Φ (2 * K₂).toNNReal : ℝ≥0∞)) ^ p).toNNReal,
    fun {X} _ _ _ {μ} hD {f g} hf hg hΦ {w} hw hK hfin ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  refine lintegral_rpow_mul_le_of_extrapolation_one
    (fun u _ ↦ (measurable_uncenteredMaximalFunction μ u).aemeasurable) hpq hw.aemeasurable
    hw.ae_pos (hw.ae_lt_top.mono fun _ h ↦ h.ne) (hbd hD hw hK).2 hf
    (fun _ hu ↦ uncenteredMaximalFunction_tsum_le hu)
    (fun c u hc _ x ↦ (uncenteredMaximalFunction_const_smul (c := c) hc u x).le) hK₂0 hK₂ hg
    (fun v hv hvt hMv hF ↦ ?_) hfin
  -- A majorant `v` with `M_u v ≤ 2 K₂ v` vanishes a.e., is infinite a.e., or is an `A₁` weight.
  rcases Measure.ae_eq_zero_or_ae_eq_top_or_isMuckenhouptA1 hw.measure_ball_lt_top h2K₂ hv
    (.of_forall hMv) with h0 | htop | hA
  · rw [lintegral_congr_ae (g := fun _ ↦ 0) (h0.mono fun x hx ↦ by simp [hx]), lintegral_zero]
    exact bot_le
  · rw [lintegral_congr_ae (g := fun _ ↦ 0) ((htop.and hvt).mono fun x hx ↦ (hx.2.ne hx.1).elim),
      lintegral_zero]
    exact bot_le
  · exact hΦ _ v hA (by
      rw [ENNReal.coe_toNNReal h2K₂]
      exact Measure.muckenhouptA1Const_le_of_ae_le (.of_forall hMv)) hF

/-- **Vector-valued Rubio de Francia extrapolation for Muckenhoupt weights.** Let `1 < p₀` and
`Φ : ℝ≥0 → ℝ≥0`. For `D` and `K` there is a finite constant `C` with the following property. Let
`μ` be a doubling measure with constant `D` on a pseudometric Borel space, and let
`f i, g i : X → ℝ≥0∞`, for `i` in a countable type, be a.e. measurable with
`∫ (f i)^{p₀} W dμ ≤ Φ K₀ * ∫ (g i)^{p₀} W dμ` for every `i` and every `W ∈ A_{p₀}` with
`[W]_{A_{p₀}} ≤ K₀` and finite left side. Then for every `w ∈ A_p` (so `1 < p`) with
`[w]_{A_p} ≤ K`,
`∫ (∑' i, (f i)^{p₀})^{p/p₀} w dμ ≤ C * ∫ (∑' i, (g i)^{p₀})^{p/p₀} w dμ`
whenever the left side is finite. The constant depends only on `D`, `p₀`, `p`, `Φ` and `K`. -/
theorem exists_lintegral_rpow_tsum_rpow_mul_le_of_forall_isMuckenhouptAp (D : ℝ≥0) {p₀ : ℝ}
    (hp₀ : 1 < p₀) (p : ℝ) (Φ : ℝ≥0 → ℝ≥0) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X}, IsDoubling μ D → ∀ {ι : Type v} [Countable ι] {f g : ι → X → ℝ≥0∞},
        (∀ i, AEMeasurable (f i) μ) → (∀ i, AEMeasurable (g i) μ) →
        (∀ (i : ι) (K₀ : ℝ≥0) (W : X → ℝ≥0∞), μ.IsMuckenhouptAp p₀ W →
          μ.muckenhouptApConst p₀ W ≤ K₀ → ∫⁻ x, f i x ^ p₀ * W x ∂μ ≠ ∞ →
            ∫⁻ x, f i x ^ p₀ * W x ∂μ ≤ Φ K₀ * ∫⁻ x, g i x ^ p₀ * W x ∂μ) →
        ∀ {w : X → ℝ≥0∞}, μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K →
          ∫⁻ x, (∑' i, f i x ^ p₀) ^ (p / p₀) * w x ∂μ ≠ ∞ →
            ∫⁻ x, (∑' i, f i x ^ p₀) ^ (p / p₀) * w x ∂μ ≤
              C * ∫⁻ x, (∑' i, g i x ^ p₀) ^ (p / p₀) * w x ∂μ := by
  by_cases hp : 1 < p
  swap
  · exact ⟨0, fun {_} _ _ _ {_} _ {_} _ {_ _} _ _ _ {_} hw ↦ absurd hw.one_lt hp⟩
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨K₁, K₂, hK₁0, hK₁, hK₂0, hK₂, hbd⟩ :=
    exists_eLpNorm_uncenteredMaximalFunction_withDensity_le.{u} D hpq K
  set K₀ : ℝ≥0∞ := 2 * K₂ * (2 * K₁) ^ (p₀ - 1)
  have h2K₁ : 2 * K₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK₁
  have h2K₂ : 2 * K₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK₂
  have hK₀ : K₀ ≠ ∞ :=
    ENNReal.mul_ne_top h2K₂ (ENNReal.rpow_ne_top_of_nonneg (sub_pos.2 hp₀).le h2K₁)
  have hC : (4 * (Φ K₀.toNNReal : ℝ≥0∞) ^ (1 / p₀)) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans hp).le (ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 (zero_lt_one.trans hp₀)).le (by simp)))
  refine ⟨((4 * (Φ K₀.toNNReal : ℝ≥0∞) ^ (1 / p₀)) ^ p).toNNReal,
    fun {X} _ _ _ {μ} hD {ι} _ {f g} hf hg hΦ {w} hw hK hfin ↦ ?_⟩
  obtain ⟨hprimal, hdual⟩ := hbd hD hw hK
  rw [ENNReal.coe_toNNReal hC]
  exact lintegral_rpow_tsum_rpow_mul_le_of_extrapolation
    (fun u _ ↦ (measurable_uncenteredMaximalFunction μ u).aemeasurable) hpq hw.aemeasurable
    hw.ae_pos (hw.ae_lt_top.mono fun _ h ↦ h.ne) hdual
    (fun _ hu ↦ uncenteredMaximalFunction_tsum_le hu)
    (fun c u hc _ x ↦ (uncenteredMaximalFunction_const_smul (c := c) hc u x).le) hp₀.le hK₁0 hK₁
    hK₂0 hK₂ hprimal hf hg
    (fun i _ _ hv₀ hv₁ hv₀t hv₁t hMv₀ hMv₁ hF ↦ lintegral_rpow_mul_mul_rpow_le
      hw.measure_ball_lt_top hp₀ h2K₂ h2K₁ (hf i) hv₀ hv₁ hv₀t hv₁t hMv₀ hMv₁
      (fun W hW hWK ↦ hΦ i _ W hW (by rwa [ENNReal.coe_toNNReal hK₀])) hF) hfin

/-- **Rubio de Francia's extrapolation theorem for Muckenhoupt weights.** Let `1 < p₀` and
`Φ : ℝ≥0 → ℝ≥0`. For `D` and `K` there is a finite constant `C` with the following property. Let
`μ` be a doubling measure with constant `D` on a pseudometric Borel space (in a fixed universe),
and let `f, g : X → ℝ≥0∞` be a.e. measurable with `∫ f^{p₀} W dμ ≤ Φ K₀ * ∫ g^{p₀} W dμ` for every
`W ∈ A_{p₀}` with `[W]_{A_{p₀}} ≤ K₀` and finite left side. Then
`∫ f^p w dμ ≤ C * ∫ g^p w dμ` for every `w ∈ A_p` (so `1 < p`) with `[w]_{A_p} ≤ K` and
`∫ f^p w dμ < ∞`. The constant depends only on `D`, `p₀`, `p`, `Φ` and `K`. -/
theorem exists_lintegral_rpow_mul_le_of_forall_isMuckenhouptAp (D : ℝ≥0) {p₀ : ℝ} (hp₀ : 1 < p₀)
    (p : ℝ) (Φ : ℝ≥0 → ℝ≥0) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X}, IsDoubling μ D → ∀ {f g : X → ℝ≥0∞}, AEMeasurable f μ →
        AEMeasurable g μ →
        (∀ (K₀ : ℝ≥0) (W : X → ℝ≥0∞), μ.IsMuckenhouptAp p₀ W → μ.muckenhouptApConst p₀ W ≤ K₀ →
          ∫⁻ x, f x ^ p₀ * W x ∂μ ≠ ∞ →
            ∫⁻ x, f x ^ p₀ * W x ∂μ ≤ Φ K₀ * ∫⁻ x, g x ^ p₀ * W x ∂μ) →
        ∀ {w : X → ℝ≥0∞}, μ.IsMuckenhouptAp p w → μ.muckenhouptApConst p w ≤ K →
          ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞ → ∫⁻ x, f x ^ p * w x ∂μ ≤ C * ∫⁻ x, g x ^ p * w x ∂μ := by
  obtain ⟨C, hC⟩ :=
    exists_lintegral_rpow_tsum_rpow_mul_le_of_forall_isMuckenhouptAp.{u, 0} D hp₀ p Φ K
  refine ⟨C, fun {X} _ _ _ {μ} hD {f g} hf hg hΦ {w} hw hK hfin ↦ ?_⟩
  have hpow (u : X → ℝ≥0∞) (x : X) : (∑' _ : Unit, u x ^ p₀) ^ (p / p₀) = u x ^ p := by
    rw [tsum_fintype, Fintype.sum_unique, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ (zero_lt_one.trans hp₀).ne']
  simpa only [hpow] using hC hD (ι := Unit) (f := fun _ ↦ f) (g := fun _ ↦ g) (fun _ ↦ hf)
    (fun _ ↦ hg) (fun _ ↦ hΦ) hw hK (by simpa only [hpow] using hfin)

end TauCeti
