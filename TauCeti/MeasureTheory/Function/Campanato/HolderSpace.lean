/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.MeasureTheory.Function.Campanato
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Campanato's characterization with equivalent norms

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, let `p ≥ 1` and `α > 0`, and let `Ω ⊆ E` have the measure density property below a scale
`ρ > 0`: `c μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)` for `x ∈ Ω` and `0 < r ≤ ρ`. Campanato's theorem
(`TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top`) identifies the
Campanato space `𝓛^{p,λ}(Ω)`, `λ = n + p α`, with the functions agreeing almost everywhere on
`Ω` with an `α`-Hölder function. This file adds the norms: on `Lᵖ(Ω) ∩ 𝓛^{p,λ}(Ω)`, the norm

`‖f‖_{Lᵖ(Ω)} + [f]_{p,λ}`

is equivalent to the norm `‖g‖_∞ + [g]_α` of the bounded Hölder space `C^{0,α}(closure Ω)`
(`TauCeti.HolderSpace α (closure Ω) F`) of the continuous representative `g` of `f`, where
`[f]_{p,λ}` is the `p`-th root of `TauCeti.MeasureTheory.campanatoSeminormPow`:

* `TauCeti.MeasureTheory.exists_holderSpace_ae_eq_and_enorm_le_eLpNorm_add_campanatoSeminormPow`:
  there is a constant `C`, depending only on `μ`, `c`, `ρ`, `p` and `α`, such that every
  `f ∈ Lᵖ(Ω)` with `[f]_{p,λ} < ∞` agrees almost everywhere on `Ω` with some
  `g ∈ C^{0,α}(closure Ω)` with `‖g‖ ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{p,λ})`;
* `TauCeti.MeasureTheory.eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm`: conversely, for
  every set `Ω` and every `p > 0`, a function agreeing almost everywhere on `Ω` with a bounded
  `α`-Hölder function `g` on a set containing `Ω` satisfies
  `‖f‖_{Lᵖ(Ω)} + [f]_{p,λ} ≤ (μ(Ω)^{1/p} + 2^α μ(B(0, 1))^{1/p}) ‖g‖`.

On a bounded set `Ω` the Lebesgue norm is needed on the left: the Campanato seminorm vanishes on
constants. The first estimate also bounds the supremum of `g`, from the average of `f` over a ball
of radius `ρ`, which the Lebesgue norm controls through the measure density property
(`TauCeti.MeasureTheory.enorm_setAverage_closedBall_restrict_le_mul_eLpNorm`). Bounded Lipschitz
domains have the measure density property at every scale, and there the two estimates are
Campanato's characterization `𝓛^{p,λ}(Ω) = C^{0,α}(closure Ω)` with equivalent norms, for
`n < λ ≤ n + p`.

## References

* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Theorem 5.5.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory Module
open scoped NNReal ENNReal

namespace TauCeti

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {Ω : Set E} {c : ℝ≥0} {p : ℝ}

/-- **Averages bounded by a Lebesgue norm, on a set with the measure density property.** Let
`p ≥ 1` and `c > 0`. If `Ω` has density at least `c` in `closedBall x r`, `r > 0`, then the
average of `f` over `closedBall x r` for `μ.restrict Ω` has norm at most
`(c rⁿ μ(B(0, 1)))^(-1/p) ‖f‖_{Lᵖ(Ω)}`, where `n` is the dimension. -/
theorem enorm_setAverage_closedBall_restrict_le_mul_eLpNorm {x : E} {r : ℝ} (hp : 1 ≤ p)
    (hc : 0 < c) (hr : 0 < r) (hd : (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω)) :
    ‖⨍ y in closedBall x r, f y ∂μ.restrict Ω‖ₑ ≤
      ENNReal.ofReal ((c * r ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹)) *
        eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set X : ℝ := c * r ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)
  have hX : 0 < X := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne)
  -- Hölder's inequality on the ball, whose measure the density of `Ω` bounds below.
  have h := enorm_setAverage_le (mu := μ.restrict Ω) (s := closedBall x r) (f := f)
    (ENNReal.one_le_ofReal.2 hp)
  rw [ENNReal.toReal_ofReal hp0.le] at h
  refine h.trans ?_
  rw [← ENNReal.ofReal_rpow_of_pos hX, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
    (μ.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall x hr hd) (inv_nonneg.2 hp0.le)))
    (eLpNorm_restrict_le _ _ _ _)

/-- The Hölder representative behind
`exists_holderSpace_ae_eq_and_enorm_le_eLpNorm_add_campanatoSeminormPow`. With real bounds `L` on
the Lebesgue norm of `f` and `M` on its mean oscillation constant below the scale `ρ`, the precise
representative of `f` for `μ.restrict Ω` agrees on `Ω` with an element of `C^{0,α}(closure Ω)` of
norm at most `a L + D M ρ^α + 2 · 2^α (D M + a L ρ^(-α))`, where `a = (c ρⁿ μ(B(0, 1)))^(-1/p)` and
`D = 2ⁿ / (c (1 - 2^(-α)))`: the first two terms bound its supremum and the last its Hölder
constant. -/
private lemma exists_holderSpace_eq_preciseRepresentative_and_norm_le [CompleteSpace F]
    {α : ℝ≥0} {ρ L M : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hc : 0 < c) (hρ : 0 < ρ)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω))
    (hf : LocallyIntegrable f (μ.restrict Ω)) (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hL : eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) ≤ ENNReal.ofReal L)
    (hosc : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ⨍ y in closedBall x r, ‖f y - ⨍ z in closedBall x r, f z ∂μ.restrict Ω‖ ∂μ.restrict Ω ≤
        M * r ^ (α : ℝ)) :
    ∃ g : HolderSpace α (closure Ω) F,
      (∀ x (hx : x ∈ Ω), g ⟨x, subset_closure hx⟩ = preciseRepresentative (μ.restrict Ω) f x) ∧
      ‖g‖ ≤ (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹) * L +
        2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ)))) * (M * ρ ^ (α : ℝ)) +
        2 * 2 ^ (α : ℝ) * (2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ)))) * M +
          (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹) * L *
            ρ ^ (-(α : ℝ))) := by
  set a : ℝ := (c * ρ ^ (finrank ℝ E : ℝ) * μ.real (closedBall 0 1)) ^ (-p⁻¹)
  set D : ℝ := 2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ))))
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hD : 0 ≤ D := div_nonneg (by positivity)
    (mul_nonneg c.property (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.2 (NNReal.coe_nonneg α)))))
  have hfρ : ∀ x, IntegrableOn f (closedBall x ρ) (μ.restrict Ω) := fun x ↦
    hf.integrableOn_isCompact (isCompact_closedBall x ρ)
  -- The Lebesgue norm bounds the averages over the balls of radius `ρ`.
  have havg : ∀ x ∈ Ω, ‖⨍ y in closedBall x ρ, f y ∂μ.restrict Ω‖ ≤ a * L := fun x hx ↦ by
    have h := (enorm_setAverage_closedBall_restrict_le_mul_eLpNorm hp hc hρ
      (hdens x hx ρ hρ le_rfl)).trans (mul_le_mul' le_rfl hL)
    rw [← ENNReal.ofReal_mul ha, ← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hL0)).1 h
  -- So do the values of the precise representative, which lie near these averages.
  have hsup : ∀ x ∈ Ω, ‖preciseRepresentative (μ.restrict Ω) f x‖ ≤ a * L + D * (M * ρ ^ (α : ℝ)) :=
    fun x hx ↦ by
      have h := norm_setAverage_closedBall_restrict_sub_preciseRepresentative_le
        (α := (α : ℝ)) hα hc (hfρ x) (hdens x hx) (hosc x hx) hρ le_rfl
      rw [norm_sub_rev] at h
      exact (norm_le_insert' _ _).trans (add_le_add (havg x hx) h)
  obtain ⟨g, hg, hgS⟩ := HolderSpace.exists_apply_eq_and_norm_le_of_holderOnWith hα
    (by positivity) hsup
    (holderOnWith_preciseRepresentative_restrict_of_setAverage_norm_sub_le_of_norm_le hα hc hρ
      hdens (fun x _ ↦ hfρ x) hosc havg)
  exact ⟨g, hg, hgS.trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])⟩

/-- **Campanato's characterization with norms, from the Campanato space to the Hölder space.**
Let `α > 0`, `p ≥ 1`, `c > 0` and `ρ > 0`, and let `Ω` be a null-measurable set with density at
least `c` in every closed ball centred in `Ω` of radius `0 < r ≤ ρ`:
`c μ(B(x, r)) ≤ μ(B(x, r) ∩ Ω)`. There is a constant `C` such that every `f ∈ Lᵖ(Ω)` lying in the
Campanato space `𝓛^{p,λ}(Ω)`, `λ = n + p α` with `n` the dimension, agrees almost everywhere on `Ω`
with an element `g` of the bounded Hölder space `C^{0,α}(closure Ω)` of norm

`‖g‖_∞ + [g]_α ≤ C (‖f‖_{Lᵖ(Ω)} + [f]_{p,λ})`,

where `[f]_{p,λ}` is the `p`-th root of `campanatoSeminormPow`. The set `Ω` need not be bounded.
-/
theorem exists_holderSpace_ae_eq_and_enorm_le_eLpNorm_add_campanatoSeminormPow [CompleteSpace F]
    {α : ℝ≥0} {ρ : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hc : 0 < c) (hρ : 0 < ρ)
    (hΩ : NullMeasurableSet Ω μ)
    (hdens : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ ρ →
      (c : ℝ≥0∞) * μ (closedBall x r) ≤ μ (closedBall x r ∩ Ω)) :
    ∃ C : ℝ≥0, ∀ f : E → F, MemLp f (ENNReal.ofReal p) (μ.restrict Ω) →
      campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ≠ ⊤ →
      ∃ g : HolderSpace α (closure Ω) F,
        (∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ closure Ω, g ⟨x, hx⟩ = f x) ∧
        ‖g‖ₑ ≤ C * (eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
          campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ^ p⁻¹) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := μ.real (closedBall (0 : E) 1)
  set D : ℝ := 2 ^ finrank ℝ E / (c * (1 - 2 ^ (-(α : ℝ))))
  set a : ℝ := (c * ρ ^ n * ω) ^ (-p⁻¹)
  set b : ℝ := (c * ω) ^ (-p⁻¹)
  set C₁ : ℝ := a * (1 + 2 * 2 ^ (α : ℝ) * ρ ^ (-(α : ℝ)))
  set C₂ : ℝ := b * D * (ρ ^ (α : ℝ) + 2 * 2 ^ (α : ℝ))
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  have hD : 0 ≤ D := div_nonneg (by positivity)
    (mul_nonneg c.property (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (neg_nonpos.2 (NNReal.coe_nonneg α)))))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨Real.toNNReal (C₁ + C₂), fun f hf hfin ↦ ?_⟩
  set L : ℝ := (eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω)).toReal
  set Mp : ℝ≥0 := (campanatoSeminormPow μ Ω p (n + p * α) f).toNNReal
  have hL : eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ (Mp : ℝ) ^ p⁻¹ := Real.rpow_nonneg Mp.coe_nonneg _
  have hloc : LocallyIntegrable f (μ.restrict Ω) :=
    hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp)
  -- The Campanato seminorm bounds the mean oscillation by `M r^α`, `M = b Mp^(1/p)`.
  have hM : ((Mp : ℝ) / (c * ω)) ^ p⁻¹ = b * (Mp : ℝ) ^ p⁻¹ := by
    rw [Real.div_rpow Mp.coe_nonneg (by positivity), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by positivity)]
  obtain ⟨g, hg, hgS⟩ := exists_holderSpace_eq_preciseRepresentative_and_norm_le
    (M := ((Mp : ℝ) / (c * ω)) ^ p⁻¹) hα hp hc hρ hdens hloc hL0 (by positivity) hL.le
    fun x hx r hr hrρ ↦ setAverage_norm_sub_le_of_campanatoSeminormPow_le hp hc
      (ENNReal.coe_toNNReal hfin).ge hx hr (hdens x hx r hr hrρ)
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [ae_eq_preciseRepresentative_of_hasBesicovitchCovering hloc,
      ae_restrict_mem₀ hΩ] with x hx hxΩ _
    exact (hg x hxΩ).trans hx.symm
  -- The bound `C₁ L + C₂ m ≤ (C₁ + C₂) (L + m)` with `m = Mp^(1/p)`, read in `ℝ≥0∞`.
  have hreal : ‖g‖ ≤ (C₁ + C₂) * (L + (Mp : ℝ) ^ p⁻¹) :=
    calc ‖g‖ ≤ C₁ * L + C₂ * (Mp : ℝ) ^ p⁻¹ := hgS.trans_eq <| by
          rw [hM]
          simp only [C₁, C₂, a, b, D, n]
          ring
      _ ≤ (C₁ + C₂) * (L + (Mp : ℝ) ^ p⁻¹) := by nlinarith
  have hcamp : campanatoSeminormPow μ Ω p (n + p * α) f ^ p⁻¹ =
      ENNReal.ofReal ((Mp : ℝ) ^ p⁻¹) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg Mp.coe_nonneg (inv_nonneg.2 hp0.le),
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hfin]
  rw [← ofReal_norm, hL, hcamp, ← ENNReal.ofReal_add hL0 hm0, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (add_nonneg hC₁ hC₂), ← ENNReal.ofReal_mul (add_nonneg hC₁ hC₂)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Campanato's characterization with norms, from the Hölder space to the Campanato space.** Let
`p > 0` and let `Ω ⊆ s` be a null-measurable set. If `f` agrees almost everywhere on `Ω` with an
element `g` of the bounded Hölder space `C^{0,α}(s)`, then

`‖f‖_{Lᵖ(Ω)} + [f]_{p,λ} ≤ (μ(Ω)^(1/p) + 2^α μ(B(0, 1))^(1/p)) (‖g‖_∞ + [g]_α)`,

where `λ = n + p α` with `n` the dimension and `[f]_{p,λ}` is the `p`-th root of
`campanatoSeminormPow`. -/
theorem eLpNorm_add_campanatoSeminormPow_rpow_le_mul_enorm [CompleteSpace F] {α : ℝ≥0} {s : Set E}
    (hp : 0 < p) (hΩ : NullMeasurableSet Ω μ) (hΩs : Ω ⊆ s) (g : HolderSpace α s F)
    (hfg : ∀ᵐ x ∂μ.restrict Ω, ∀ hx : x ∈ s, g ⟨x, hx⟩ = f x) :
    eLpNorm f (ENNReal.ofReal p) (μ.restrict Ω) +
        campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) f ^ p⁻¹ ≤
      (μ Ω ^ p⁻¹ + 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹) * ‖g‖ₑ := by
  -- The values of `g`, extended by zero off `s`.
  set h : E → F := Function.extend Subtype.val g 0
  have hgh : ∀ x : s, h x = g x := fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hfh : f =ᵐ[μ.restrict Ω] h := by
    filter_upwards [hfg, ae_restrict_mem₀ hΩ] with x hx hxΩ
    rw [← hx (hΩs hxΩ), hgh ⟨x, hΩs hxΩ⟩]
  have hcont : ContinuousOn h s := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    exact funext hgh
  have hhm : AEStronglyMeasurable h (μ.restrict Ω) := by
    obtain ⟨t, htΩ, ht, htae⟩ := hΩ.exists_measurable_subset_ae_eq
    rw [← Measure.restrict_congr_set htae]
    exact (hcont.mono (htΩ.trans hΩs)).aestronglyMeasurable ht
  rw [eLpNorm_congr_ae hfh, campanatoSeminormPow_congr_ae hfh, add_mul]
  refine add_le_add ?_ ?_
  · -- The supremum norm bounds the Lebesgue norm.
    refine (eLpNorm_le_of_ae_bound hhm (ae_of_all _ fun x ↦ ?_ : ∀ᵐ x ∂μ.restrict Ω,
      ‖h x‖ ≤ ‖g‖)).trans_eq ?_
    · by_cases hx : x ∈ s
      · rw [hgh ⟨x, hx⟩]
        exact g.norm_apply_le _
      · rw [show h x = 0 from Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)]
        simp
    · rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le, ofReal_norm]
  · -- The Hölder seminorm bounds the Campanato seminorm.
    have hH : HolderOnWith ‖g‖₊ α h Ω :=
      (g.holderOnWith_of_apply_eq fun x ↦ (hgh x).symm).mono hΩs
    calc campanatoSeminormPow μ Ω p (finrank ℝ E + p * α) h ^ p⁻¹
        ≤ (ENNReal.ofReal ((2 ^ (α : ℝ) * ‖g‖₊) ^ p) * μ (closedBall 0 1)) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (campanatoSeminormPow_le_of_holderOnWith hp.le hΩ hH hhm)
            (inv_nonneg.2 hp.le)
      _ = 2 ^ (α : ℝ) * μ (closedBall 0 1) ^ p⁻¹ * ‖g‖ₑ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hp.le),
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp.ne', Real.rpow_one,
          ENNReal.ofReal_mul (by positivity), coe_nnNorm, ofReal_norm,
          ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
        ring

end MeasureTheory

end TauCeti
