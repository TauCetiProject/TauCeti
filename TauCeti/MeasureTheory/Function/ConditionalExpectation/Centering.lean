/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CauchySchwarz
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modifying a conditionally centered function off a set

Let `f` be square integrable with `E[f | m] = 0`, and let `A` be a measurable set which need not
belong to `m`. The function `1_A f` is in general no longer conditionally centered. The main result
of this file corrects it off `A` by an `m`-measurable function `ζ`: the function
`1_A f + 1_{Aᶜ} ζ`, which coincides with `f` on `A`, has conditional expectation zero, and
`E‖1_{Aᶜ} ζ‖² ≤ E[1_A E[‖f‖² | m]]`.

This is how a jump `ΔM_σ` of a square-integrable martingale at a predictable time `σ` is replaced
by a centered jump which is unchanged on `{σ < τ}` and whose second moment is controlled by the
values strictly before the stopping time `τ`, in the proof of the maximal inequality of Métivier
and Pellaumail.

## Main results

* `MeasureTheory.MemLp.exists_centered_indicator_add`: the centered modification off a set.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 19.5.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declaration
`exists_centered_indicator_add`.
-/

public section

open Set

namespace MeasureTheory.MemLp

variable {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : Set Ω} {f : Ω → F}

/-- For a conditionally centered `f`, the conditional mean of `f` on `A` satisfies
`‖E[1_A f | m]‖² ≤ P[A | m] P[Aᶜ | m] E[‖f‖² | m]`. -/
private theorem norm_condExp_indicator_sq_le_mul (hf : MemLp f 2 P) (hf_cond : P[f | m] =ᵐ[P] 0)
    (hm : m ≤ mΩ) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂P, ‖P[A.indicator f | m] ω‖ ^ 2 ≤ P[A.indicator (1 : Ω → ℝ) | m] ω *
      P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have hfi : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have h_add := condExp_add (μ := P) (hfi.indicator hA) (hfi.indicator hA.compl) m
  have h_add2 := condExp_add (μ := P) (hf2.indicator hA) (hf2.indicator hA.compl) m
  rw [indicator_self_add_compl] at h_add h_add2
  filter_upwards [hf.norm_condExp_indicator_sq_le (m := m) hA.nullMeasurableSet,
    hf.norm_condExp_indicator_sq_le (m := m) hA.compl.nullMeasurableSet, h_add, h_add2, hf_cond,
    TauCeti.condExp_indicator_one_add_compl hm hA,
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := A) fun ω _ ↦
      zero_le_one (α := ℝ))),
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := Aᶜ) fun ω _ ↦
      zero_le_one (α := ℝ)))] with ω h1 h2 h3 h4 h5 h6 ha hb
  -- `E[1_{Aᶜ} f | m] = - E[1_A f | m]`, so both bounds hold for `E[1_A f | m]`.
  rw [h5, Pi.add_apply, Pi.zero_apply, eq_comm, add_comm] at h3
  rw [eq_neg_of_add_eq_zero_left h3, norm_neg] at h2
  rw [h4, Pi.add_apply]
  set x := ‖P[A.indicator f | m] ω‖ ^ 2
  calc x = P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * x + P[A.indicator (1 : Ω → ℝ) | m] ω * x := by
        rw [← add_mul, add_comm, h6, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hb) (mul_le_mul_of_nonneg_left h2 ha)
    _ = _ := by ring

omit [CompleteSpace F] in
/-- Dividing a vector `x` with `‖x‖² ≤ a b γ` by `b` gives a vector whose squared norm, weighted by
`b`, is at most `a γ`. The degenerate case `b = 0` is included. -/
private theorem mul_norm_inv_smul_sq_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) {x : F}
    (hx : ‖x‖ ^ 2 ≤ a * b * γ) : b * ‖b⁻¹ • x‖ ^ 2 ≤ a * γ := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · simpa using mul_nonneg ha hγ
  · have h : b * ‖b⁻¹ • x‖ ^ 2 = b⁻¹ * ‖x‖ ^ 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hb.le]
      field_simp
    rw [h, inv_mul_le_iff₀ hb]
    exact hx.trans_eq (by ring)

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- If `ζ` and `γ ≥ 0` are `m`-measurable, `γ` is integrable and `P[B | m] ‖ζ‖² ≤ P[A | m] γ`, then
`1_B ζ` is square integrable, with second moment at most the integral of `γ` over `A`. -/
private theorem memLp_indicator_and_integral_sq_le (hm : m ≤ mΩ) (hA : MeasurableSet A) {B : Set Ω}
    (hB : MeasurableSet B) {ζ : Ω → F} (hζ : StronglyMeasurable[m] ζ) {γ : Ω → ℝ}
    (hγ : StronglyMeasurable[m] γ) (hγi : Integrable γ P) (hγ_nonneg : 0 ≤ᵐ[P] γ)
    (h_le : ∀ᵐ ω ∂P, P[B.indicator (1 : Ω → ℝ) | m] ω * ‖ζ ω‖ ^ 2 ≤
      P[A.indicator (1 : Ω → ℝ) | m] ω * γ ω) :
    MemLp (B.indicator ζ) 2 P ∧ ∫ ω, ‖B.indicator ζ ω‖ ^ 2 ∂P ≤ ∫ ω in A, γ ω ∂P := by
  have h_lint : ∫⁻ ω, ‖B.indicator ζ ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (∫ ω in A, γ ω ∂P) := by
    refine (TauCeti.lintegral_indicator_sq_le_of_condExp_mul_le hm hB hζ h_le).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hγi.integrableOn (ae_restrict_of_ae hγ_nonneg),
      TauCeti.MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul hm hA
        hγ.measurable.ennreal_ofReal]
    exact lintegral_congr_ae (hγ_nonneg.mono fun ω hω ↦ ENNReal.ofReal_mul' hω)
  have h_sq := TauCeti.eLpNorm_two_sq_eq_lintegral (μ := P)
    ((hζ.mono hm).indicator hB).aestronglyMeasurable
  have h_lt := h_sq.trans_lt (h_lint.trans_lt ENNReal.ofReal_lt_top)
  have hζB : MemLp (B.indicator ζ) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((ENNReal.pow_lt_top_iff.1 h_lt).resolve_right two_ne_zero)
  refine ⟨hζB, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hγ_nonneg)),
    hζB.ofReal_integral_norm_sq_eq_lintegral_enorm]

/-- **Centering a square-integrable function on a set** (Métivier 19.5). Let `f` be square
integrable with `E[f | m] = 0`, let `A` be a measurable set, and let `g` be a version of
`E[‖f‖² | m]`. There is an `m`-measurable `ζ` such that `1_A f + 1_{Aᶜ} ζ`, which coincides with
`f` on `A`, has zero conditional expectation given `m`, and `E‖1_{Aᶜ} ζ‖² ≤ E[1_A g]`. -/
theorem exists_centered_indicator_add (hf : MemLp f 2 P) (hf_cond : P[f | m] =ᵐ[P] 0)
    (hA : MeasurableSet A) {g : Ω → ℝ} (hg : P[fun ω ↦ ‖f ω‖ ^ 2 | m] =ᵐ[P] g) :
    ∃ ζ : Ω → F, StronglyMeasurable[m] ζ ∧ MemLp (Aᶜ.indicator ζ) 2 P ∧
      P[A.indicator f + Aᶜ.indicator ζ | m] =ᵐ[P] 0 ∧
      ∫ ω, ‖Aᶜ.indicator ζ ω‖ ^ 2 ∂P ≤ ∫ ω in A, g ω ∂P := by
  have hG_nonneg : 0 ≤ᵐ[P] P[fun ω ↦ ‖f ω‖ ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
  rw [← setIntegral_congr_ae hA (hg.mono fun ω hω _ ↦ hω)]
  by_cases hm : m ≤ mΩ
  swap
  · exact ⟨0, stronglyMeasurable_zero, by simp, by simp [condExp_of_not_le hm],
      by simpa using integral_nonneg_of_ae (ae_restrict_of_ae hG_nonneg)⟩
  -- `ζ = - E[1_A f | m] / P[Aᶜ | m]`
  set a := P[A.indicator (1 : Ω → ℝ) | m]
  set b := P[Aᶜ.indicator (1 : Ω → ℝ) | m]
  set c := P[A.indicator f | m]
  set G := P[fun ω ↦ ‖f ω‖ ^ 2 | m]
  have h_cs : ∀ᵐ ω ∂P, ‖c ω‖ ^ 2 ≤ a ω * b ω * G ω :=
    hf.norm_condExp_indicator_sq_le_mul hf_cond hm hA
  have ha : 0 ≤ᵐ[P] a :=
    condExp_nonneg (ae_of_all _ (indicator_nonneg fun ω _ ↦ zero_le_one (α := ℝ)))
  have hb : 0 ≤ᵐ[P] b :=
    condExp_nonneg (ae_of_all _ (indicator_nonneg fun ω _ ↦ zero_le_one (α := ℝ)))
  set ζ : Ω → F := fun ω ↦ -((b ω)⁻¹ • c ω)
  have hζ : StronglyMeasurable[m] ζ :=
    (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable.smul
      stronglyMeasurable_condExp).neg
  have h_key : ∀ᵐ ω ∂P, b ω * ‖ζ ω‖ ^ 2 ≤ a ω * G ω := by
    filter_upwards [h_cs, ha, hb, hG_nonneg] with ω h1 h2 h3 h4
    rw [norm_neg]
    exact mul_norm_inv_smul_sq_le h2 h3 h4 h1
  obtain ⟨hζA, h_bound⟩ := memLp_indicator_and_integral_sq_le hm hA hA.compl hζ
    stronglyMeasurable_condExp integrable_condExp hG_nonneg h_key
  refine ⟨ζ, hζ, hζA, ?_, h_bound⟩
  -- `E[1_A f + 1_{Aᶜ} ζ | m] = c + b • ζ = 0`
  have hζi : Integrable (Aᶜ.indicator ζ) P := hζA.integrable one_le_two
  filter_upwards [condExp_add ((hf.integrable one_le_two).indicator hA) hζi m,
    TauCeti.condExp_indicator_of_stronglyMeasurable hA.compl hζ
      ((integrable_indicator_iff hA.compl).1 hζi), h_cs] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.zero_apply]
  rcases eq_or_ne (b ω) 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul] at h3
    simpa [b, h0] using h3
  · rw [smul_neg, smul_inv_smul₀ h0, add_neg_cancel]

end MeasureTheory.MemLp
