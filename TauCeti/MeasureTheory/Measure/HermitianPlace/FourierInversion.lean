/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# Fibre integrals of a hermitian form by Fourier inversion

Let `A` be a place (`TauCeti.HermitianPlace`) and let the measures `l_β` on `A^ι`, indexed by the
skew elements `β`, disintegrate a measure `μ` along the form `x ↦ x*Jx`
(`TauCeti.HermitianPlace.IsDisintegration`), so that `l_β` lives on the quadric `x*Jx = δ⁻¹β`. For a
continuous `f ≥ 0` with compact support, this file recovers the fibre integral `∫ f dl_t` from the
integrals of `f` against the characters `x ↦ ψ(τ b (x*Jx - δ⁻¹t))`, for `b` skew.

The function `β ↦ ∫ f dl_β` is the density with respect to `ν` of the image of `f μ` under the
form, read in the skew elements (`TauCeti.HermitianPlace.IsDisintegration.map_withDensity`). So the
integral of `f` against the character of frequency `b` is the Fourier transform of this density at
`b`, twisted by `t`. At a finite place with integers `O`
(`TauCeti.HermitianPlace.IsFinitePlace`), Fourier inversion holds on the skew elements: if `g` is
integrable, continuous at `t`, and has an integrable transform, the integral of the transform
twisted by `t` is `g(t)` (`TauCeti.HermitianPlace.IsFinitePlace.integral_integral_ψ_smul`). To prove
it, cut the frequencies to `u b ∈ O` for a self-adjoint unit `u`. By orthogonality of characters the
cut integral is the mean of `g` over `t + uO`, and it tends to `g(t)` as `u` tends to `0`.

Together these give the local density of `f` at `δ⁻¹t`
(`TauCeti.HermitianPlace.IsDisintegration.integral_integral_mul_ψ`):
`∫ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x) dν(b) = ∫ f dl_t`
if the outer integrand is integrable.

## Main results

* `TauCeti.HermitianPlace.IsDisintegration.map_withDensity`: at any place, the image of `f μ` under
  the form has density `β ↦ ∫ f dl_β`.
* `TauCeti.HermitianPlace.IsDisintegration.integral_smul_comp_quadricIndex`: the integral of
  `f(x) φ(x*Jx)` as an integral over the skew elements.
* `TauCeti.HermitianPlace.IsFinitePlace.forall_ψ_eq_one_iff`: duality on the skew elements.
* `TauCeti.HermitianPlace.IsFinitePlace.integral_integral_ψ_smul`: Fourier inversion on the skew
  elements at a finite place.
* `TauCeti.HermitianPlace.IsDisintegration.integral_integral_mul_ψ` and
  `TauCeti.HermitianPlace.IsDisintegration.enorm_integral_integral_mul_ψ_le`: the fibre integral as
  a local density, and the inequality that holds without integrability.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965):
  local densities as fibre measures and as integrals of Fourier transforms.

## Attribution

The results at a finite place follow `New.Floors.IntegralPlace.psi_skew_eq_one_iff`,
`New.Floors.IntegralPlace.setIntegral_eq_slab`, `New.Floors.IntegralPlace.tendsto_average_skew`,
`New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral` and
`New.Floors.IntegralPlace.enorm_localDensity_le` in
`src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the frequencies are cut in the integral
over `A^ι`; here the form is first pushed forward to the skew elements, and inversion is a statement
about functions on these.
-/

public section

noncomputable section

open MeasureTheory Matrix Filter Topology Set
open scoped ENNReal NNReal CompactlySupported Pointwise

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] {P : HermitianPlace A}
  {E : Type*} [NormedAddCommGroup E]

/-! ### The image of a measure under the form -/

section Disintegration

variable {ι : Type*} [Fintype ι] {J : Matrix ι ι A} {μ : Measure (ι → A)}
  {l : skewAdjoint A → Measure (ι → A)}

omit [T2Space A] in
private theorem measurable_quadricIndex_form (P : HermitianPlace A) (J : Matrix ι ι A) :
    Measurable fun x : ι → A ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x) :=
  P.measurable_quadricIndex.comp
    (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)).measurable

omit [T2Space A] in
/-- **The density of the form.** If `(l_β)` disintegrates `μ` along `x ↦ x*Jx`, then for a
measurable `f ≥ 0` the image of `f μ` under the form, read in the skew elements, has density
`β ↦ ∫ f dl_β` with respect to `ν`. -/
theorem IsDisintegration.map_withDensity (hl : P.IsDisintegration J μ l) {f : (ι → A) → ℝ≥0∞}
    (hf : Measurable f) :
    (μ.withDensity f).map (fun x ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) =
      P.ν.withDensity fun β ↦ ∫⁻ x, f x ∂l β := by
  have hq := measurable_quadricIndex_form P J
  ext s hs
  have h := P.lintegral_quadricIndex hl.lintegral_eq (G := fun p ↦ s.indicator 1 p.1 * f p.2)
    (((measurable_one.indicator hs).comp measurable_fst).mul (hf.comp measurable_snd))
  rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs), withDensity_apply _ hs,
    ← lintegral_indicator (hq hs), ← lintegral_indicator hs]
  calc _ = _ := lintegral_congr fun x ↦ by
        by_cases hx : P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ s <;> simp [indicator, hx]
    _ = _ := h
    _ = _ := lintegral_congr fun β ↦ by by_cases hβ : β ∈ s <;> simp [hβ]

omit [T2Space A] in
/-- If `(l_β)` disintegrates `μ` along `x ↦ x*Jx`, then `∫ f(x) φ(x*Jx) dμ(x)`, for `f ≥ 0`
continuous with compact support and `φ` a function of the form read in the skew elements, is the
integral over the skew elements of `φ(β) ∫ f dl_β`. -/
theorem IsDisintegration.integral_smul_comp_quadricIndex [NormedSpace ℝ E]
    (hl : P.IsDisintegration J μ l) (f : C_c(ι → A, ℝ≥0)) {φ : skewAdjoint A → E}
    (hφ : StronglyMeasurable φ) :
    ∫ x, (f x : ℝ) • φ (P.quadricIndex (star x ⬝ᵥ J *ᵥ x)) ∂μ =
      ∫ β, (∫⁻ x, f x ∂l β).toReal • φ β ∂P.ν := by
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  rw [← integral_withDensity_eq_integral_toReal_smul (hl.continuous_lintegral f).measurable
      (ae_of_all _ (hl.lintegral_lt_top f)), ← hl.map_withDensity hf,
    integral_map (measurable_quadricIndex_form P J).aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
  simp

omit [ContinuousStar A] [T2Space A] in
/-- The fibre integrals `β ↦ ∫ f dl_β` of a continuous `f ≥ 0` with compact support are integrable
over the skew elements, if `μ` is finite on compact sets. -/
theorem IsDisintegration.integrable_toReal_lintegral [IsFiniteMeasureOnCompacts μ]
    (hl : P.IsDisintegration J μ l) (f : C_c(ι → A, ℝ≥0)) :
    Integrable (fun β ↦ (∫⁻ x, f x ∂l β).toReal) P.ν := by
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hint : Integrable (fun x ↦ (f x : ℝ)) μ :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left NNReal.coe_zero)
  refine integrable_toReal_of_lintegral_ne_top
    (hl.continuous_lintegral f).measurable.aemeasurable ?_
  rw [← hl.lintegral_eq (fun p ↦ f p.2) (hf.comp measurable_snd)]
  simpa using hint.lintegral_lt_top.ne

end Disintegration

/-! ### Fourier inversion on the skew elements of a finite place -/

namespace IsFinitePlace

variable {O : Subring A} (h : P.IsFinitePlace O)
include h

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
/-- **Duality on the skew elements.** At a finite place with integers `O`, let `ψ` be trivial on the
traces `x + star x`, let `u` be a self-adjoint unit of `A` and `β` skew. The character
`b ↦ ψ(τ b δ⁻¹β)` is trivial on the skew `b` with `u b ∈ O` if and only if `u⁻¹β ∈ O`. -/
theorem forall_ψ_eq_one_iff (hψ : ∀ x, P.ψ (x + star x) = 1) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) (β : skewAdjoint A) :
    (∀ b : skewAdjoint A, (u : A) * b ∈ O → P.ψ (P.τ * b * (↑P.δ⁻¹ * β)) = 1) ↔
      (↑u⁻¹ : A) * β ∈ O := by
  have hu' : star (↑u⁻¹ : A) = ↑u⁻¹ :=
    congrArg Units.val (IsSelfAdjoint.inv (x := u) (Units.ext hu.star_eq)).star_eq
  have hβ : star (β : A) = -β := skewAdjoint.mem_iff.1 β.property
  refine ⟨fun hall ↦ (h.forall_ψ_mul_eq_one_iff _).1 fun r hr ↦ ?_, fun hv b hb ↦ ?_⟩
  · -- Take `b = u⁻¹ δ (r + star r)`; then `r u⁻¹β` is `τ b δ⁻¹β` plus a trace.
    have hb : (↑u⁻¹ : A) * (P.δ * (r + star r)) ∈ skewAdjoint A := by
      rw [skewAdjoint.mem_iff, star_mul', star_mul', hu', P.star_δ, star_add, star_star]
      ring
    have hbO : (u : A) * (↑u⁻¹ * (P.δ * (r + star r))) ∈ O := by
      rw [u.mul_inv_cancel_left]
      exact O.mul_mem h.δ_mem (O.add_mem hr (h.star_mem r hr))
    have hsplit : r * (↑u⁻¹ * β) =
        P.τ * (↑u⁻¹ * (P.δ * (r + star r))) * (↑P.δ⁻¹ * β) +
          (star P.τ * r * (↑u⁻¹ * β) + star (star P.τ * r * (↑u⁻¹ * β))) := by
      simp only [star_mul', star_star, hu', hβ]
      linear_combination (-(r * ↑u⁻¹ * β)) * P.τ_add_star -
        P.τ * ↑u⁻¹ * (r + star r) * β * P.δ.mul_inv
    rw [hsplit, P.ψ.map_add_eq_mul, hall ⟨_, hb⟩ hbO, hψ, one_mul]
  · have hsplit : P.τ * b * (↑P.δ⁻¹ * β) = P.τ * ↑P.δ⁻¹ * (u * b) * (↑u⁻¹ * β) := by
      linear_combination (-(P.τ * b * ↑P.δ⁻¹ * β)) * u.mul_inv
    rw [hsplit]
    exact (h.forall_ψ_mul_eq_one_iff _).2 hv _
      (O.mul_mem (O.mul_mem h.τ_mem h.δ_inv_mem) hb)

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] in
/-- The skew elements `b` with `a b` integral form a measurable set. -/
private theorem measurableSet_setOf_mul_mem (a : A) :
    MeasurableSet {b : skewAdjoint A | a * b ∈ O} :=
  (h.isOpen.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] in
/-- **Orthogonality on the skew elements**: the integral of the character `b ↦ ψ(τ b δ⁻¹β)` over the
skew `b` with `u b ∈ O` is the measure of this set if `u⁻¹β ∈ O`, and `0` otherwise. -/
private theorem setIntegral_ψ (hψ : ∀ x, P.ψ (x + star x) = 1) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) (β : skewAdjoint A) :
    ∫ b in {b : skewAdjoint A | (u : A) * b ∈ O}, (P.ψ (P.τ * b * (↑P.δ⁻¹ * β)) : ℂ) ∂P.ν =
      {β : skewAdjoint A | (↑u⁻¹ : A) * β ∈ O}.indicator
        (fun _ ↦ (P.ν.real {b : skewAdjoint A | (u : A) * b ∈ O} : ℂ)) β := by
  by_cases hβ : (↑u⁻¹ : A) * β ∈ O
  · rw [indicator_of_mem (by exact hβ), setIntegral_congr_fun (h.measurableSet_setOf_mul_mem _)
      fun b hb ↦ by rw [(h.forall_ψ_eq_one_iff hψ hu β).2 hβ b hb], setIntegral_const]
    simp
  · rw [indicator_of_notMem (by exact hβ)]
    have hne := mt (h.forall_ψ_eq_one_iff hψ hu β).1 hβ
    push Not at hne
    obtain ⟨b, hb, hb'⟩ := hne
    let M : AddSubgroup (skewAdjoint A) :=
      O.toAddSubgroup.comap ((AddMonoidHom.mulLeft (u : A)).comp (skewAdjoint A).subtype)
    let χ : AddChar (skewAdjoint A) Circle := P.ψ.compAddMonoidHom
      ((AddMonoidHom.mulRight (↑P.δ⁻¹ * (β : A))).comp
        ((AddMonoidHom.mulLeft P.τ).comp (skewAdjoint A).subtype))
    have h0 := χ.setIntegral_vadd_addSubgroup_eq_zero P.ν M 0 (v := b) hb hb'
    rw [zero_vadd] at h0
    exact h0

/-- For a self-adjoint unit `u`, the skew `b` with `u b ∈ O` have positive finite measure. -/
private theorem ν_setOf_mul_mem_ne {u : Aˣ} (hu : IsSelfAdjoint (u : A)) :
    P.ν {b : skewAdjoint A | (u : A) * b ∈ O} ≠ 0 ∧
      P.ν {b : skewAdjoint A | (u : A) * b ∈ O} ≠ ∞ := by
  have hd : (distribHaarChar A u : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne'
  rw [h.ν_setOf_mul_mem _ hu]
  exact ⟨by simp [ENNReal.rpow_eq_zero_iff, hd], by simp [ENNReal.rpow_eq_top_iff, hd]⟩

/-- For a self-adjoint unit `u`, the measure of the skew elements in `t + uO` is inverse to the
measure of the skew `b` with `u b ∈ O`. -/
private theorem ν_setOf_inv_mul_sub_mem {u : Aˣ} (hu : IsSelfAdjoint (u : A))
    (t : skewAdjoint A) :
    P.ν {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O} =
      (P.ν {b : skewAdjoint A | (u : A) * b ∈ O})⁻¹ := by
  have hinv : IsSelfAdjoint (↑u⁻¹ : A) :=
    congrArg Units.val (IsSelfAdjoint.inv (x := u) (Units.ext hu.star_eq)).star_eq
  -- `t + uO` has the measure of `uO`.
  have htrans : P.ν {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O} =
      P.ν {b : skewAdjoint A | (↑u⁻¹ : A) * b ∈ O} := by
    have := measure_preimage_add_right P.ν (-t) {b : skewAdjoint A | (↑u⁻¹ : A) * b ∈ O}
    simp only [sub_eq_add_neg]
    exact this
  rw [htrans, h.ν_setOf_mul_mem _ hinv, h.ν_setOf_mul_mem _ hu, map_inv,
    ENNReal.coe_inv distribHaarChar_pos.ne', ENNReal.inv_rpow]

/-- The means of an integrable function `g`, continuous at `t`, over the sets `t + uₙO` of skew
elements tend to `g(t)` when the self-adjoint units `uₙ` tend to `0`. The measure of the skew `b`
with `uₙ b ∈ O` is the inverse of the measure of `t + uₙO`. -/
private theorem tendsto_smul_setIntegral [NormedSpace ℝ E] [CompleteSpace E]
    {g : skewAdjoint A → E} (hgi : Integrable g P.ν) {t : skewAdjoint A} (hg : ContinuousAt g t)
    {u : ℕ → Aˣ} (hu : ∀ n, IsSelfAdjoint (u n : A))
    (hu0 : Tendsto (fun n ↦ (u n : A)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.ν.real {b : skewAdjoint A | (u n : A) * b ∈ O} •
      ∫ β in {β : skewAdjoint A | (↑(u n)⁻¹ : A) * ↑(β - t) ∈ O}, g β ∂P.ν) atTop (𝓝 (g t)) := by
  let S (n : ℕ) : Set (skewAdjoint A) := {β | (↑(u n)⁻¹ : A) * ↑(β - t) ∈ O}
  have hS_eq (n : ℕ) : P.ν (S n) = (P.ν {b : skewAdjoint A | (u n : A) * b ∈ O})⁻¹ :=
    h.ν_setOf_inv_mul_sub_mem (hu n) t
  have hball (n : ℕ) := h.ν_setOf_mul_mem_ne (hu n)
  have hS_fin (n : ℕ) : P.ν (S n) < ∞ := by
    rw [hS_eq, ENNReal.inv_lt_top]
    exact pos_iff_ne_zero.2 (hball n).1
  have hmul (n : ℕ) : P.ν.real {b : skewAdjoint A | (u n : A) * b ∈ O} * P.ν.real (S n) = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, hS_eq,
      ENNReal.mul_inv_cancel (hball n).1 (hball n).2, ENNReal.toReal_one]
  -- The sets `t + uₙO` shrink to `t`, as `O` is compact.
  have hsmall {W : Set (skewAdjoint A)} (hW : W ∈ 𝓝 t) : ∀ᶠ n in atTop, S n ⊆ W := by
    rw [(IsInducing.subtypeVal.comp (Homeomorph.subRight t).isInducing).nhds_eq_comap t] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    have hV0 : V ∈ 𝓝 (0 : A) := by simpa using hV
    have hO : ∀ᶠ a in 𝓝 (0 : A), ∀ r ∈ (O : Set A), a * r ∈ V :=
      h.isCompact.eventually_forall_of_forall_eventually fun r _ ↦
        (continuous_mul.tendsto' ((0 : A), r) 0 (zero_mul r)).eventually hV0
    filter_upwards [hu0.eventually hO] with n hn β hβ
    refine hVW ?_
    have := hn _ hβ
    rwa [Units.mul_inv_cancel_left] at this
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hsmall (hg.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  refine ⟨N, fun n hn ↦ ?_⟩
  set c := P.ν.real {b : skewAdjoint A | (u n : A) * b ∈ O}
  have hdiff : c • ∫ β in S n, g β ∂P.ν - g t = c • ∫ β in S n, (g β - g t) ∂P.ν := by
    rw [integral_sub hgi.integrableOn (integrableOn_const (hS_fin n).ne), setIntegral_const,
      smul_sub, smul_smul, hmul, one_smul]
  have hle : ‖∫ β in S n, (g β - g t) ∂P.ν‖ ≤ ε / 2 * P.ν.real (S n) :=
    norm_setIntegral_le_of_norm_le_const (hS_fin n) fun β hβ ↦ by
      have h_dist : dist (g β) (g t) < ε / 2 := hN n hn.le hβ
      rw [← dist_eq_norm]
      exact h_dist.le
  calc dist (c • ∫ β in S n, g β ∂P.ν) (g t) = c * ‖∫ β in S n, (g β - g t) ∂P.ν‖ := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
    _ ≤ c * (ε / 2 * P.ν.real (S n)) := mul_le_mul_of_nonneg_left hle measureReal_nonneg
    _ = ε / 2 := by rw [mul_left_comm, hmul, mul_one]
    _ < ε := half_lt_self hε

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- Fourier inversion with the frequencies cut to `u b ∈ O`: the cut integral is the measure of
these frequencies times the integral of `g` over `t + uO`. -/
private theorem setIntegral_integral_ψ_smul (hψ : ∀ x, P.ψ (x + star x) = 1) {u : Aˣ}
    (hu : IsSelfAdjoint (u : A)) {g : skewAdjoint A → E} (hgi : Integrable g P.ν)
    (t : skewAdjoint A) :
    ∫ b in {b : skewAdjoint A | (u : A) * b ∈ O},
        ∫ β, (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) • g β ∂P.ν ∂P.ν =
      P.ν.real {b : skewAdjoint A | (u : A) * b ∈ O} •
        ∫ β in {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O}, g β ∂P.ν := by
  set M := {b : skewAdjoint A | (u : A) * b ∈ O}
  have hM : IsFiniteMeasure (P.ν.restrict M) :=
    isFiniteMeasure_restrict.2 (h.ν_setOf_mul_mem_ne hu).2
  have hcont : Continuous fun p : skewAdjoint A × skewAdjoint A ↦
      (P.ψ (P.τ * p.1 * (↑P.δ⁻¹ * ↑(p.2 - t))) : ℂ) :=
    continuous_subtypeVal.comp (P.continuous_ψ.comp (by fun_prop))
  have hint : Integrable (Function.uncurry fun b β : skewAdjoint A ↦
      (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) • g β) ((P.ν.restrict M).prod P.ν) :=
    (hgi.comp_snd (P.ν.restrict M)).mono
      (hcont.aestronglyMeasurable.smul (hgi.comp_snd (P.ν.restrict M)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by simp [Function.uncurry, norm_smul])
  have hmeas : MeasurableSet {β : skewAdjoint A | (↑u⁻¹ : A) * ↑(β - t) ∈ O} :=
    (h.isOpen.preimage (by fun_prop :
      Continuous fun β : skewAdjoint A ↦ (↑u⁻¹ : A) * ↑(β - t))).measurableSet
  rw [integral_integral_swap hint, ← integral_smul, ← integral_indicator hmeas]
  refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
  dsimp only
  rw [integral_smul_const, h.setIntegral_ψ hψ hu (β - t)]
  by_cases hβ : (↑u⁻¹ : A) * ↑(β - t) ∈ O
  · rw [indicator_of_mem (by exact hβ), indicator_of_mem (by exact hβ), Complex.coe_smul]
  · rw [indicator_of_notMem (by exact hβ), indicator_of_notMem (by exact hβ), zero_smul]

/-- **Fourier inversion on the skew elements of a finite place.** Let `ψ` be trivial on the traces
`x + star x`. Let `g` be integrable on the skew elements and continuous at `t`. If the transform
`b ↦ ∫ ψ(τ b δ⁻¹(β - t)) g(β) dν(β)` is integrable, its integral is `g(t)`. -/
theorem integral_integral_ψ_smul (hψ : ∀ x, P.ψ (x + star x) = 1) {g : skewAdjoint A → E}
    (hgi : Integrable g P.ν) {t : skewAdjoint A} (hg : ContinuousAt g t)
    (hint : Integrable (fun b : skewAdjoint A ↦
      ∫ β, (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) • g β ∂P.ν) P.ν) :
    ∫ b : skewAdjoint A, ∫ β, (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) • g β ∂P.ν ∂P.ν = g t := by
  have := P.isAddHaarMeasure_volume
  -- Self-adjoint units `uₙ = vₙ star vₙ` that tend to `0`.
  obtain ⟨v, hv⟩ := P.exists_seq_units_tendsto_zero
  let u (n : ℕ) : Aˣ := v n * star (v n)
  have hu (n : ℕ) : IsSelfAdjoint (u n : A) := by simp [u, IsSelfAdjoint.mul_star_self]
  have hu0 : Tendsto (fun n ↦ (u n : A)) atTop (𝓝 0) := by
    simpa [u] using hv.mul ((continuous_star.tendsto (0 : A)).comp hv)
  have hcover : AECover P.ν atTop fun n ↦ {b : skewAdjoint A | (u n : A) * b ∈ O} := by
    refine ⟨ae_of_all _ fun b ↦ ?_, fun n ↦ h.measurableSet_setOf_mul_mem _⟩
    have hb : Tendsto (fun n ↦ (u n : A) * b) atTop (𝓝 0) := by
      simpa using hu0.mul_const (b : A)
    exact hb.eventually (h.isOpen.mem_nhds O.zero_mem)
  refine tendsto_nhds_unique (hcover.integral_tendsto_of_countably_generated hint) ?_
  simp only [h.setIntegral_integral_ψ_smul hψ (hu _) hgi t]
  exact h.tendsto_smul_setIntegral hgi hg hu hu0

end IsFinitePlace

/-! ### Fibre integrals as local densities -/

namespace IsDisintegration

variable {O : Subring A} {ι : Type*} [Fintype ι] {J : Matrix ι ι A} {μ : Measure (ι → A)}
  {l : skewAdjoint A → Measure (ι → A)}

omit [T2Space A] in
/-- The integral of `f` against the character `x ↦ ψ(τ b (x*Jx - δ⁻¹t))` is the Fourier transform at
`b`, twisted by `t`, of the function `β ↦ ∫ f dl_β` on the skew elements. -/
theorem integral_mul_ψ (hl : P.IsDisintegration J μ l) (hJ : J.IsHermitian)
    (f : C_c(ι → A, ℝ≥0)) (b : A) (t : skewAdjoint A) :
    ∫ x, ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) ∂μ =
      ∫ β, (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) • ((∫⁻ x, f x ∂l β).toReal : ℂ) ∂P.ν := by
  have hφ : Continuous fun β : skewAdjoint A ↦ (P.ψ (P.τ * b * (↑P.δ⁻¹ * ↑(β - t))) : ℂ) :=
    continuous_subtypeVal.comp (P.continuous_ψ.comp (by fun_prop))
  have h := hl.integral_smul_comp_quadricIndex f hφ.stronglyMeasurable
  simp only [Complex.real_smul] at h
  simp only [smul_eq_mul, mul_comm (P.ψ _ : ℂ)]
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- For hermitian `J` the value `x*Jx` is `δ⁻¹` times its index in the skew elements.
  have hx : IsSelfAdjoint (star x ⬝ᵥ J *ᵥ x) := hJ.star_dotProduct_mulVec_comm x x
  have hval : ↑P.δ⁻¹ * ((P.quadricIndex (star x ⬝ᵥ J *ᵥ x) - t : skewAdjoint A) : A) =
      star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t := by
    rw [AddSubgroupClass.coe_sub, P.coe_quadricIndex_of_isSelfAdjoint hx, mul_sub,
      Units.inv_mul_cancel_left]
  simp only [hval]

variable [IsFiniteMeasureOnCompacts μ]

/-- **The fibre integral as a local density.** At a finite place, let `(l_β)` disintegrate `μ` along
`x ↦ x*Jx` for a hermitian `J`, let `ψ` be trivial on the traces `x + star x`, and let `f ≥ 0` be
continuous with compact support. If `b ↦ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x)` is integrable over the
skew elements, its integral is `∫ f dl_t`. -/
theorem integral_integral_mul_ψ (hl : P.IsDisintegration J μ l) (h : P.IsFinitePlace O)
    (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian) (f : C_c(ι → A, ℝ≥0))
    (t : skewAdjoint A)
    (hint : Integrable (fun b : skewAdjoint A ↦
      ∫ x, ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) ∂μ) P.ν) :
    ∫ b : skewAdjoint A, ∫ x,
      ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) ∂μ ∂P.ν =
        ((∫⁻ x, f x ∂l t).toReal : ℂ) := by
  simp only [hl.integral_mul_ψ hJ f] at hint ⊢
  refine h.integral_integral_ψ_smul hψ (hl.integrable_toReal_lintegral f).ofReal ?_ hint
  have h_toReal : ContinuousAt (fun β ↦ (∫⁻ x, f x ∂l β).toReal) t :=
    (ENNReal.tendsto_toReal (hl.lintegral_lt_top f t).ne).comp
      (hl.continuous_lintegral f).continuousAt
  exact Complex.continuous_ofReal.continuousAt.comp h_toReal

/-- **The local density is at most the fibre integral.** In the situation of
`integral_integral_mul_ψ`, without assuming the outer integrand integrable, the absolute value of
`∫ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x) dν(b)` is at most `∫ f dl_t`. If the outer integrand is not
integrable, the left side is `0`, by the convention for integrals. -/
theorem enorm_integral_integral_mul_ψ_le (hl : P.IsDisintegration J μ l) (h : P.IsFinitePlace O)
    (hψ : ∀ x, P.ψ (x + star x) = 1) (hJ : J.IsHermitian) (f : C_c(ι → A, ℝ≥0))
    (t : skewAdjoint A) :
    ‖∫ b : skewAdjoint A, ∫ x,
      ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) ∂μ ∂P.ν‖ₑ ≤
        ∫⁻ x, f x ∂l t := by
  by_cases hint : Integrable (fun b : skewAdjoint A ↦
      ∫ x, ((f x : ℝ) : ℂ) * P.ψ (P.τ * b * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * t)) ∂μ) P.ν
  · rw [hl.integral_integral_mul_ψ h hψ hJ f t hint, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_undef hint, eNorm_zero]
    exact zero_le

end IsDisintegration

end TauCeti.HermitianPlace
