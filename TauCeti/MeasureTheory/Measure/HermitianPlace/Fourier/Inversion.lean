/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Finite
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# Fibre integrals of a hermitian form by Fourier inversion

Let `A` be a place (`TauCeti.HermitianPlace`) and let the measures `l_β` on `A^ι`, indexed by the
skew elements `β`, disintegrate a measure `μ` along the form `x ↦ x*Jx`
(`TauCeti.HermitianPlace.IsDisintegration`), so that `l_β` lives on the quadric `x*Jx = δ⁻¹β`. Let
`J` be hermitian and `μ` finite on compact sets. For a continuous `f ≥ 0` with compact support, this
file recovers the fibre integral `∫ f dl_t` from the integrals of `f` against the characters
`x ↦ ψ(τ b (x*Jx - δ⁻¹t))`, for `b` skew.

The function `β ↦ ∫ f dl_β` is the density with respect to `ν` of the image of `f μ` under the
form, read in the skew elements (`TauCeti.HermitianPlace.IsDisintegration.map_withDensity`). So the
integral of `f` against the character of frequency `b` is the Fourier transform of this density at
`b`, twisted by `t`. At a finite place with integers `O`
(`TauCeti.HermitianPlace.IsFinitePlace`), if `ψ` is trivial on the traces `x + star x`, Fourier
inversion holds on the skew elements: if `g` is integrable, continuous at `t`, and has an integrable
transform, the integral of the transform
twisted by `t` is `g(t)` (`TauCeti.HermitianPlace.IsFinitePlace.integral_integral_ψ_smul`). To prove
it, cut the frequencies to `u b ∈ O` for a self-adjoint unit `u`. By orthogonality of characters the
cut integral is the mean of `g` over `t + uO`, and it tends to `g(t)` as `u` tends to `0`.

Together these give the local density of `f` at `δ⁻¹t`
(`TauCeti.HermitianPlace.IsDisintegration.integral_integral_mul_ψ`):
`∫ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x) dν(b) = ∫ f dl_t`
if `A` is a finite place, `ψ` is trivial on the traces, `J` is hermitian, `μ` is finite on compact
sets and the outer integrand is integrable.

## Main results

* `TauCeti.HermitianPlace.IsFinitePlace.integral_integral_ψ_smul`: Fourier inversion on the skew
  elements at a finite place.
* `TauCeti.HermitianPlace.IsDisintegration.integral_integral_mul_ψ` and
  `TauCeti.HermitianPlace.IsDisintegration.enorm_integral_integral_mul_ψ_le`: the fibre integral as
  a local density, and the inequality that holds without integrability.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965):
  local densities as fibre measures and as integrals of Fourier transforms.

## Attribution

The results follow `New.Floors.IntegralPlace.setIntegral_eq_slab`,
`New.Floors.IntegralPlace.tendsto_average_skew`,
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

/-! ### Fourier inversion on the skew elements of a finite place -/

namespace IsFinitePlace

variable {O : Subring A} (h : P.IsFinitePlace O)
include h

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
    have hbM : b ∈ M := by simpa [M] using hb
    have hbχ : χ b ≠ 1 := by simpa [χ, mul_assoc] using hb'
    have hM : (M : Set (skewAdjoint A)) = {b : skewAdjoint A | (u : A) * b ∈ O} :=
      Set.ext fun _ ↦ by simp [M]
    have h0 := χ.setIntegral_vadd_addSubgroup_eq_zero P.ν M 0 hbM hbχ
    rw [zero_vadd, hM] at h0
    simpa [χ, mul_assoc] using h0

/-- The means of a measurable function `g`, continuous at `t`, over the sets `t + uₙO` of skew
elements tend to `g(t)` when the self-adjoint units `uₙ` tend to `0`. The measure of the skew `b`
with `uₙ b ∈ O` is the inverse of the measure of `t + uₙO`. -/
private theorem tendsto_smul_setIntegral [NormedSpace ℝ E] [CompleteSpace E]
    {g : skewAdjoint A → E} (hgm : AEStronglyMeasurable g P.ν) {t : skewAdjoint A}
    (hg : ContinuousAt g t) {u : ℕ → Aˣ} (hu : ∀ n, IsSelfAdjoint (u n : A))
    (hu0 : Tendsto (fun n ↦ (u n : A)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.ν.real {b : skewAdjoint A | (u n : A) * b ∈ O} •
      ∫ β in {β : skewAdjoint A | (↑(u n)⁻¹ : A) * ↑(β - t) ∈ O}, g β ∂P.ν) atTop (𝓝 (g t)) := by
  let S (n : ℕ) : Set (skewAdjoint A) := {β | (↑(u n)⁻¹ : A) * ↑(β - t) ∈ O}
  have hS (n : ℕ) : (P.ν.real (S n))⁻¹ = P.ν.real {b : skewAdjoint A | (u n : A) * b ∈ O} := by
    rw [Measure.real, Measure.real, h.ν_setOf_inv_mul_sub_mem (hu n) t, ENNReal.toReal_inv, inv_inv]
  have hS0 (n : ℕ) : P.ν.real (S n) ≠ 0 := by
    refine inv_eq_zero.not.1 ?_
    rw [hS]
    exact ENNReal.toReal_ne_zero.2
      ⟨h.ν_setOf_mul_mem_ne_zero (hu n), h.ν_setOf_mul_mem_ne_top (hu n)⟩
  -- The sets `t + uₙO` shrink to `t`, as `O` is compact.
  have hsmall : Tendsto S atTop (𝓝 t).smallSets := by
    refine tendsto_smallSets_iff.2 fun W hW ↦ ?_
    rw [(IsInducing.subtypeVal.comp (Homeomorph.subRight t).isInducing).nhds_eq_comap t] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    have hV0 : V ∈ 𝓝 (0 : A) := by simpa using hV
    have hO : ∀ᶠ a in 𝓝 (0 : A), ∀ r ∈ (O : Set A), a * r ∈ V :=
      h.isCompact.eventually_forall_of_forall_eventually fun r _ ↦
        (continuous_mul.tendsto' ((0 : A), r) 0 (zero_mul r)).eventually hV0
    filter_upwards [hu0.eventually hO] with n hn β hβ
    refine hVW ?_
    simpa [Homeomorph.subRight_apply, Units.mul_inv_cancel_left] using hn _ hβ
  -- The integral of `g` over `t + uₙO` is `g(t)` times the measure of this set, up to a smaller
  -- term.
  have hlim := (hg.integral_sub_linear_isLittleO_ae hgm.stronglyMeasurableAtFilter
    hsmall).tendsto_inv_smul_nhds_zero.add_const (g t)
  rw [zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [smul_sub, inv_smul_smul₀ (hS0 n), sub_add_cancel, hS]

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
    isFiniteMeasure_restrict.2 (h.ν_setOf_mul_mem_ne_top hu)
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
  exact h.tendsto_smul_setIntegral hgi.aestronglyMeasurable hg hu hu0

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

/-- **The fibre integral as a local density.** At a finite place, let `μ` be finite on compact sets
and let `(l_β)` disintegrate `μ` along `x ↦ x*Jx` for a hermitian `J`. Let `ψ` be trivial on the
traces `x + star x`, and let `f ≥ 0` be continuous with compact support. If
`b ↦ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x)` is integrable over the skew elements, its integral is
`∫ f dl_t`. -/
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
`integral_integral_mul_ψ`, so with `μ` finite on compact sets, but without assuming the outer
integrand integrable, the absolute value of `∫ ∫ f(x) ψ(τ b (x*Jx - δ⁻¹t)) dμ(x) dν(b)` is at most
`∫ f dl_t`. If the outer integrand is not integrable, the left side is `0`, by the convention for
integrals. -/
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
