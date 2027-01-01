/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Operator.Compact
import TauCeti.MeasureTheory.Group.Integral

/-!
# The Rellich theorem for Bessel-potential spaces

Let `E` be a finite-dimensional real inner product space and `F` a finite-dimensional complex
inner product space. For a scalar Schwartz function `φ` and real orders `r < s`, multiplication by
`φ` followed by the inclusion `H^s ⊆ H^r` is a **compact operator**
`H^s(E, F) → H^r(E, F)` between Mathlib's Bessel-potential spaces
(`BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`). This is the Rellich
theorem for a common compact support: if the elements of a bounded subset of `H^s` all satisfy
`φ u = u`, for instance because they are supported in a compact set on a neighbourhood of which
`φ = 1`, the subset has compact closure in `H^r`
(`BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq`).

Without such a localization the inclusion `H^{s,p} ⊆ H^{r,p}` on a nonzero space `E`, with values in
a nonzero complex Banach space, is not compact, for any `r ≤ s` and `1 ≤ p ≤ ∞`
(`BesselPotentialSpace.not_isCompactOperator_inclusion`). The translates
`u (· - k v)`, `k ∈ ℕ`, of a fixed nonzero Schwartz function all have the same `H^{s,p}` and
`H^{r,p}` norms, but they tend to `0` as tempered distributions, so no subsequence converges in
`H^{r,p}`. The same argument shows that, on a nonzero `E`, a bounded operator from `H^{s,p}` to
`H^{r,q}` that extends a nonzero continuous operator of Schwartz spaces commuting with translations
is not compact, whatever the orders and exponents
(`BesselPotentialSpace.not_isCompactOperator_of_comp_eq`): for instance, convolutions with nonzero
Schwartz kernels are never compact on the whole space. That Schwartz functions go to Schwartz
functions cannot be omitted: the operator from `L¹` to `L^∞` which sends `f` to the constant `∫ f`
commutes with translations, is nonzero and has rank one, so it is compact.

Combined with Ehrling's lemma, Rellich's theorem gives **Ehrling's inequality for a common compact
support**: for `t ≤ r < s` and every `ε > 0` there is `C` with

`‖φ u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖φ u‖_{H^t}`

for all `u ∈ H^s` (`BesselPotentialSpace.exists_norm_inclusion_smulLeftCLM_le`), so that
`‖u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖u‖_{H^t}` whenever `φ u = u`
(`BesselPotentialSpace.exists_norm_inclusion_le_of_smulLeftCLM_eq`). An intermediate Sobolev norm
of functions supported in a fixed compact set is controlled by an arbitrarily small multiple of a
stronger norm and a multiple of an arbitrarily weak one.

## The Fourier argument

Write `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`. The isometries `u ↦ 𝓕 (J^t u)` identify `H^t` with `L²`,
and in these coordinates the operator `u ↦ φ u` from `H^s` to `H^r` becomes the integral operator
with the scalar kernel

`k(ξ, η) = ⟨ξ⟩ ^ r 𝓕 φ (ξ - η) ⟨η⟩ ^ (-s)`,

since `𝓕 (φ u) = 𝓕 φ ⋆ 𝓕 u`. This identity is checked on Schwartz functions, which are dense in
`H^s`. Peetre's inequality bounds `⟨ξ⟩ ^ r ⟨η⟩ ^ (-s)` both by
`2 ^ (|s| / 2) ⟨ξ - η⟩ ^ |s| ⟨ξ⟩ ^ (r - s)` and by `2 ^ (|r| / 2) ⟨ξ - η⟩ ^ |r| ⟨η⟩ ^ (r - s)`. As
`r < s`, outside the square `‖ξ‖, ‖η‖ ≤ R` the kernel is therefore at most
`(1 + R ^ 2) ^ ((r - s) / 2)` times an integrable function of `ξ - η`, so by Schur's test the
corresponding part of the operator has norm tending to `0` as `R → ∞`. On the square the kernel
is continuous, so its integral operator is compact
(`TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn`). A norm limit of compact operators
is compact.

## Main results

* `BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`: `u ↦ φ u` is compact from
  `H^s` to `H^r` for `r < s`.
* `BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq`: a bounded subset of
  `H^s` on which multiplication by `φ` is the identity has compact closure in `H^r`.
* `BesselPotentialSpace.isCompactOperator_piLp_of_smulLeftCLM_eq`: the same in finite Hilbert sums
  `⨁ₖ H^s ⊆ ⨁ₖ H^r`, for maps between subspaces whose components are fixed by `φ`.
* `BesselPotentialSpace.isCompactOperator_rangeClosureMap_piMap_inclusion`: the componentwise
  inclusion between the closures of the ranges of linear maps into `⨁ₖ H^s` and `⨁ₖ H^r` is
  compact when multiplication by `φ` fixes the components of the values.
* `BesselPotentialSpace.not_isCompactOperator_of_comp_eq`: on a nonzero space `E`, an operator
  `H^{s,p} → H^{r,q}` extending a nonzero translation-invariant operator of Schwartz spaces is not
  compact.
* `BesselPotentialSpace.not_isCompactOperator_inclusion`: on a nonzero space `E` and with nonzero
  values, the inclusion `H^{s,p} ⊆ H^{r,p}` is not compact.
* `BesselPotentialSpace.exists_norm_inclusion_smulLeftCLM_le`,
  `BesselPotentialSpace.exists_norm_inclusion_le_of_smulLeftCLM_eq`: Ehrling's inequality for a
  common compact support.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (Rellich's theorem for Sobolev spaces with a common compact support).
* G. Ehrling, *On a type of eigenvalue problem for certain elliptic differential operators*,
  Math. Scand. **2** (1954), 267–285.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace BesselPotentialSpace

/-- The scalar Fourier-side kernel `⟨ξ⟩ ^ r 𝓕 φ (ξ - η) ⟨η⟩ ^ (-s)` of `u ↦ φ u` from `H^s` to
`H^r`, as a multiple of the identity of `F`. -/
private def rellichKernel (φ : 𝓢(E, ℂ)) (r s : ℝ) (ξ η : E) : F →L[ℂ] F :=
  ((((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * 𝓕 φ (ξ - η)) •
    ContinuousLinearMap.id ℂ F

/-- The integrable function of `ξ - η` dominating the kernel. -/
private def rellichBound (φ : 𝓢(E, ℂ)) (r s : ℝ) (ζ : E) : ℝ :=
  2 ^ (|s| / 2) * ((1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 φ ζ‖) +
    2 ^ (|r| / 2) * ((1 + ‖ζ‖ ^ 2) ^ (|r| / 2) * ‖𝓕 φ ζ‖)

variable {φ : 𝓢(E, ℂ)} {r s : ℝ}

private theorem rellichBound_nonneg (ζ : E) : 0 ≤ rellichBound φ r s ζ := by
  unfold rellichBound
  positivity

private theorem integrable_rellichBound : Integrable (rellichBound φ r s) (volume : Measure E) :=
  (((𝓕 φ).integrable_one_add_norm_sq_rpow_mul_norm (|s| / 2)).const_mul _).add
    (((𝓕 φ).integrable_one_add_norm_sq_rpow_mul_norm (|r| / 2)).const_mul _)

omit [CompleteSpace F] in
private theorem continuous_rellichKernel :
    Continuous (uncurry (rellichKernel (F := F) φ r s)) := by
  have hc : Continuous fun p : E × E ↦
      (((1 + ‖p.1‖ ^ 2) ^ (r / 2) * (1 + ‖p.2‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * 𝓕 φ (p.1 - p.2) :=
    (Complex.continuous_ofReal.comp (((continuous_const.add (continuous_fst.norm.pow 2)).rpow_const
      fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
      ((continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
      fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'))).mul
      ((𝓕 φ).continuous.comp (continuous_fst.sub continuous_snd))
  -- `uncurry (rellichKernel φ r s)` is by definition the product of this coefficient and `id`.
  exact hc.smul (continuous_const (y := ContinuousLinearMap.id ℂ F))

omit [CompleteSpace F] in
/-- For `r ≤ s` and `R ≥ 0`, the kernel is dominated by `(1 + R ^ 2) ^ ((r - s) / 2)` times the
integrable function `rellichBound` of `ξ - η` as soon as `‖ξ‖ ≥ R` or `‖η‖ ≥ R`. -/
private theorem norm_rellichKernel_le_of_le (h : r ≤ s) {R : ℝ} (hR : 0 ≤ R) {ξ η : E}
    (hξη : R ≤ ‖ξ‖ ∨ R ≤ ‖η‖) :
    ‖rellichKernel (F := F) φ r s ξ η‖ ≤
      (1 + R ^ 2) ^ ((r - s) / 2) * rellichBound φ r s (ξ - η) := by
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖η‖ ^ 2) ^ (-s / 2) := by positivity
  rw [rellichKernel]
  refine (norm_smul_le _ (ContinuousLinearMap.id ℂ F)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have h₁ := norm_nonneg (𝓕 φ (ξ - η))
  unfold rellichBound
  rcases hξη with hξ | hη
  · calc _ ≤ 2 ^ (|s| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|s| / 2) * (1 + R ^ 2) ^ ((r - s) / 2) *
          ‖𝓕 φ (ξ - η)‖ := by
          refine mul_le_mul_of_nonneg_right
            ((TauCeti.one_add_norm_sq_rpow_mul_rpow_le_mul_sub_left r s ξ η).trans ?_) h₁
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by gcongr) (by linarith)) (by positivity)
      _ ≤ _ := by
          rw [mul_add]
          refine le_add_of_le_of_nonneg (le_of_eq (by ring)) ?_
          positivity
  · calc _ ≤ 2 ^ (|r| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2) * (1 + R ^ 2) ^ ((r - s) / 2) *
          ‖𝓕 φ (ξ - η)‖ := by
          refine mul_le_mul_of_nonneg_right
            ((TauCeti.one_add_norm_sq_rpow_mul_rpow_le_mul_sub_right r s ξ η).trans ?_) h₁
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
            (by gcongr) (by linarith)) (by positivity)
      _ ≤ _ := by
          rw [mul_add]
          refine le_add_of_nonneg_of_le ?_ (le_of_eq (by ring))
          positivity

omit [CompleteSpace F] in
/-- For `r ≤ s`, the kernel is dominated by the integrable function `rellichBound` of `ξ - η`. -/
private theorem norm_rellichKernel_le (h : r ≤ s) (ξ η : E) :
    ‖rellichKernel (F := F) φ r s ξ η‖ ≤ rellichBound φ r s (ξ - η) := by
  simpa using norm_rellichKernel_le_of_le (F := F) (φ := φ) h le_rfl (Or.inl (norm_nonneg ξ))

omit [CompleteSpace F] in
/-- Row and column bounds for a kernel dominated by `c` times a function of `ξ - η`. -/
private theorem lintegral_enorm_le_of_norm_le_sub {L : E → E → F →L[ℂ] F} {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ ξ η, ‖L ξ η‖ ≤ c * rellichBound φ r s (ξ - η)) :
    (∀ ξ, ∫⁻ η, ‖L ξ η‖ₑ ≤ (((c * ∫ ζ, rellichBound φ r s ζ).toNNReal : ℝ≥0) : ℝ≥0∞)) ∧
      ∀ η, ∫⁻ ξ, ‖L ξ η‖ₑ ≤ (((c * ∫ ζ, rellichBound φ r s ζ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have hk : Integrable fun ζ ↦ c * rellichBound φ r s ζ := integrable_rellichBound.const_mul c
  have hk0 : 0 ≤ᵐ[volume] fun ζ ↦ c * rellichBound φ r s ζ :=
    .of_forall fun ζ ↦ mul_nonneg hc (rellichBound_nonneg ζ)
  have hle (ξ η : E) : ‖L ξ η‖ₑ ≤ ENNReal.ofReal (c * rellichBound φ r s (ξ - η)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hL ξ η)
  rw [← ENNReal.ofReal.eq_def, ← integral_const_mul]
  exact ⟨fun ξ ↦ (lintegral_mono (hle ξ)).trans
      (TauCeti.lintegral_ofReal_sub_left_eq_ofReal_integral hk hk0 ξ).le,
    fun η ↦ (lintegral_mono (hle · η)).trans
      (TauCeti.lintegral_ofReal_sub_right_eq_ofReal_integral hk hk0 η).le⟩

/-- The integral operator on `L²` with the kernel `rellichKernel`. -/
private def rellichOperator (φ : 𝓢(E, ℂ)) (h : r ≤ s) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  TauCeti.integralOperatorLp (rellichKernel φ r s) 2
    continuous_rellichKernel.aestronglyMeasurable
    (.of_forall (lintegral_enorm_le_of_norm_le_sub zero_le_one
      fun ξ η ↦ by simpa using norm_rellichKernel_le h ξ η).1)
    (.of_forall (lintegral_enorm_le_of_norm_le_sub zero_le_one
      fun ξ η ↦ by simpa using norm_rellichKernel_le h ξ η).2)

/-- For `r < s` and finite-dimensional `F`, the integral operator with the kernel
`⟨ξ⟩ ^ r 𝓕 φ (ξ - η) ⟨η⟩ ^ (-s)` is compact on `L²`: it is the norm limit of its truncations to
the squares `‖ξ‖, ‖η‖ ≤ R`, whose kernels are continuous on compact sets. -/
private theorem isCompactOperator_rellichOperator [FiniteDimensional ℂ F] (h : r < s) :
    IsCompactOperator (rellichOperator (F := F) φ h.le) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2
    fun ε hε ↦ ?_)
  set C := ∫ ζ, rellichBound φ r s ζ
  -- Choose `R` with `(1 + R ^ 2) ^ ((r - s) / 2) * C < ε`.
  have hρ : Tendsto (fun R : ℝ ↦ (1 + R ^ 2) ^ ((r - s) / 2) * C) atTop (𝓝 (0 * C)) := by
    refine Tendsto.mul_const C ?_
    have := (tendsto_rpow_neg_atTop (y := (s - r) / 2) (by linarith)).comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero))
    refine this.congr fun R ↦ ?_
    simp only [comp_apply]
    congr 1
    ring
  rw [zero_mul] at hρ
  obtain ⟨R, hRε, hR⟩ := ((hρ.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 0)).exists
  set B : Set (E × E) := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  have hBm : MeasurableSet B :=
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  -- The kernel truncated to the square `B` and the remaining part.
  set Kin : E → E → F →L[ℂ] F := fun ξ η ↦ B.indicator (uncurry (rellichKernel φ r s)) (ξ, η)
  have hKin_meas : AEStronglyMeasurable (uncurry Kin) (volume.prod volume) :=
    continuous_rellichKernel.aestronglyMeasurable.indicator hBm
  have hKin_le (ξ η : E) : ‖Kin ξ η‖ ≤ 1 * rellichBound φ r s (ξ - η) := by
    simp only [Kin, one_mul]
    by_cases hB : (ξ, η) ∈ B
    · rw [indicator_of_mem hB]
      exact norm_rellichKernel_le h.le ξ η
    · rw [indicator_of_notMem hB, norm_zero]
      exact rellichBound_nonneg _
  have hKout_le (ξ η : E) : ‖rellichKernel φ r s ξ η - Kin ξ η‖ ≤
      (1 + R ^ 2) ^ ((r - s) / 2) * rellichBound φ r s (ξ - η) := by
    simp only [Kin]
    by_cases hB : (ξ, η) ∈ B
    · rw [indicator_of_mem hB, uncurry_apply_pair, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (rellichBound_nonneg _)
    · rw [indicator_of_notMem hB, sub_zero]
      refine norm_rellichKernel_le_of_le h.le hR ?_
      simp only [B, Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or,
        not_le] at hB
      exact hB.imp le_of_lt le_of_lt
  have hKin_bd := lintegral_enorm_le_of_norm_le_sub zero_le_one hKin_le
  have hKout_bd := lintegral_enorm_le_of_norm_le_sub (by positivity) hKout_le
  refine ⟨TauCeti.integralOperatorLp Kin 2 hKin_meas (.of_forall hKin_bd.1)
    (.of_forall hKin_bd.2), ?_, ?_⟩
  · -- The truncated kernel is continuous on the compact square and vanishes outside it.
    refine TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn
      (isCompact_closedBall 0 R) (isCompact_closedBall 0 R) ?_ fun ξ η hB ↦ ?_
    · exact continuous_rellichKernel.continuousOn.congr fun z hz ↦ indicator_of_mem hz _
    · exact indicator_of_notMem hB _
  · -- Schur's test bounds the remaining part by `(1 + R ^ 2) ^ ((r - s) / 2) * C < ε`.
    rw [dist_eq_norm, rellichOperator, TauCeti.integralOperatorLp_sub
      (hK := continuous_rellichKernel.aestronglyMeasurable.sub hKin_meas)
      (hA := .of_forall hKout_bd.1) (hB := .of_forall hKout_bd.2)]
    refine TauCeti.norm_integralOperatorLp_le_max.trans_lt ?_
    rw [max_self, Real.coe_toNNReal _ (mul_nonneg (by positivity)
      (integral_nonneg rellichBound_nonneg))]
    exact hRε

/-- The isometry `u ↦ 𝓕 (J^t u)` from `H^t` onto `L²`, the weighted Fourier transform. -/
private def fourierWeighted (t : ℝ) : H^{t}(E, F) ≃L[ℂ] Lp F 2 (volume : Measure E) :=
  (toLpₗᵢ E F t 2).toContinuousLinearEquiv.trans (Lp.fourierTransformₗᵢ E F).toContinuousLinearEquiv

private theorem fourierWeighted_apply (t : ℝ) (u : H^{t}(E, F)) :
    fourierWeighted t u = 𝓕 u.toLp := by
  rw [fourierWeighted, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, toLpₗᵢ_apply]
  -- The Fourier transform on `L²` is by definition `Lp.fourierTransformₗᵢ`.
  rfl

/-- On a Schwartz function `u`, the weighted Fourier transform is the function `⟨ξ⟩ ^ t 𝓕 u`. -/
private theorem fourierWeighted_toBesselPotentialSpaceCLM (t : ℝ) (u : 𝓢(E, F)) :
    fourierWeighted t (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) • 𝓕 u ξ := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have h : fourierWeighted t (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =
      (SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ))
        (𝓕 u)).toLp 2 := by
    rw [fourierWeighted_apply, SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM]
  rw [h]
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM F
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) (𝓕 u)) two_ne_zero volume] with ξ hξ
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw]

/-- In weighted Fourier coordinates, `u ↦ φ u` from `H^s` to `H^r` is the integral operator with
the kernel `⟨ξ⟩ ^ r 𝓕 φ (ξ - η) ⟨η⟩ ^ (-s)`: `𝓕 (φ u) = 𝓕 φ ⋆ 𝓕 u`. -/
private theorem fourierWeighted_comp_eq (φ : 𝓢(E, ℂ)) (h : r ≤ s) :
    (fourierWeighted (E := E) (F := F) r : H^{r}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)) ∘L
        (inclusion h ∘L smulLeftCLM s φ) =
      rellichOperator φ h ∘L
        (fourierWeighted (E := E) (F := F) s : H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)) := by
  refine continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  -- On a Schwartz function `u`, `φ u` is the Schwartz function `φ • u`.
  have hφu : inclusion h (smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (SchwartzMap.smulLeftCLM F (φ : E → ℂ) u) :=
    ext (by simp [smulLeftCLM_toTemperedDistributionCLM_eq])
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hφu]
  refine (TauCeti.integralOperatorLp_eq_iff.2 ?_).symm
  filter_upwards [fourierWeighted_toBesselPotentialSpaceCLM r (SchwartzMap.smulLeftCLM F
    (φ : E → ℂ) u)] with ξ hξ
  rw [hξ, SchwartzMap.fourier_smulLeftCLM_apply, ← integral_sub_left_eq_self
    (fun t ↦ 𝓕 φ t • 𝓕 u (ξ - t)) volume ξ, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [fourierWeighted_toBesselPotentialSpaceCLM s u] with η hη
  -- The weights `⟨η⟩ ^ (-s)` and `⟨η⟩ ^ s` cancel.
  have hcancel : (((1 + ‖η‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, TauCeti.one_add_norm_sq_rpow_neg_mul_rpow, Complex.ofReal_one]
  rw [hη, rellichKernel, sub_sub_cancel, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * 𝓕 φ (ξ - η) * hcancel

/-- **Rellich's theorem for Bessel-potential spaces.** For a finite-dimensional complex inner
product space `F`, a scalar Schwartz function `φ` and real orders `r < s`, the operator
`u ↦ φ u` from `H^s(E, F)` to `H^r(E, F)` is compact. -/
theorem isCompactOperator_inclusion_comp_smulLeftCLM [FiniteDimensional ℂ F] (φ : 𝓢(E, ℂ))
    (h : r < s) :
    IsCompactOperator (inclusion h.le ∘L smulLeftCLM s φ : H^{s}(E, F) →L[ℂ] H^{r}(E, F)) := by
  have heq : (inclusion h.le ∘L smulLeftCLM s φ : H^{s}(E, F) →L[ℂ] H^{r}(E, F)) =
      ((fourierWeighted (E := E) (F := F) r).symm :
          Lp F 2 (volume : Measure E) →L[ℂ] H^{r}(E, F)) ∘L rellichOperator φ h.le ∘L
        (fourierWeighted (E := E) (F := F) s : H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)) := by
    rw [← fourierWeighted_comp_eq φ h.le, ← ContinuousLinearMap.comp_assoc]
    ext u
    simp
  rw [heq]
  exact ((isCompactOperator_rellichOperator (F := F) (φ := φ) h).comp_clm
    (fourierWeighted (E := E) (F := F) s : H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))).clm_comp
    ((fourierWeighted (E := E) (F := F) r).symm : Lp F 2 (volume : Measure E) →L[ℂ] H^{r}(E, F))

/-- **Rellich's theorem for a common compact support.** For a finite-dimensional complex inner
product space `F`, a scalar Schwartz function `φ` and real orders `r < s`, a bounded subset `S` of
`H^s(E, F)` on which multiplication by `φ` is the identity has compact closure in `H^r(E, F)`.
For instance, `φ u = u` when `u` is supported in a compact set on a neighbourhood of which
`φ = 1`. -/
theorem isCompact_closure_image_inclusion_of_smulLeftCLM_eq [FiniteDimensional ℂ F]
    {φ : 𝓢(E, ℂ)} (h : r < s) {S : Set H^{s}(E, F)} (hS : Bornology.IsBounded S)
    (hφ : ∀ u ∈ S, smulLeftCLM s φ u = u) :
    IsCompact (closure (inclusion h.le '' S : Set H^{r}(E, F))) := by
  have himage : inclusion h.le '' S = (inclusion h.le ∘L smulLeftCLM s φ) '' S :=
    image_congr fun u hu ↦ by rw [ContinuousLinearMap.comp_apply, hφ u hu]
  rw [himage]
  exact (isCompactOperator_inclusion_comp_smulLeftCLM (F := F) φ h)
    |>.isCompact_closure_image_of_bounded hS

/-- **Ehrling's inequality for a common compact support.** For a finite-dimensional complex inner
product space `F`, a scalar Schwartz function `φ`, real orders `t ≤ r < s` and `ε > 0`, there is
`C ≥ 0` with `‖φ u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖φ u‖_{H^t}` for every `u ∈ H^s(E, F)`. -/
theorem exists_norm_inclusion_smulLeftCLM_le [FiniteDimensional ℂ F] (φ : 𝓢(E, ℂ)) {t : ℝ}
    (htr : t ≤ r) (hrs : r < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : H^{s}(E, F),
      ‖inclusion hrs.le (smulLeftCLM s φ u)‖ ≤
        ε * ‖u‖ + C * ‖inclusion (htr.trans hrs.le) (smulLeftCLM s φ u)‖ := by
  obtain ⟨C, hC, h⟩ := (isCompactOperator_inclusion_comp_smulLeftCLM (F := F) φ hrs)
    |>.exists_norm_le_mul_norm_add_mul_norm (inclusion_injective htr) hε
  exact ⟨C, hC, fun u ↦ by simpa [inclusion_inclusion] using h u⟩

/-- **Ehrling's inequality for a common compact support**, for elements fixed by multiplication by
a scalar Schwartz function `φ`, for instance those supported in a compact set on a neighbourhood of
which `φ = 1`: for real orders `t ≤ r < s` and `ε > 0` there is `C ≥ 0` with
`‖u‖_{H^r} ≤ ε ‖u‖_{H^s} + C ‖u‖_{H^t}` whenever `φ u = u`. -/
theorem exists_norm_inclusion_le_of_smulLeftCLM_eq [FiniteDimensional ℂ F] (φ : 𝓢(E, ℂ))
    {t : ℝ} (htr : t ≤ r) (hrs : r < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ u : H^{s}(E, F), smulLeftCLM s φ u = u →
      ‖inclusion hrs.le u‖ ≤ ε * ‖u‖ + C * ‖inclusion (htr.trans hrs.le) u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_inclusion_smulLeftCLM_le (F := F) φ htr hrs hε
  exact ⟨C, hC, fun u hu ↦ by simpa [hu] using h u⟩

/-- **Rellich's theorem in a finite Hilbert sum, for a common compact support.** Let `L : X → Y`
be read in the finite Hilbert sums `⨁ₖ H^s(E, F)` and `⨁ₖ H^r(E, F)`, for real orders `r < s`,
through a continuous map `i` with `i 0 = 0` and a closed embedding `j`, so that every component of
`j (L x)` is the inclusion of the corresponding component of `i x`. If multiplication by a scalar
Schwartz function `φ` fixes every component of every `i x`, then `L` is compact. Typically `i` and
`j` are the inclusions of a subspace of `⨁ₖ H^s(E, F)` and of a closed subspace of
`⨁ₖ H^r(E, F)`, such as the Sobolev spaces of a compact manifold read in finitely many charts. -/
theorem isCompactOperator_piLp_of_smulLeftCLM_eq [FiniteDimensional ℂ F] {κ X Y : Type*}
    [Finite κ] [Zero X] [TopologicalSpace X] [TopologicalSpace Y] (φ : 𝓢(E, ℂ)) (h : r < s)
    {i : X → PiLp 2 fun _ : κ ↦ H^{s}(E, F)} (hi : Continuous i) (hi0 : i 0 = 0)
    {j : Y → PiLp 2 fun _ : κ ↦ H^{r}(E, F)} (hj : Topology.IsClosedEmbedding j)
    (hφ : ∀ x k, smulLeftCLM s φ (i x k) = i x k) {L : X → Y}
    (hL : ∀ x k, j (L x) k = inclusion h.le (i x k)) : IsCompactOperator L := by
  -- In every component, `L` is `w ↦ φ w`, which is compact from `H^s` to `H^r`.
  let g (y : PiLp 2 fun _ : κ ↦ H^{s}(E, F)) : PiLp 2 fun _ : κ ↦ H^{r}(E, F) :=
    WithLp.toLp 2 fun k ↦ (inclusion h.le ∘L smulLeftCLM s φ) (y k)
  obtain ⟨K, hK, hgK⟩ : IsCompactOperator g :=
    (IsCompactOperator.pi fun k ↦ (isCompactOperator_inclusion_comp_smulLeftCLM φ h).comp_clm
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ ↦ H^{s}(E, F)) k)).continuous_comp (PiLp.continuous_toLp 2 _)
  have hjL : j ∘ L = g ∘ i := funext fun x ↦ PiLp.ext fun k ↦ by simp [g, hL, hφ]
  refine ⟨j ⁻¹' K, hj.isCompact_preimage hK, ?_⟩
  rw [← preimage_comp, hjL, preimage_comp]
  exact hi.continuousAt.preimage_mem_nhds (by rwa [hi0])

/-- **Rellich's theorem for closures of ranges in a finite Hilbert sum.** Let `R` and `R'` be
linear maps from a vector space `D` to the finite Hilbert sums `⨁ₖ H^s(E, F)` and `⨁ₖ H^r(E, F)`,
for real orders `r < s`, with `R' u` the componentwise inclusion of `R u`. If multiplication by a
scalar Schwartz function `φ` fixes every component of every `R u`, then the componentwise
inclusion from the closure of the range of `R` to that of `R'` is compact. The Sobolev spaces of
functions and of sections on a compact manifold, the closures of the chart readings of smooth
objects, are of this form. -/
theorem isCompactOperator_rangeClosureMap_piMap_inclusion [FiniteDimensional ℂ F] {κ D : Type*}
    [Fintype κ] [AddCommGroup D] [Module ℂ D] (φ : 𝓢(E, ℂ)) (h : r < s)
    {R : D →ₗ[ℂ] PiLp 2 fun _ : κ ↦ H^{s}(E, F)} {R' : D →ₗ[ℂ] PiLp 2 fun _ : κ ↦ H^{r}(E, F)}
    (hφ : ∀ u k, smulLeftCLM s φ (R u k) = R u k)
    (hR : ∀ u, PiLp.piMap 2 (fun _ ↦ inclusion h.le) (R u) = R' u) :
    IsCompactOperator (R.rangeClosureMap R' (PiLp.piMap 2 fun _ ↦ inclusion h.le) hR) := by
  refine isCompactOperator_piLp_of_smulLeftCLM_eq φ h (i := Subtype.val) continuous_subtypeVal rfl
    R'.isClosed_rangeClosure.isClosedEmbedding_subtypeVal (fun x k ↦ ?_)
    fun x k ↦ by rw [LinearMap.coe_rangeClosureMap_apply, PiLp.piMap_apply]
  -- The components fixed by `φ` form a closed set containing the range of `R`.
  have hclosed : IsClosed {y : PiLp 2 fun _ : κ ↦ H^{s}(E, F) | smulLeftCLM s φ (y k) = y k} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hclosed (R.mem_rangeClosure_iff.1 x.property)
  rintro _ ⟨u, rfl⟩
  exact hφ u k

section NotCompact

variable {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G'] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]

/-- **Translation-invariant operators on the whole space are not compact.** Let `A` be a nonzero
continuous linear map of Schwartz spaces commuting with the translations `u ↦ u (· - a)`, and let
`T : H^{s,p}(E, G) → H^{r,q}(E, G')` extend it, for any real orders `s`, `r` and exponents
`1 ≤ p, q ≤ ∞`. If `E` is nonzero, `T` is not a compact operator. -/
theorem not_isCompactOperator_of_comp_eq [Nontrivial E] {A : 𝓢(E, G) →L[ℂ] 𝓢(E, G')}
    (hA : A ≠ 0)
    (hτ : ∀ (a : E) (u : 𝓢(E, G)), A (u.compSubConstCLM ℂ a) = (A u).compSubConstCLM ℂ a)
    {T : H^{s, p}(E, G) →L[ℂ] H^{r, q}(E, G')}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM s p =
      SchwartzMap.toBesselPotentialSpaceCLM r q ∘L A) :
    ¬IsCompactOperator T := by
  intro hK
  -- For a Schwartz function `u` with `A u ≠ 0`, the translates of `u` by `k v`, `k ∈ ℕ`, form a
  -- bounded sequence whose images, the translates of `A u`, all have the same nonzero norm but
  -- tend to `0` as tempered distributions, so no subsequence of the images converges.
  obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  have hAu : SchwartzMap.toBesselPotentialSpaceCLM r q (A u) ≠ 0 := by
    rwa [← map_zero (SchwartzMap.toBesselPotentialSpaceCLM r q),
      (SchwartzMap.toBesselPotentialSpaceCLM_injective r q).ne_iff]
  -- The translates of `u` by `k v`, `k ∈ ℕ`, for a nonzero vector `v`, leave every compact set.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have ha : Tendsto (fun k : ℕ ↦ (k : ℝ) • v) atTop (cocompact E) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    simpa [Function.comp_def, norm_smul] using
      tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hv)
  let x : ℕ → H^{s, p}(E, G) := fun k ↦
    SchwartzMap.toBesselPotentialSpaceCLM s p (u.compSubConstCLM ℂ ((k : ℝ) • v))
  have hx (k : ℕ) : ‖x k‖ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM s p u‖ :=
    (SchwartzMap.norm_toBesselPotentialSpaceCLM_compSubConstCLM s u _).le
  -- `T` sends them to the translates of `A u`.
  have hTx (k : ℕ) : T (x k) = SchwartzMap.toBesselPotentialSpaceCLM r q
      ((A u).compSubConstCLM ℂ ((k : ℝ) • v)) := by
    rw [← hτ]
    exact DFunLike.congr_fun hT _
  obtain ⟨y, φ, hφ, hy⟩ := hK.exists_subseq_tendsto hx
  -- The limit is `0`, since the translates tend to `0` as tempered distributions.
  have hy0 : y = 0 := by
    have h1 := ((toDistrCLM E G' r q).continuous.tendsto y).comp hy
    have h2 := (SchwartzMap.tendsto_toTemperedDistributionCLM_compSubConstCLM volume (A u)).comp
      (ha.comp hφ.tendsto_atTop)
    refine toDistrCLM_injective (tendsto_nhds_unique (h1.congr fun k ↦ ?_) h2 |>.trans
      (map_zero _).symm)
    simp [hTx, Function.comp_def]
  subst hy0
  -- But the translates of `A u` all have the same nonzero norm in `H^{r,q}`.
  have hnorm : Tendsto (fun k ↦ ‖T (x (φ k))‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_norm.tendsto _).comp hy
  have hconst (k : ℕ) :
      ‖T (x (φ k))‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM r q (A u)‖ := by
    rw [hTx, SchwartzMap.norm_toBesselPotentialSpaceCLM_compSubConstCLM]
  exact hAu (norm_eq_zero.1 (tendsto_const_nhds_iff.1 (hnorm.congr hconst)))

/-- **Rellich's theorem fails on the whole space.** For a nonzero space `E`, a nonzero `G`, real
orders `r ≤ s` and `1 ≤ p ≤ ∞`, the inclusion `H^{s,p}(E, G) ⊆ H^{r,p}(E, G)` is not a compact
operator: the translates of a fixed nonzero Schwartz function form a bounded sequence in
`H^{s,p}` with no convergent subsequence in `H^{r,p}`. For `r < s`, `p = 2` and a finite-dimensional
inner product space of values, a common compact support restores compactness
(`BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`). -/
theorem not_isCompactOperator_inclusion [Nontrivial E] [Nontrivial G] (h : r ≤ s) :
    ¬IsCompactOperator (inclusion h : H^{s, p}(E, G) →L[ℂ] H^{r, p}(E, G)) := by
  refine not_isCompactOperator_of_comp_eq (A := ContinuousLinearMap.id ℂ 𝓢(E, G)) ?_
    (fun _ _ ↦ rfl) (by ext1 u; simp)
  -- A Schwartz function with a nonzero value `w` at the origin.
  obtain ⟨w, hw⟩ := exists_ne (0 : G)
  obtain ⟨u, hu⟩ := SchwartzMap.exists_apply_eq (0 : E) w
  intro h0
  exact hw (by simpa [hu] using congrArg (fun A : 𝓢(E, G) →L[ℂ] 𝓢(E, G) ↦ A u 0) h0)

end NotCompact

end BesselPotentialSpace
