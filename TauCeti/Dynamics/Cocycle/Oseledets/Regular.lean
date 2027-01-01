/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.Oseledets.TwoSided
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Dynamics.Cocycle.Oseledets.OneSided
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
import TauCeti.Order.SupIndep

/-!
# Regularity of the Oseledets splitting

Let `T` be an invertible map preserving a finite measure and let `A` generate a cocycle of almost
everywhere invertible operators of a finite-dimensional real inner product space `E`, with
`log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` integrable. Two properties of the Oseledets spaces `E_t(x)` are proved.

* Measurability: the orthogonal projection onto `E_{t(x)}(x)` is an almost everywhere strongly
  measurable function of `x`, for every measurable level `t(x)`, in particular for `t(x) = λ_i(x)`.
  The space is the intersection of a slow subspace of the cocycle and one of the backward cocycle,
  whose projections are measurable.
* Temperedness: almost everywhere, for every `t` the projection `P_n` onto `E_t(T^n x)` along the
  sum of the other Oseledets spaces at `T^n x` satisfies `(1 / n) log ‖P_n‖ → 0` as `n → ∞` and as
  `n → -∞`. When the sum of the other spaces is nonzero, the norm of `P_n` is the reciprocal of
  the sine of the least angle between the two subspaces, and this sine does not decay
  exponentially. When the sum is zero, `P_n` is the identity.

Together with the splitting and its rates (`MeasureTheory.MeasurePreserving.oseledets_twoSided`) and
the volume growth (`MeasureTheory.MeasurePreserving.tendsto_log_normDet_oseledetsSpace`),
temperedness gives the Lyapunov regularity of almost every point.

## Main results

* `MeasureTheory.MeasurePreserving.aestronglyMeasurable_starProjection_oseledetsSpace`,
  `aestronglyMeasurable_starProjection_oseledetsSpace_lyapunovExponent`:
  measurability of the Oseledets spaces, at a measurable level and at a Lyapunov exponent.
* `MeasureTheory.MeasurePreserving.ae_isCompl_oseledetsSpace`: each Oseledets space is a complement
  of the sum of the others.
* `MeasureTheory.MeasurePreserving.tendsto_log_norm_projectionL_oseledetsSpace`: the projections of
  the Oseledets splitting are tempered.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.1(b) and Theorem 4.2(c), p. 39.
-/

public section

open Filter MeasureTheory Module Topology TauCeti
open scoped Ring

namespace MeasureTheory.MeasurePreserving

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω ≃ᵐ Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- Along a sequence of points at which all Oseledets spaces outside a finite set `Λ` of rates
vanish, subexponential angles give tempered projections. -/
private theorem tendsto_log_norm_projectionL_of_sin_minAngle {y : ℕ → Ω} {Λ : Finset ℝ} {t : ℝ}
    (hy : ∀ n, ∀ s ∉ Λ, oseledetsSpace A T (y n) s = ⊥)
    (h : ∀ n, Submodule.IsTopCompl (oseledetsSpace A T (y n) t)
      (⨆ s ≠ t, oseledetsSpace A T (y n) s))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.sin
      ((⨆ s ∈ ({t} : Finset ℝ), oseledetsSpace A T (y n) s).minAngle
        (⨆ s ∈ Λ.erase t, oseledetsSpace A T (y n) s)))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Submodule.projectionL _ _ (h n)‖) atTop (𝓝 0) := by
  have hsum (n : ℕ) : ⨆ s ∈ Λ.erase t, oseledetsSpace A T (y n) s =
      ⨆ s ≠ t, oseledetsSpace A T (y n) s := by
    refine le_antisymm (biSup_mono fun s hs ↦ Finset.ne_of_mem_erase hs) (iSup₂_le fun s hs ↦ ?_)
    by_cases h : s ∈ Λ
    · exact le_iSup₂_of_le s (Finset.mem_erase.2 ⟨hs, h⟩) le_rfl
    · exact (hy n s h).trans_le bot_le
  simpa only [Submodule.log_norm_projectionL, Finset.mem_singleton, iSup_iSup_eq_left, hsum,
    mul_neg, neg_zero] using hlim.neg

variable (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
  (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
  (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ)
include hT hA hinv hA₁ hA₂

/-- **Measurability of the Oseledets spaces.** Let the invertible map `T` preserve a finite measure
and let `A` be almost everywhere strongly measurable and invertible, with `log⁺ ‖A‖` and
`log⁺ ‖A⁻¹‖` integrable. For every almost everywhere measurable `t : Ω → ℝ` the orthogonal
projection onto the Oseledets space `E_{t(x)}(x)` is an almost everywhere strongly measurable
function of `x`. -/
theorem aestronglyMeasurable_starProjection_oseledetsSpace {t : Ω → ℝ} (ht : AEMeasurable t μ) :
    AEStronglyMeasurable (fun x ↦ (oseledetsSpace A T x (t x)).starProjection) μ := by
  simp only [oseledetsSpace_def]
  exact (hT.aestronglyMeasurable_starProjection_slowSubspace hA hinv hA₁ hA₂ ht).starProjection_inf
    ((hT.symm T).aestronglyMeasurable_starProjection_slowSubspace
      (hT.aestronglyMeasurable_backwardGenerator hA) (hT.ae_isUnit_backwardGenerator hinv)
      (hT.integrable_posLog_backwardGenerator hA₂)
      (hT.integrable_posLog_inverse_backwardGenerator hinv hA₁) ht.neg)

/-- Under the same hypotheses, the orthogonal projection onto the Oseledets space of the `i`-th
Lyapunov exponent is an almost everywhere strongly measurable function of the point. -/
theorem aestronglyMeasurable_starProjection_oseledetsSpace_lyapunovExponent (i : ℕ) :
    AEStronglyMeasurable
      (fun x ↦ (oseledetsSpace A T x (lyapunovExponent A T i x)).starProjection) μ :=
  hT.aestronglyMeasurable_starProjection_oseledetsSpace hA hinv hA₁ hA₂
    (hT.integrable_lyapunovExponent hA hinv hA₁ hA₂ i).aemeasurable

/-- Let the invertible map `T` preserve a finite measure and let `A` be almost everywhere strongly
measurable and invertible, with `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` integrable. For almost every `x` and
every real `t`, the Oseledets space `E_t(x)` is a complement of the sum of the spaces `E_s(x)`,
`s ≠ t`. -/
theorem ae_isCompl_oseledetsSpace :
    ∀ᵐ x ∂μ, ∀ t : ℝ, IsCompl (oseledetsSpace A T x t) (⨆ s ≠ t, oseledetsSpace A T x s) := by
  filter_upwards [hT.ae_iSupIndep_oseledetsSpace hA hinv hA₁ hA₂,
    hT.oseledets_twoSided hA hinv hA₁ hA₂] with x hind ⟨hint, _⟩ t
  exact hind.isCompl_biSup_ne (top_unique (hint.submodule_iSup_eq_top.ge.trans
    (iSup_le fun s ↦ le_iSup (oseledetsSpace A T x) (s : ℝ)))) t

/-- **The projections of the Oseledets splitting are tempered.** Let the invertible map `T` preserve
a finite measure and let `A` be almost everywhere strongly measurable and invertible, with
`log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` integrable. For almost every `x` and every real `t`, the projection
`P_n` onto `E_t(T^n x)` along the sum of the spaces `E_s(T^n x)`, `s ≠ t`, exists for every integer
`n` and satisfies `(1 / n) log ‖P_n‖ → 0` as `n → ∞` and as `n → -∞`. If `t` is not a Lyapunov
exponent at `x`, then `P_n = 0` and the sequence vanishes because `Real.log 0 = 0`. -/
theorem tendsto_log_norm_projectionL_oseledetsSpace :
    ∀ᵐ x ∂μ, ∀ t : ℝ,
      (∃ h : ∀ n : ℕ, Submodule.IsTopCompl (oseledetsSpace A T (T^[n] x) t)
          (⨆ s ≠ t, oseledetsSpace A T (T^[n] x) s),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Submodule.projectionL _ _ (h n)‖)
          atTop (𝓝 0)) ∧
      ∃ h : ∀ n : ℕ, Submodule.IsTopCompl (oseledetsSpace A T (T.symm^[n] x) t)
          (⨆ s ≠ t, oseledetsSpace A T (T.symm^[n] x) s),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖Submodule.projectionL _ _ (h n)‖)
          atTop (𝓝 0) := by
  have hcompl := hT.ae_isCompl_oseledetsSpace hA hinv hA₁ hA₂
  filter_upwards [hT.oseledets_twoSided hA hinv hA₁ hA₂,
    hT.tendsto_log_sin_minAngle_oseledetsSpace hA hinv hA₁ hA₂,
    ae_all_iff.2 fun n ↦ (hT.quasiMeasurePreserving.iterate n).ae hinv,
    ae_all_iff.2 fun n ↦ ((hT.symm T).quasiMeasurePreserving.iterate n).ae hinv,
    ae_all_iff.2 fun n ↦ (hT.quasiMeasurePreserving.iterate n).ae hcompl,
    ae_all_iff.2 fun n ↦ ((hT.symm T).quasiMeasurePreserving.iterate n).ae hcompl]
    with x ⟨_, _, _, hdim⟩ hangle hunit hunit' hc hc' t
  set Λ := (Finset.range (finrank ℝ E)).image fun i ↦ lyapunovExponent A T i x
  have hΛ {s : ℝ} (hs : s ∉ Λ) : oseledetsSpace A T x s = ⊥ := by
    rw [← Submodule.finrank_eq_zero (R := ℝ), hdim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun i hi h ↦ hs (Finset.mem_image.2 ⟨i, hi, h⟩)
  have hangle := hangle {t} (Λ.erase t) (by simp)
  have htop {y : Ω} (h : IsCompl (oseledetsSpace A T y t) (⨆ s ≠ t, oseledetsSpace A T y s)) :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional h
      (Submodule.isClosed_of_finiteDimensional _)
  refine ⟨⟨fun n ↦ htop (hc n t), tendsto_log_norm_projectionL_of_sin_minAngle (fun n s hs ↦ ?_) _
    hangle.1⟩, ⟨fun n ↦ htop (hc' n t),
    tendsto_log_norm_projectionL_of_sin_minAngle (fun n s hs ↦ ?_) _ hangle.2⟩⟩
  · rw [← map_cocycle_oseledetsSpace fun j _ ↦ hunit j, hΛ hs, Submodule.map_bot]
  · rw [← map_cocycle_backwardGenerator_oseledetsSpace fun j _ ↦ hunit' (j + 1), hΛ hs,
      Submodule.map_bot]

end MeasureTheory.MeasurePreserving
