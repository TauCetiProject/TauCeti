/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Trace.SpectralMeasure
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Bounded
import TauCeti.Analysis.VonNeumannAlgebra.Trace.Faithful

/-!
# Singular numbers of spectral integrals

For a measurable complex symbol `f` and an algebra-valued spectral resolution `P`, the
generalized singular numbers are the decreasing rearrangement of `‖f ·‖ₑ` for the trace
measure. The projection-cut characterization below compares this scalar construction
with the action of the possibly unbounded operator `P.spectralIntegral f hf`. In particular
it applies to the spectral resolution of a positive affiliated operator.

We follow Fack–Kosaki, *Generalized s-numbers of τ-measurable operators*, Definition 2.1
and Proposition 2.2. The cut is stated on vectors fixed by the projection, so its range
must lie in the domain. The open upper tail leaves the entire threshold eigenspace
available to the cut.
-/

public section

open MeasureTheory VonNeumannAlgebra
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} (P : ProjValMeasure X H) (τ : NormalTrace M)
  (hP : ∀ B hB, P.proj B hB ∈ M) {f : X → ℂ}

/-- The trace of the open upper tail is the least possible trace loss among projections
on whose ranges the spectral integral is defined and bounded by `a`. -/
theorem isLeast_traceMeasure_norm_gt (hf : Measurable f) (a : ℝ) :
    IsLeast {r | ∃ e : M.Projection, τ eᶜ.toNonneg = r ∧
      ∀ ξ : H, (e : H →L[ℂ] H) ξ = ξ → ∃ h : ξ ∈ (P.spectralIntegral f hf).domain,
        ‖P.spectralIntegral f hf ⟨ξ, h⟩‖ ≤ a * ‖ξ‖}
      (P.traceMeasure τ hP {t | a < ‖f t‖}) := by
  let B := {t | a < ‖f t‖}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf.norm
  let q : M.Projection := ⟨P.proj B hB, P.isStarProjection_proj B hB, hP B hB⟩
  rw [P.traceMeasure_apply τ hP hB]
  constructor
  · refine ⟨qᶜ, by rw [Projection.compl_compl], fun ξ hξ ↦ ?_⟩
    have hlow : P.proj {t | ‖f t‖ ≤ a} (measurableSet_le hf.norm measurable_const) ξ = ξ := by
      have heq : {t | ‖f t‖ ≤ a} = Bᶜ := by ext; simp [B]
      rw [P.proj_congr heq (measurableSet_le hf.norm measurable_const) hB.compl,
        P.proj_compl B hB, ← ContinuousLinearMap.one_def]
      simpa only [q, Projection.coe_compl, Projection.coe_mk] using hξ
    have hmem := P.proj_norm_le_mem_spectralIntegral_domain hf a ξ
    rw [hlow] at hmem
    exact ⟨hmem, P.norm_spectralIntegral_le_of_proj_eq_self hf ⟨ξ, hmem⟩ hlow⟩
  · rintro _ ⟨e, rfl, he⟩
    apply τ.apply_le_compl_of_inf_eq_bot (q := q)
    -- Every vector in the meet satisfies incompatible bounds unless it is zero.
    ext1
    rw [Projection.coe_bot]
    ext ξ
    rw [zero_apply]
    let x := ((e ⊓ q : M.Projection) : H →L[ℂ] H) ξ
    have fixed (p : M.Projection) (hp : e ⊓ q ≤ p) : (p : H →L[ℂ] H) x = x := by
      dsimp only [x]
      rw [← mul_apply_eq_comp, Projection.le_iff_mul_eq_right.mp hp]
    obtain ⟨h, hx⟩ := he x (fixed e inf_le_left)
    by_contra hn
    exact (P.lt_norm_spectralIntegral_of_proj_eq_self hf ⟨x, h⟩ hn
      (fixed q inf_le_right)).not_ge hx

/-- A singular number is at most `a` precisely when an admissible projection cut
achieves that bound. The discarded trace may equal the entire budget. -/
theorem decreasingRearrangement_traceMeasure_le_iff (hf : Measurable f) {a : ℝ} (ha : 0 ≤ a)
    (s : ℝ) :
    (P.traceMeasure τ hP).decreasingRearrangement (fun t ↦ ‖f t‖ₑ) s ≤ ENNReal.ofReal a ↔
      ∃ e : M.Projection, τ eᶜ.toNonneg ≤ ENNReal.ofReal s ∧
        ∀ ξ : H, (e : H →L[ℂ] H) ξ = ξ → ∃ h : ξ ∈ (P.spectralIntegral f hf).domain,
          ‖P.spectralIntegral f hf ⟨ξ, h⟩‖ ≤ a * ‖ξ‖ := by
  rw [Measure.decreasingRearrangement_le_iff]
  simp only [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]
  have hmin := P.isLeast_traceMeasure_norm_gt τ hP hf a
  constructor
  · intro h
    obtain ⟨e, he, hbound⟩ := hmin.1
    exact ⟨e, he.trans_le h, hbound⟩
  · rintro ⟨e, he, hbound⟩
    exact (hmin.2 ⟨e, rfl, hbound⟩).trans he

/-- If one finite threshold has finite trace loss, then at every positive budget
the singular number is the attained minimum of the finite nonnegative cut bounds. -/
theorem isLeast_decreasingRearrangement_traceMeasure (hf : Measurable f)
    {b : ℝ} (hb : P.traceMeasure τ hP {t | b < ‖f t‖} ≠ ∞) {s : ℝ} (hs : 0 < s) :
    IsLeast {r | ∃ a : ℝ, 0 ≤ a ∧ ENNReal.ofReal a = r ∧
      ∃ e : M.Projection, τ eᶜ.toNonneg ≤ ENNReal.ofReal s ∧
        ∀ ξ : H, (e : H →L[ℂ] H) ξ = ξ → ∃ h : ξ ∈ (P.spectralIntegral f hf).domain,
          ‖P.spectralIntegral f hf ⟨ξ, h⟩‖ ≤ a * ‖ξ‖}
      ((P.traceMeasure τ hP).decreasingRearrangement (fun t ↦ ‖f t‖ₑ) s) := by
  let μ := P.traceMeasure τ hP
  let r := μ.decreasingRearrangement (fun t ↦ ‖f t‖ₑ) s
  have hfin : r < ∞ := by
    refine μ.decreasingRearrangement_lt_top_of_superlevels hf.eNorm.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top) (ENNReal.ofReal_ne_top (r := b)) ?_ hs
    refine ne_top_of_le_ne_top hb (measure_mono fun t ht ↦ ?_)
    rw [Set.mem_ofPred_eq, ← ofReal_norm] at ht
    exact lt_of_not_ge fun h : ‖f t‖ ≤ b ↦ ht.not_ge (ENNReal.ofReal_le_ofReal h)
  constructor
  · have heq := ENNReal.ofReal_toReal hfin.ne
    exact ⟨r.toReal, ENNReal.toReal_nonneg, heq,
      (P.decreasingRearrangement_traceMeasure_le_iff τ hP hf ENNReal.toReal_nonneg s).mp
        heq.ge⟩
  · rintro _ ⟨a, ha, rfl, h⟩
    exact (P.decreasingRearrangement_traceMeasure_le_iff τ hP hf ha s).mpr h

end TauCeti.ProjValMeasure
