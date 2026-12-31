/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.WaveOperator
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.ProjValMeasure
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralSubspace

/-!
# Checks for the abstract wave operators

* For `A = B` the wave operator is defined everywhere and is the identity.
* On `ℂ`, comparing `A = 0` with `B = 1`, the products `exp(i t)` have no limit as `t → ∞` or
  `t → -∞`, so the wave operators are defined at `0` only.
* On `L²(ℝ)`, let `A` be multiplication by `x` and `B = A + c` with a real constant `c ≠ 0`. Both
  operators are purely absolutely continuous with absolutely continuous spectrum `ℝ`, but the wave
  operators are defined at `0` only, so they do not exist. A bounded perturbation can thus destroy
  the wave operators without changing the absolutely continuous spectrum.
-/

public section

noncomputable section

open Filter LinearPMap MeasureTheory TauCeti

namespace TauCeti.Examples.WaveOperator

/-- If `B = A - γ` for a real `γ ≠ 0`, then `Ω₊(B, A)` and `Ω₋(B, A)` are defined at `0` only. -/
private theorem waveDomain_eq_bot_of_eq_subScalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hA : IsSelfAdjoint A) {γ : ℝ} (hγ : γ ≠ 0) (h : B = A.subScalar (γ : ℂ)) :
    hB.waveDomain hA atTop = ⊥ ∧ hB.waveDomain hA atBot = ⊥ := by
  subst h
  exact ⟨hB.waveDomain_subScalar hA (fun s ↦ tendsto_atTop_add_const_right _ s tendsto_id) hγ,
    hB.waveDomain_subScalar hA (fun s ↦ tendsto_atBot_add_const_right _ s tendsto_id) hγ⟩

/-! ### Equal operators -/

/-- For `A = B`, the operators `Ω₊` and `Ω₋` are defined everywhere and are the identity. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (hA.waveDomain hA atTop = ⊤ ∧ ∀ ψ, hA.waveOperator hA atTop ψ = ψ) ∧
      (hA.waveDomain hA atBot = ⊤ ∧ ∀ ψ, hA.waveOperator hA atBot ψ = ψ) := by
  simp

/-! ### Zero and one on the complex numbers -/

/-- The identity of `ℂ`, as a partial linear map. -/
def idComplex : ℂ →ₗ.[ℂ] ℂ := ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤

/-- The identity of `ℂ` is self-adjoint. -/
theorem isSelfAdjoint_idComplex : IsSelfAdjoint idComplex :=
  isSelfAdjoint_toPMap_top (.one _)

/-- For `A = 0` and `B = 1` on `ℂ`, the wave operators are defined at `0` only. -/
theorem waveDomain_idComplex_zero :
    isSelfAdjoint_idComplex.waveDomain isSelfAdjoint_zero atTop = ⊥ ∧
      isSelfAdjoint_idComplex.waveDomain isSelfAdjoint_zero atBot = ⊥ := by
  refine waveDomain_eq_bot_of_eq_subScalar _ _ (γ := -1) (by norm_num) (LinearPMap.ext ?_ ?_)
  · simp [idComplex]
  · simp [idComplex]

/-! ### Translates of the position operator -/

/-- Multiplication by `x + c` on `L²(ℝ)`, with its maximal domain. -/
def position (c : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.maximalMultiplication 2 volume fun x : ℝ ↦ ((x + c : ℝ) : ℂ)

/-- Multiplication by `x + c` is self-adjoint. -/
theorem isSelfAdjoint_position (c : ℝ) : IsSelfAdjoint (position c) :=
  Lp.isSelfAdjoint_maximalMultiplication
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ Complex.conj_ofReal _)

/-- Multiplication by `x + c` is `A + c`, for `A` the multiplication by `x`. -/
theorem position_eq_subScalar (c : ℝ) :
    position c = (position 0).subScalar ((-c : ℝ) : ℂ) := by
  rw [position, position, ← Lp.maximalMultiplication_sub_const]
  simp

/-- Multiplication by `x + c` is purely absolutely continuous. -/
theorem acSubspace_position (c : ℝ) :
    ((position c).spectralPVM (isSelfAdjoint_position c)).acSubspace volume = ⊤ :=
  Lp.acSubspace_spectralPVM_maximalMultiplication_eq_top (h := fun x ↦ x + c) (by fun_prop) _
    (measurePreserving_add_right volume c).map_eq.absolutelyContinuous

/-- The absolutely continuous spectrum of multiplication by `x + c` is `ℝ`. -/
theorem acSpectrum_position (c : ℝ) :
    ((position c).spectralPVM (isSelfAdjoint_position c)).acSpectrum volume = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  have ht : (t : ℂ) ∈ (position c).spectrum := by
    rw [position, Lp.spectrum_maximalMultiplication_of_continuous (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact subset_closure ⟨t - c, by simp⟩
  rw [(isSelfAdjoint_position c).spectrum_eq_image_acSpectrum (acSubspace_position c)] at ht
  obtain ⟨s, hs, hst⟩ := ht
  exact Complex.ofReal_injective hst ▸ hs

/-- For `c ≠ 0`, the wave operators comparing `A`, the multiplication by `x`, with `A + c` are
defined at `0` only. -/
theorem waveDomain_position {c : ℝ} (hc : c ≠ 0) :
    (isSelfAdjoint_position c).waveDomain (isSelfAdjoint_position 0) atTop = ⊥ ∧
      (isSelfAdjoint_position c).waveDomain (isSelfAdjoint_position 0) atBot = ⊥ :=
  waveDomain_eq_bot_of_eq_subScalar _ _ (neg_ne_zero.2 hc) (position_eq_subScalar c)

/-- For `c ≠ 0`, the wave operators comparing `A`, the multiplication by `x`, with `A + c` do not
exist, although both operators are purely absolutely continuous with the same absolutely continuous
spectrum `ℝ`. -/
theorem not_hasWaveOperator_position {c : ℝ} (hc : c ≠ 0) :
    ¬ (isSelfAdjoint_position c).HasWaveOperator (isSelfAdjoint_position 0) atTop ∧
      ¬ (isSelfAdjoint_position c).HasWaveOperator (isSelfAdjoint_position 0) atBot := by
  have h := (ProjValMeasure.acSpectrum_eq_empty_iff_acSubspace_eq_bot
    ((position 0).spectralPVM (isSelfAdjoint_position 0)) volume).not.1
    (by simp [acSpectrum_position])
  simpa only [IsSelfAdjoint.hasWaveOperator_iff, waveDomain_position hc, le_bot_iff, and_self]
    using h

end TauCeti.Examples.WaveOperator
