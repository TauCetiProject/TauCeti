/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Refinement
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteModel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Cube bounds on finite binary models and dyadic filtrations

A uniform Paley–Walsh cube bound controls every deterministic phase transform of a finite
binary model with exactly the same constant. This includes the transformed initial value,
even when the original probability space supports only finitely many independent bits.
Refining times before assigning coefficients then gives the same estimate for martingales
whose conditioning levels through the terminal time are dyadic.

The exponent may be any extended nonnegative real. Only coefficients through the terminal
time must have modulus one. Real and complex Banach fibres are included; the binary-model
estimate itself does not require completeness as a separate assumption.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℝ≥0∞} {C : ℝ≥0}

/-- A cube bound controls deterministic phase transforms of any finite binary model on a
probability space, including its initial value, with no change in constant. Only the
coefficients that enter the transform must have modulus one. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_binaryModel [IsProbabilityMeasure μ]
    (hC : CubeBound 𝕜 E p C) {N : ℕ} {g : ℕ → Ω → E}
    (hg : BinaryModel μ univ N g) (c : ℕ → 𝕜) (hc : ∀ i ≤ N, ‖c i‖ = 1) :
    eLpNorm (scalarTransform (fun i _ ↦ c i) g N) p μ ≤ C * eLpNorm (g N) p μ := by
  let ν : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ uniformOn (univ : Set Bool))
  let r (i : ℕ) (ω : ℕ → Bool) := ω i
  have hr (i : ℕ) : Measurable (r i) := measurable_pi_apply i
  have hind : iIndepFun r ν := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hfair (i : ℕ) (b : Bool) : ν (r i ⁻¹' {b}) = 2⁻¹ := by
    rw [← Measure.map_apply (hr i) (measurableSet_singleton b)]
    rw [Measure.infinitePi_map_eval]
    rw [uniformOn_univ]
    simp
  obtain ⟨x, v, hnorm⟩ := hg.exists_eLpNorm_transform_eq_eLpNorm_paleyWalshProcess (𝕂 := 𝕜) hr
    (fun j _ ↦ measure_bitPrefix_preimage_singleton hind hfair j)
  let a (i : ℕ) : 𝕜 := if i ≤ N then c i else 1
  have ha (i : ℕ) : ‖a i‖ = 1 := by
    simp only [a]
    split <;> simp_all
  have htest := (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mp hC N x v a ha
  have hterminal : (fun ω ↦ (1 : 𝕜) • g 0 ω + ∑ k ∈ Finset.range N,
      (1 : 𝕜) • (g (k + 1) ω - g k ω)) = g N := by
    ext ω
    simp only [one_smul]
    exact (Finset.eq_sum_range_sub (fun k ↦ g k ω) N).symm
  have htransform : (fun ω ↦ a 0 • g 0 ω + ∑ k ∈ Finset.range N,
      a (k + 1) • (g (k + 1) ω - g k ω)) = scalarTransform (fun i _ ↦ c i) g N := by
    ext ω
    simp only [scalarTransform_apply, a, Nat.zero_le, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Nat.succ_le_iff.mpr (Finset.mem_range.mp hk)]
  have hbase := hnorm N le_rfl 1 (fun _ ↦ 1) p
  rw [hterminal] at hbase
  simp only [one_smul] at hbase
  rwa [← hnorm N le_rfl (a 0) (fun k ↦ a (k + 1)) p,
    ← hbase, htransform] at htest

/-- A cube bound controls deterministic phase transforms on every probability filtration
whose levels through the terminal time are dyadic. Refinement repeats each original
coefficient on the intervening binary steps, preserving the constant and initial value. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_dyadic [CompleteSpace E]
    (hC : CubeBound 𝕜 E p C)
    {F : Filtration ℕ ‹MeasurableSpace Ω›} {f : ℕ → Ω → E}
    (hf : Martingale f F μ) {n : ℕ} (hdy : ∀ j ≤ n, DyadicLevel μ (F j))
    (c : ℕ → 𝕜) (hc : ∀ i ≤ n, ‖c i‖ = 1) :
    eLpNorm (scalarTransform (fun i _ ↦ c i) f n) p μ ≤ C * eLpNorm (f n) p μ := by
  have : IsProbabilityMeasure μ := (hdy 0 (Nat.zero_le n)).isProbabilityMeasure (F.le 0)
  exact hf.eLpNorm_scalarTransform_le_of_binaryModel hdy
    (S := {a : 𝕜 | ‖a‖ = 1})
    (fun _ _ hg c hc ↦ hC.eLpNorm_scalarTransform_le_of_binaryModel hg c hc) c hc

end TauCeti.UMD
