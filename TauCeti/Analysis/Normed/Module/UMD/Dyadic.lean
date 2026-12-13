/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Refinement
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteModel
import Mathlib.Probability.HasLawExists

/-!
# Cube bounds on finite binary models and dyadic filtrations

A uniform Paley–Walsh cube bound controls every deterministic phase transform of a finite
binary model on a measurable event of positive finite measure, with exactly the same
constant. This includes the transformed initial value,
even when the original space supports only finitely many independent bits.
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

private theorem CubeBound.eLpNorm_scalarTransform_le_of_probability_binaryModel
    [IsProbabilityMeasure μ]
    (hC : CubeBound 𝕜 E p C) {N : ℕ} {g : ℕ → Ω → E}
    (hg : BinaryModel μ univ N g) (c : ℕ → 𝕜) (hc : ∀ i ≤ N, ‖c i‖ = 1) :
    eLpNorm (scalarTransform (fun i _ ↦ c i) g N) p μ ≤ C * eLpNorm (g N) p μ := by
  obtain ⟨Ω', m, ν, r, hr, hlaw, hind, _⟩ :=
    exists_iid ℕ (uniformOn (univ : Set Bool))
  have hfair (i : ℕ) (b : Bool) : ν (r i ⁻¹' {b}) = 2⁻¹ := by
    have h := (hlaw i).measure_eq (measurableSet_singleton b)
    rw [uniformOn_univ] at h
    simpa only [Set.preimage, Set.mem_singleton_iff] using h.trans (by simp)
  obtain ⟨x, v, hnorm⟩ := hg.exists_eLpNorm_transform_eq_eLpNorm_paleyWalshProcess (𝕂 := 𝕜) hr
    (fun j _ ↦ measure_bitPrefix_preimage_singleton (hind.precomp Fin.val_injective)
      (fun i _ ↦ hfair i) (N := j) le_rfl)
  let a (i : ℕ) : 𝕜 := if i ≤ N then c i else 1
  have ha (i : ℕ) : ‖a i‖ = 1 := by
    simp only [a]
    split <;> simp_all
  have htest := (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mp hC N x v a ha
  have hterminal : (fun ω ↦ (1 : 𝕜) • g 0 ω + ∑ k ∈ Finset.range N,
      (1 : 𝕜) • (g (k + 1) ω - g k ω)) = g N := by
    ext ω
    simpa only [scalarTransform_apply] using congrFun (scalarTransform_one (𝕜 := 𝕜) g N) ω
  have htransform : (fun ω ↦ a 0 • g 0 ω + ∑ k ∈ Finset.range N,
      a (k + 1) • (g (k + 1) ω - g k ω)) = scalarTransform (fun i _ ↦ c i) g N := by
    ext ω
    simpa only [scalarTransform_apply] using congrFun
      (scalarTransform_congr_coeff (v := fun i _ ↦ a i) (w := fun i _ ↦ c i) g
        (n := N) (fun i hi ↦ by simp [a, hi])) ω
  have hbase := hnorm N le_rfl 1 (fun _ ↦ 1) p
  rw [hterminal] at hbase
  simp only [one_smul] at hbase
  rwa [← hnorm N le_rfl (a 0) (fun k ↦ a (k + 1)) p,
    ← hbase, htransform] at htest

/-- A cube bound controls deterministic phase transforms of a finite binary model supported
on any measurable event of positive finite measure, including its initial value, with no
change in constant. Only coefficients through the terminal time must have modulus one.
The norms are taken under the original measure, with the model zero off its support. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_binaryModel
    (hC : CubeBound 𝕜 E p C) {s : Set Ω} {N : ℕ} {g : ℕ → Ω → E}
    (hg : BinaryModel μ s N g) (c : ℕ → 𝕜) (hc : ∀ i ≤ N, ‖c i‖ = 1) :
    eLpNorm (scalarTransform (fun i _ ↦ c i) g N) p μ ≤ C * eLpNorm (g N) p μ := by
  let ν := (μ s)⁻¹ • μ.restrict s
  have hmodel := hg.normalize
  obtain ⟨_, hs, hpos, hfin, bit, _, H⟩ := binaryModel_iff.mp hg
  have hν : IsProbabilityMeasure ν := ⟨by
    simp [ν, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]⟩
  have hscale : μ s • ν = μ.restrict s := by
    dsimp only [ν]
    rw [smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]
  have hnorm (u : Ω → E) (hu : u =ᵐ[μ] s.indicator u) :
      eLpNorm u p μ = (μ s) ^ (1 / p).toReal * eLpNorm u p ν := by
    rw [eLpNorm_congr_ae hu, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      ← hscale, eLpNorm_smul_measure_of_ne_zero hpos.ne', smul_eq_mul]
  have hsupport (j : ℕ) (hj : j ≤ N) : g j =ᵐ[μ] s.indicator (g j) := by
    obtain ⟨val, hval, _⟩ := H j hj
    filter_upwards [hval] with ω hω
    by_cases hωs : ω ∈ s
    · simp [hωs]
    · simpa [hωs] using hω
  have htransform : scalarTransform (fun i _ ↦ c i) g N =ᵐ[μ]
      s.indicator (scalarTransform (fun i _ ↦ c i) g N) := by
    filter_upwards [ae_all_iff.2 fun j : Fin (N + 1) ↦
      hsupport j (Nat.le_of_lt_succ j.isLt)] with ω hω
    by_cases hωs : ω ∈ s
    · simp [hωs]
    · have hz (j : ℕ) (hj : j ≤ N) : g j ω = 0 := by
        simpa [hωs] using hω ⟨j, by omega⟩
      simp only [indicator_of_notMem hωs, scalarTransform_apply, hz 0 (Nat.zero_le N),
        smul_zero, zero_add]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [hz (j + 1) (Finset.mem_range.mp hj), hz j (Finset.mem_range.mp hj).le,
          sub_self, smul_zero]
  rw [hnorm _ htransform, hnorm _ (hsupport N le_rfl), ← mul_assoc, mul_comm (C : ℝ≥0∞),
    mul_assoc]
  exact mul_le_mul_right (hC.eLpNorm_scalarTransform_le_of_probability_binaryModel
    (μ := ν) hmodel c hc) _

/-- A cube bound controls deterministic phase transforms on every probability filtration
whose levels through the terminal time are dyadic. The terminal transform norm is bounded
by the terminal process norm with the same constant, including the initial term multiplied
by `c 0`. Coefficients must have unit modulus only through the terminal time `n`. -/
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
