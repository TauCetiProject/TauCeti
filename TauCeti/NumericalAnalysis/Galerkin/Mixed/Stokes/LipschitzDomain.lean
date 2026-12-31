/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes.Stability
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Pressure
import TauCeti.Analysis.Sobolev.W1p.Divergence.Basic

/-!
# Fortin's criterion on a Lipschitz domain

On a bounded preconnected Lipschitz domain the scalar pressure estimate supplies
a continuous velocity test supported in one coordinate direction. A uniform Fortin
bound transfers this test to any family of discrete Stokes pairs, without requiring
a right inverse of the divergence.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemmas 26.9 and 54.5.
-/

public section

open MeasureTheory TopologicalSpace TauCeti
open scoped Distributions Gradient

namespace TopologicalSpace.Opens.IsUniformStokesStable

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2

private theorem integral_single_gradient_mul (i : Fin d) (φ : 𝓓(Ω, ℝ))
    (u : V) (hu : W1p.gradient (u : H) = gradientTestFunctionLp 2 φ)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set X))) :
    (∫ x in Ω, (∑ j, W1p.gradient ((Pi.single i u : Fin d → V) j : H) x j) * q x) =
      ∫ x in Ω, q x * ∇ (φ : X → ℝ) x i := by
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    Lp.coeFn_zero X 2 (volume.restrict (Ω : Set X))] with x hx hz
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, hu, hx, mul_comm]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Submodule.coe_zero, map_zero, hz]
    simp

/-- On a bounded preconnected Lipschitz domain, a uniform gradient bound for
replacements preserving the discrete pressure moments of the divergence implies
uniform Stokes stability. The replacements need not be linear. -/
theorem of_fortin_of_isLipschitzDomain {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hb : Bornology.IsBounded (Ω : Set X))
    (hc : IsPreconnected (Ω : Set X)) {S : I → Submodule ℝ V} {Q : I → Submodule ℝ H}
    {C : ℝ} (hC : 0 ≤ C)
    (hfortin : ∀ n, ∀ u : Fin d → V, ∃ v : Fin d → V, (∀ i, v i ∈ S n) ∧
      (∀ q ∈ Q n, (∫ x in Ω, (∑ i, W1p.gradient (v i : H) x i) * W1p.value q x) =
        ∫ x in Ω, (∑ i, W1p.gradient (u i : H) x i) * W1p.value q x) ∧
      Real.sqrt (∑ i, ‖W1p.gradient (v i : H)‖ ^ 2) ≤
        C * Real.sqrt (∑ i, ‖W1p.gradient (u i : H)‖ ^ 2)) :
    letI : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    Ω.IsUniformStokesStable S Q := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨β, hβ, htest⟩ := hΩ.exists_lt_integral_mul_gradient hb hc
  refine Opens.isUniformStokesStable_iff.mpr ⟨β / (C + 1), by positivity, fun n q hq hz ↦ ?_⟩
  by_cases h : W1p.value q = 0
  · refine ⟨0, fun _ ↦ zero_mem _, by simp, ?_⟩
    rw [h, ← W1p.inner_divergenceL]
    simp
  obtain ⟨i, φ, he, hφ⟩ := htest _ hz h (‖W1p.value q‖ / (C + 1)) (by positivity)
  let u : V := ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hu : W1p.gradient (u : H) = gradientTestFunctionLp 2 φ := W1p.gradient_ofTestFunctionₗ φ
  obtain ⟨v, hv, hpair, hgrad⟩ := hfortin n (Pi.single i u)
  refine ⟨v, hv, hgrad.trans ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ by
        simp [Pi.single_eq_of_ne hj]), Pi.single_eq_same, Real.sqrt_sq (norm_nonneg _),
      hu, he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (W1p.value q)]
  · rw [hpair q hq, integral_single_gradient_mul i φ u hu]
    exact le_of_eq_of_le (by ring) hφ.le

end TopologicalSpace.Opens.IsUniformStokesStable
