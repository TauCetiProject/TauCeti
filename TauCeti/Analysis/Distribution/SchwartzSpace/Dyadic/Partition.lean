/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Smooth dyadic partitions acting on Schwartz functions

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`). For
every Schwartz function `f` the series `∑ⱼ ψⱼ f` converges to `f` unconditionally in the Schwartz
topology (`SchwartzMap.hasSum_smulLeftCLM_of_sum_eq_one`). Indeed, `∑_{j ∈ t} ψⱼ - 1` has
derivatives bounded uniformly in the finite set `t` of indices, and it vanishes on a ball whose
radius tends to infinity with `t`.

## Main declarations

* `TauCeti.IsDyadicFamily.hasTemperateGrowth` and
  `TauCeti.IsDyadicFamily.hasTemperateGrowth_ofReal`: the pieces of a dyadic family have temperate
  growth, as real-valued and as complex-valued functions.
* `TauCeti.IsDyadicFamily.exists_schwartzMap_coe_eq` and
  `TauCeti.IsDyadicFamily.exists_schwartzMap_coe_eq_smul`: the pieces of a dyadic family, and their
  products with smooth functions, are Schwartz functions.
* `TauCeti.IsDyadicPartition.hasSum_smulLeftCLM`: `∑ⱼ ψⱼ f = f` in `𝓢(E, F)`.
* `TauCeti.IsDyadicTelescope.toSchwartzMap`: the cutoff function of a dyadic partition, as a complex
  Schwartz function supported in the ball of radius `R`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
-/

public section

open Metric
open scoped ContDiff SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ψ : ℕ → E → ℝ}

/-- The pieces of a dyadic family have temperate growth, since all their derivatives are
bounded. -/
theorem IsDyadicFamily.hasTemperateGrowth (hψ : IsDyadicFamily ψ) (j : ℕ) :
    (ψ j).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

/-- The pieces of a dyadic family, as complex-valued functions, have temperate growth, so they are
Fourier multipliers. -/
theorem IsDyadicFamily.hasTemperateGrowth_ofReal (hψ : IsDyadicFamily ψ) (j : ℕ) :
    (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (hψ.hasTemperateGrowth j)

/-- The product of a piece of a dyadic family with any smooth function is a Schwartz function. -/
theorem IsDyadicFamily.exists_schwartzMap_coe_eq_smul [ProperSpace E] (hψ : IsDyadicFamily ψ)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (j : ℕ) : ∃ σ : 𝓢(E, F), ⇑σ = fun ξ ↦ ψ j ξ • g ξ :=
  ⟨((hψ.hasCompactSupport j).smul_right (f' := g)).toSchwartzMap ((hψ.contDiff j).smul hg),
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)⟩

/-- Each piece of a dyadic family is a Schwartz function. -/
theorem IsDyadicFamily.exists_schwartzMap_coe_eq [ProperSpace E] (hψ : IsDyadicFamily ψ)
    (j : ℕ) : ∃ σ : 𝓢(E, ℂ), ⇑σ = fun ξ ↦ (ψ j ξ : ℂ) := by
  simpa using hψ.exists_schwartzMap_coe_eq_smul (contDiff_const (c := (1 : ℂ))) j

/-- **A dyadic partition of unity converges in Schwartz space:** for every Schwartz function `f`,
the series `∑ⱼ ψⱼ f` converges unconditionally to `f` in `𝓢(E, F)`. -/
theorem IsDyadicPartition.hasSum_smulLeftCLM (hψ : IsDyadicPartition ψ) (f : 𝓢(E, F)) :
    HasSum (fun j ↦ SchwartzMap.smulLeftCLM F (ψ j) f) f := by
  choose C hC using hψ.exists_sum_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  refine SchwartzMap.hasSum_smulLeftCLM_of_sum_eq_one hψ.contDiff
    (B := fun i ↦ C i + 1) (fun t i y ↦ ?_) (fun R ↦ ?_) f
  · have hs (j : ℕ) : ContDiffAt ℝ i (ψ j) y := ((hψ.contDiff j).of_le (mod_cast le_top)).contDiffAt
    rw [fun_iteratedFDeriv_sub_apply (ContDiffAt.sum fun j _ ↦ hs j) contDiffAt_const,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ hs j]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (hC i t y)) ?_)
    rcases i with _ | i
    · simp
    · simp [iteratedFDeriv_succ_const]
  · -- Below `‖y‖ < R`, only the pieces with `2^j a < 1 + R` are active.
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 + R) / a) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ ha] at hN
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with t ht y hy
    refine (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique (hψ.hasSum y)
    by_contra h
    have hj : N ≤ j := by simpa using fun h ↦ hj (ht h)
    have : 2 ^ N * a ≤ 2 ^ j * a := by gcongr; exact one_le_two
    linarith [(hab j y h).2]

namespace IsDyadicTelescope

variable [ProperSpace E] {χ : E → ℝ} {ρ R : ℝ}

/-- The cutoff function of a dyadic partition, as a complex Schwartz function. -/
noncomputable def toSchwartzMap (h : IsDyadicTelescope χ ρ R ψ) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ ↦ (χ ξ : ℂ))
    (h.hasCompactSupport.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp h.contDiff)

@[simp]
theorem toSchwartzMap_apply (h : IsDyadicTelescope χ ρ R ψ) (ξ : E) :
    h.toSchwartzMap ξ = (χ ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

/-- The Schwartz function of the cutoff is supported in the ball of radius `R`. -/
theorem support_toSchwartzMap_subset (h : IsDyadicTelescope χ ρ R ψ) :
    Function.support h.toSchwartzMap ⊆ closedBall 0 R := fun ξ hξ ↦
  h.support_subset fun h0 ↦ hξ (by rw [toSchwartzMap_apply, h0, Complex.ofReal_zero])

end IsDyadicTelescope

end TauCeti
