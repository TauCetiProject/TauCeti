/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# UMD bounds under isomorphisms

A continuous linear equivalence transports an admissible finite Paley–Walsh bound at a cost
of at most the product of its operator norm and the operator norm of its inverse. The same
estimate holds for the optimal extended constant, including infinite constants and fibres
with zero seminorm. In particular, finiteness of the constant is an isomorphic invariant.

These estimates allow comparison of UMD constants by changing the norm of the fibre, for
example when comparing finite-dimensional sequence spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ContinuousLinearEquiv

open TauCeti TauCeti.UMD

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear equivalence transports an admissible cube bound, with loss at most
the product of the norms of the equivalence and its inverse. -/
theorem cubeBound (T : E ≃L[𝕜] G) {p : ℝ≥0∞} {C : ℝ≥0} (h : CubeBound 𝕜 E p C) :
    CubeBound 𝕜 G p (‖T.toContinuousLinearMap‖₊ * C * ‖T.symm.toContinuousLinearMap‖₊) := by
  apply cubeBound_iff.mpr
  intro n v c hc
  have hmap (a : (k : ℕ) → (Fin k → Bool) → G) :
      (fun e ↦ T (paleyWalshCube 0 (fun k b ↦ T.symm (a k b)) n e)) =
        paleyWalshCube 0 a n := by
    funext e
    simp only [map_paleyWalshCube, map_zero, apply_symm_apply]
  have htest := cubeBound_iff.mp h n (fun k b ↦ T.symm (v k b)) c hc
  simp_rw [← T.symm.map_smul] at htest
  calc
    _ = eLpNorm (fun e ↦ T (paleyWalshCube 0
        (fun k b ↦ T.symm (c k • v k b)) n e)) p (uniformOn Set.univ) := by rw [hmap]
    _ ≤ ‖T.toContinuousLinearMap‖ₑ * eLpNorm (paleyWalshCube 0
        (fun k b ↦ T.symm (c k • v k b)) n) p (uniformOn Set.univ) :=
      T.toContinuousLinearMap.eLpNorm_comp_le
    _ ≤ ‖T.toContinuousLinearMap‖ₑ *
        (C * eLpNorm (paleyWalshCube 0 (fun k b ↦ T.symm (v k b)) n)
          p (uniformOn Set.univ)) := by gcongr
    _ ≤ ‖T.toContinuousLinearMap‖ₑ *
        (C * (‖T.symm.toContinuousLinearMap‖ₑ *
          eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ))) := by
      gcongr
      simpa only [map_paleyWalshCube, T.symm.toContinuousLinearMap.map_zero, coe_apply] using
        (T.symm.toContinuousLinearMap.eLpNorm_comp_le
          (u := paleyWalshCube 0 v n) (p := p) (μ := uniformOn Set.univ))
    _ = _ := by simp [eNorm_eq_nnNorm, mul_assoc]

/-- The optimal cube constant increases by at most the distortion of a continuous linear
equivalence. The estimate includes infinite constants and zero-seminorm spaces. -/
theorem beta_le_mul (T : E ≃L[𝕜] G) (p : ℝ≥0∞) :
    beta 𝕜 G p ≤ (‖T.toContinuousLinearMap‖ₑ * ‖T.symm.toContinuousLinearMap‖ₑ) *
      beta 𝕜 E p := by
  rcases TopologicalSpace.indiscrete_or_nontrivial E with hE | hE
  · let := hE
    let := T.toHomeomorph.indiscreteTopology
    simp
  let := hE
  have hprod : (1 : ℝ≥0∞) ≤
      ‖T.symm.toContinuousLinearMap‖ₑ * ‖T.toContinuousLinearMap‖ₑ := by
    simpa only [T.coe_symm_comp_coe, eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_id,
      ENNReal.coe_one] using
      T.symm.toContinuousLinearMap.opENorm_comp_le T.toContinuousLinearMap
  have hne := mul_ne_zero_iff.mp (ne_zero_of_lt (zero_lt_one.trans_le hprod))
  by_cases hfin : beta 𝕜 E p = ∞
  · simp [hfin, hne.1, hne.2]
  have hbound := (T.cubeBound (cubeBound_beta_toNNReal hfin)).beta_le
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin, ← eNorm_eq_nnNorm,
    mul_assoc, mul_left_comm, mul_comm] using hbound

/-- Finiteness of the optimal cube constant is invariant under continuous linear equivalence. -/
theorem beta_ne_top_iff (T : E ≃L[𝕜] G) (p : ℝ≥0∞) :
    beta 𝕜 E p ≠ ∞ ↔ beta 𝕜 G p ≠ ∞ := by
  simp_rw [UMD.beta_ne_top_iff]
  exact ⟨fun ⟨C, h⟩ ↦ ⟨_, T.cubeBound h⟩, fun ⟨C, h⟩ ↦ ⟨_, T.symm.cubeBound h⟩⟩

end ContinuousLinearEquiv
