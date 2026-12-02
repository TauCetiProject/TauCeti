/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Derivative bounds from uniform convergence

Uniform convergence of derivatives through a finite order to continuous limits on a compact
set gives one eventual bound on all those derivatives there.
-/

public section

open Filter Set
open scoped ContDiff

/-- If the derivatives through order `k` converge uniformly on a compact set to continuous
limits, then they are eventually bounded there by a common constant. -/
theorem IsCompact.exists_eventually_norm_iteratedFDeriv_le_of_tendstoUniformlyOn
    {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {f : ι → X → Y} {f₀ : X → Y} {l : Filter ι} {K : Set X} {k : ℕ}
    (hK : IsCompact K) (hf₀ : ∀ j ≤ k, ContinuousOn (iteratedFDeriv 𝕜 j f₀) K)
    (hf : ∀ j ≤ k, TendstoUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 j (f i))
      (iteratedFDeriv 𝕜 j f₀) l K) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv 𝕜 j (f i) x‖ ≤ C := by
  have hbound (j : Fin (k + 1)) : ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ K,
      ‖iteratedFDeriv 𝕜 (j : ℕ) (f i) x‖ ≤ C := by
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
    exact hK.exists_eventually_forall_norm_le_of_tendstoUniformlyOn (hf₀ j hj)
      continuous_snd (hf j hj)
  choose C hC using hbound
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C, (eventually_all.mpr hC).mono ?_⟩
  intro i hi j hj x hx
  let a : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hi a x hx).trans (Finset.le_sup' C (Finset.mem_univ a))
