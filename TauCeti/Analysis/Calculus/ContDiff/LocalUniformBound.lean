/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Derivative bounds from locally uniform convergence

Convergence in finite differentiability order on an open set gives one eventual bound on
all derivatives through that order on each compact subset.
-/

public section

open Filter Set
open scoped ContDiff

/-- If the derivatives through order `k` converge locally uniformly on an open set, then they
are eventually bounded by a common constant on every compact subset. -/
theorem IsCompact.exists_eventually_norm_iteratedFDeriv_le_of_tendstoLocallyUniformlyOn
    {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {f : ι → X → Y} {f₀ : X → Y} {l : Filter ι} {K s : Set X} {k : ℕ}
    (hK : IsCompact K) (hKs : K ⊆ s) (hs : IsOpen s) (hf₀ : ContDiffOn 𝕜 k f₀ s)
    (hf : ∀ j ≤ k, TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 j (f i))
      (iteratedFDeriv 𝕜 j f₀) l s) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv 𝕜 j (f i) x‖ ≤ C := by
  have hbound (j : Fin (k + 1)) : ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ K,
      ‖iteratedFDeriv 𝕜 (j : ℕ) (f i) x‖ ≤ C := by
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hc : ContinuousOn (iteratedFDeriv 𝕜 (j : ℕ) f₀) K := fun x hx ↦
      ((hf₀.contDiffAt (hs.mem_nhds (hKs hx))).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj)).continuousWithinAt
    have huni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      ((hf j hj).mono hKs)
    exact hK.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hc continuous_snd huni
  choose C hC using hbound
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C, (eventually_all.mpr hC).mono ?_⟩
  intro i hi j hj x hx
  let a : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hi a x hx).trans (Finset.le_sup' C (Finset.mem_univ a))
