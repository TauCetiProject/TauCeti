/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Uniform derivative bounds for families of maps

Uniform convergence of derivatives through a finite order to continuous limits on a compact
set gives one eventual bound on all those derivatives there
(`IsCompact.exists_eventually_norm_iteratedFDeriv_le_of_tendstoUniformlyOn`).

A family of maps `f p` that is jointly `C^n` near `C ×ˢ K`, for compact sets `C` and `K`, and
vanishes off `K` has derivatives through order `n` bounded on the whole space, uniformly in `p ∈ C`
(`ContDiffOn.exists_nonneg_bound_iteratedFDeriv_uncurry_of_forall_notMem`).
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

/-- **Uniform derivative bounds for a compact family of compactly supported maps.** Let `f p` be
maps depending on a parameter `p`, jointly `C^n` in `(p, x)` on an open set `W` containing `C ×ˢ K`
for compact sets `C` and `K`. If `f p` vanishes off `K` for every `p ∈ C`, then the derivatives of
`f p` of order at most `n` are bounded on the whole space by one nonnegative constant, uniformly in
`p ∈ C`. -/
theorem ContDiffOn.exists_nonneg_bound_iteratedFDeriv_uncurry_of_forall_notMem
    {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : P → E → F} {W : Set (P × E)} {C : Set P} {K : Set E} {n : ℕ}
    (hf : ContDiffOn 𝕜 n (Function.uncurry f) W) (hW : IsOpen W) (hC : IsCompact C)
    (hK : IsCompact K) (hCKW : C ×ˢ K ⊆ W) (hfK : ∀ p ∈ C, ∀ x ∉ K, f p x = 0) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ C, ∀ j ≤ n, ∀ x, ‖iteratedFDeriv 𝕜 j (f p) x‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hf.exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen hW hC hK hCKW
  refine ⟨B, hB0, fun p hp j hj x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact (hB p hp x hx).2 j hj
  · rw [continuousAt_id.iteratedFDeriv_eq_zero_of_eventually_of_notMem_closure
      (.of_forall (hfK p hp)) j (by simpa only [id, hK.isClosed.closure_eq] using hx), norm_zero]
    exact hB0
