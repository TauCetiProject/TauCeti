/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.PartitionOfUnity.EnlargedCutoff

/-!
# Complex partitions of unity with cutoffs on σ-compact manifolds

A Hausdorff σ-compact manifold modelled on a finite-dimensional real space has a locally finite
family of compact sets `Bᵢ`, smooth complex-valued functions `gᵢ` with real values adding up to `1`
everywhere, and smooth functions `hᵢ` equal to `1` on the supports of the `gᵢ`, with `gᵢ` and `hᵢ`
supported in `Bᵢ` (`TauCeti.exists_locallyFinite_finsum_complex_eq_one`). Such data split an
operator `P` on complex-valued sections into the compactly supported pieces `u ↦ gᵢ P (gⱼ u)`,
whose transposes and formal adjoints are then assembled over the locally finite family `(Bᵢ)`.

The `gᵢ` are a smooth partition of unity and the `hᵢ` cutoffs equal to `1` on its supports, with
compact and locally finite supports `Bᵢ`
(`TauCeti.exists_smoothPartitionOfUnity_cutoff_eq_one_on_tsupport`).
-/

public section

open Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable (I) in
/-- **Complex partitions of unity with cutoffs, supported in locally finite compact sets.** A
Hausdorff σ-compact manifold modelled on a finite-dimensional space has smooth complex-valued
functions `gᵢ` with real values adding up to `1` everywhere, and smooth functions `hᵢ` with
`gᵢ hᵢ = gᵢ`, such that `gᵢ` and `hᵢ` are supported in compact sets `Bᵢ` forming a locally finite
family. -/
theorem exists_locallyFinite_finsum_complex_eq_one [IsManifold I ∞ M] [SigmaCompactSpace M] :
    ∃ (ι : Type u) (g h : ι → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (B : ι → Set M),
      (∀ i, IsCompact (B i)) ∧ LocallyFinite B ∧ (∀ i, tsupport (g i) ⊆ B i) ∧
        (∀ i, tsupport (h i) ⊆ B i) ∧ (∀ i, g i * h i = g i) ∧
          (∀ i x, starRingEnd ℂ (g i x) = g i x) ∧ ∀ x, ∑ᶠ i, g i x = 1 := by
  -- A smooth partition of unity `ρₓ` with cutoffs `θₓ` equal to `1` on its supports; take
  -- `Bₓ = supp θₓ`.
  obtain ⟨ρ, θ, hθ₁, hθc, -, hθf⟩ := exists_smoothPartitionOfUnity_cutoff_eq_one_on_tsupport I
    (U := fun _ : M ↦ univ) fun _ ↦ Filter.univ_mem
  refine ⟨M, fun i ↦ ContMDiffMap.ofReal (ρ i), fun i ↦ ContMDiffMap.ofReal (θ i),
    fun i ↦ tsupport (θ i), fun i ↦ (hθc i).isCompact, hθf, fun i ↦ ?_,
    fun i ↦ (ContMDiffMap.tsupport_ofReal _).subset, fun i ↦ ?_, fun i x ↦ by simp, fun x ↦ ?_⟩
  · rw [ContMDiffMap.tsupport_ofReal]
    exact fun y hy ↦ subset_tsupport _ (by simp [hθ₁ i y hy])
  · rw [mul_comm]
    refine ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one fun x hx ↦ hθ₁ i x (subset_closure ?_)
    rwa [ContMDiffMap.support_ofReal] at hx
  · simp only [ContMDiffMap.ofReal_apply]
    rw [← Complex.ofReal_one, ← ρ.sum_eq_one (mem_univ x)]
    exact (map_finsum Complex.ofRealHom (ρ.locallyFinite.point_finite x)).symm

end TauCeti
