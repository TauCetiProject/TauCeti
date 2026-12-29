/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.EnlargedCutoff

/-!
# Complex partitions of unity with cutoffs on σ-compact manifolds

A Hausdorff σ-compact manifold modelled on a finite-dimensional real space has a locally finite
family of compact sets `Bᵢ`, smooth complex-valued functions `gᵢ` with real values adding up to `1`
everywhere, and smooth functions `hᵢ` equal to `1` near the supports of the `gᵢ`, with `gᵢ` and `hᵢ`
supported in `Bᵢ` (`TauCeti.exists_locallyFinite_finsum_complex_eq_one`). Such data split an
operator `P` on complex-valued sections into the compactly supported pieces `u ↦ gᵢ P (gⱼ u)`,
whose transposes and formal adjoints are then assembled over the locally finite family `(Bᵢ)`.

The `gᵢ` are a smooth partition of unity and the `hᵢ` cutoffs equal to `1` near its supports, with
compact and locally finite supports `Bᵢ`
(`TauCeti.exists_smoothPartitionOfUnity_cutoff_eq_one_nhds_tsupport`).

Multiplication by a smooth function `h` can be inserted next to a nonlocal operator `P` at the cost
of `g P (1 - h)`, and for a pseudodifferential operator this error is smoothing when `g` and `1 - h`
have disjoint *closed* supports, that is, when `h = 1` on a neighbourhood of the support of `g`. So
the cutoffs `hᵢ` above are equal to `1` on a neighbourhood of the support of `gᵢ`, and the file also
gives a compactly supported complex-valued smooth function equal to `1` near a compact set
(`IsCompact.exists_contMDiffMap_complex_one_nhds_hasCompactSupport`).
-/

public section

open Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable (I) in
/-- **Complex partitions of unity with cutoffs, supported in locally finite compact sets.** A
Hausdorff σ-compact manifold modelled on a finite-dimensional space has smooth complex-valued
functions `gᵢ` with real values adding up to `1` everywhere, and smooth functions `hᵢ` equal to `1`
on a neighbourhood of the support of `gᵢ`, so that `gᵢ hᵢ = gᵢ`, such that `gᵢ` and `hᵢ` are
supported in compact sets `Bᵢ` forming a locally finite family. -/
theorem exists_locallyFinite_finsum_complex_eq_one [IsManifold I ∞ M] [SigmaCompactSpace M] :
    ∃ (ι : Type u) (g h : ι → C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (B : ι → Set M),
      (∀ i, IsCompact (B i)) ∧ LocallyFinite B ∧ (∀ i, tsupport (g i) ⊆ B i) ∧
        (∀ i, tsupport (h i) ⊆ B i) ∧ (∀ i, g i * h i = g i) ∧
          (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (g i)), h i x = 1) ∧
            (∀ i x, starRingEnd ℂ (g i x) = g i x) ∧ ∀ x, ∑ᶠ i, g i x = 1 := by
  -- A smooth partition of unity `ρₓ` with cutoffs `θₓ` equal to `1` on its supports; take
  -- `Bₓ = supp θₓ`.
  obtain ⟨ρ, θ, hθ₁, hθc, -, hθf⟩ := exists_smoothPartitionOfUnity_cutoff_eq_one_nhds_tsupport I
    (U := fun _ : M ↦ univ) fun _ ↦ Filter.univ_mem
  refine ⟨M, fun i ↦ ContMDiffMap.ofReal (ρ i), fun i ↦ ContMDiffMap.ofReal (θ i),
    fun i ↦ tsupport (θ i), fun i ↦ (hθc i).isCompact, hθf, fun i ↦ ?_,
    fun i ↦ (ContMDiffMap.tsupport_ofReal _).subset, fun i ↦ ?_, fun i ↦ ?_, fun i x ↦ by simp,
    fun x ↦ ?_⟩
  · rw [ContMDiffMap.tsupport_ofReal]
    exact fun y hy ↦ subset_tsupport _ (by simp [(hθ₁ i).self_of_nhdsSet y hy])
  · rw [mul_comm]
    refine ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one fun x hx ↦
      (hθ₁ i).self_of_nhdsSet x (subset_closure ?_)
    rwa [ContMDiffMap.support_ofReal] at hx
  · rw [ContMDiffMap.tsupport_ofReal]
    exact (hθ₁ i).mono fun x hx ↦ by simp [hx]
  · simp only [ContMDiffMap.ofReal_apply]
    rw [← Complex.ofReal_one, ← ρ.sum_eq_one (mem_univ x)]
    exact (map_finsum Complex.ofRealHom (ρ.locallyFinite.point_finite x)).symm

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **A complex-valued smooth cutoff around a compact set.** A compact subset `K` of a Hausdorff
manifold modelled on a finite-dimensional space has a smooth compactly supported function
`χ : C^∞(M, ℂ)` equal to `1` on a neighbourhood of `K`. -/
theorem IsCompact.exists_contMDiffMap_complex_one_nhds_hasCompactSupport {K : Set M}
    (hK : IsCompact K) :
    ∃ χ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨χ, hχ, h1⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport I
  exact ⟨ContMDiffMap.ofReal χ, ContMDiffMap.hasCompactSupport_ofReal.2 hχ,
    h1.mono fun x hx ↦ by simp [hx]⟩
