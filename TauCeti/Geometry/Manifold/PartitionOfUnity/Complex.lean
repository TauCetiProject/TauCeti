/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Complex partitions of unity with cutoffs on σ-compact manifolds

A Hausdorff σ-compact manifold modelled on a finite-dimensional real space has a locally finite
family of compact sets `Bᵢ`, smooth complex-valued functions `gᵢ` with real values adding up to `1`
everywhere, and smooth functions `hᵢ` equal to `1` on the supports of the `gᵢ`, with `gᵢ` and `hᵢ`
supported in `Bᵢ` (`TauCeti.exists_locallyFinite_finsum_complex_eq_one`). Such data split an
operator `P` on complex-valued sections into the compactly supported pieces `u ↦ gᵢ P (gⱼ u)`,
whose transposes and formal adjoints are then assembled over the locally finite family `(Bᵢ)`.

The sets `Bᵢ` are the closures of the supports of a smooth bump covering
(`SmoothBumpCovering.exists_isSubordinate`), the `gᵢ` a smooth partition of unity subordinate to
these supports, and the `hᵢ` cutoffs around the compact supports of the `gᵢ`
(`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`).
-/

public section

open Function Set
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
  -- The supports of a smooth bump covering form a locally finite open cover by sets with compact
  -- closures `Bᵢ`. Take a smooth partition of unity `fᵢ` subordinate to it, and cutoffs `σᵢ`
  -- equal to `1` on the supports of the `fᵢ`, supported in the same open sets.
  obtain ⟨ι, b, -⟩ := SmoothBumpCovering.exists_isSubordinate I (M := M) isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ Filter.univ_mem
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i ↦ support (b i)) (fun i ↦ (b i).isOpen_support)
    fun x _ ↦ mem_iUnion.2 ⟨_, b.mem_support_ind x (mem_univ x)⟩
  have hfc (i : ι) : IsCompact (tsupport (f i)) :=
    (b i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      ((hf i).trans subset_closure)
  have hσ (i : ι) : ∃ σ : C^∞⟮I, M; ℝ⟯, (∀ x ∈ tsupport (f i), σ x = 1) ∧
      tsupport σ ⊆ support (b i) :=
    let ⟨σ, hσ, hσ1, _, hσb, _⟩ :=
      (hfc i).exists_contMDiff_one_nhds_tsupport_subset I (b i).isOpen_support (hf i)
    ⟨⟨σ, hσ⟩, fun x hx ↦ hσ1.self_of_nhdsSet x hx, hσb⟩
  choose σ hσ1 hσb using hσ
  refine ⟨ι, fun i ↦ ContMDiffMap.ofReal (f i), fun i ↦ ContMDiffMap.ofReal (σ i),
    fun i ↦ tsupport (b i), fun i ↦ (b i).hasCompactSupport.isCompact, b.locallyFinite.closure,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i x ↦ by simp, fun x ↦ ?_⟩
  · rw [ContMDiffMap.tsupport_ofReal]
    exact (hf i).trans subset_closure
  · rw [ContMDiffMap.tsupport_ofReal]
    exact (hσb i).trans subset_closure
  · rw [mul_comm]
    refine ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one fun x hx ↦ hσ1 i x (subset_closure ?_)
    rwa [ContMDiffMap.support_ofReal] at hx
  · simp only [ContMDiffMap.ofReal_apply]
    rw [← Complex.ofReal_one, ← f.sum_eq_one (mem_univ x)]
    exact (map_finsum Complex.ofRealHom (f.locallyFinite.point_finite x)).symm

end TauCeti
