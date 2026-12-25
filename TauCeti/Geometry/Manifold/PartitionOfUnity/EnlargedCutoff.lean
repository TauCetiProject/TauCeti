/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Partitions of unity with enlarged cutoffs

On a Hausdorff σ-compact manifold modelled on a finite-dimensional space, not necessarily compact,
every choice of neighbourhoods `U x` of the points `x` carries a smooth partition of unity `ρ`
together with smooth cutoffs `θ x` equal to `1` on the support of `ρ x`, whose supports are compact,
contained in `U x` and still form a locally finite family
(`TauCeti.exists_smoothPartitionOfUnity_cutoff_eq_one_on_tsupport`).

Such cutoffs patch properly supported operators: if `P x` is an operator over `U x`, the pieces
`θ x · P x (θ x ·)` have locally finite sum, and `ρ x θ x = ρ x`.
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]

/-- **A partition of unity with enlarged cutoffs.** Let `U x` be a neighbourhood of `x` for every
point `x` of a Hausdorff σ-compact manifold modelled on a finite-dimensional space. There are a
smooth partition of unity `ρ` and smooth functions `θ x` equal to `1` on the support of `ρ x`, whose
supports are compact, contained in `U x` and form a locally finite family. -/
theorem exists_smoothPartitionOfUnity_cutoff_eq_one_on_tsupport {U : M → Set M}
    (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ρ : SmoothPartitionOfUnity M I M) (θ : M → C^∞⟮I, M; ℝ⟯),
      (∀ x, ∀ y ∈ tsupport (ρ x), θ x y = 1) ∧ (∀ x, HasCompactSupport (θ x)) ∧
        (∀ x, tsupport (θ x) ⊆ U x) ∧ LocallyFinite fun x ↦ tsupport (θ x) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  -- Relatively compact open neighbourhoods `u x` of the points, inside the interiors of the `U x`,
  -- refined to a locally finite open cover `v`.
  choose u hu hxu huU huc using fun x : M ↦ exists_open_between_and_isCompact_closure
    isCompact_singleton isOpen_interior
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hU x)))
  obtain ⟨v, hv, hvU, hvf, hvu⟩ :=
    precise_refinement u hu (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, hxu x rfl⟩)
  -- A partition of unity subordinate to `v`, and cutoffs around its supports inside `v x`.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ v hv hvU.ge
  have hρc (x : M) : IsCompact (tsupport (ρ x)) :=
    (huc x).of_isClosed_subset (isClosed_tsupport _)
      ((hρ x).trans ((hvu x).trans subset_closure))
  choose θ hθ hθ₁ hθc hθv _ using fun x ↦
    (hρc x).exists_contMDiff_one_nhds_tsupport_subset I (hv x) (hρ x)
  exact ⟨ρ, fun x ↦ ⟨θ x, hθ x⟩, fun x y hy ↦ (hθ₁ x).self_of_nhdsSet y hy, hθc,
    fun x ↦ (hθv x).trans ((hvu x).trans (subset_closure.trans ((huU x).trans interior_subset))),
    hvf.subset hθv⟩

end TauCeti
