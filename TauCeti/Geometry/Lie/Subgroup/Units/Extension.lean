/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.Units.Inclusion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth functions on a linear group as restrictions of smooth functions

Let `R` be a finite-dimensional real normed algebra and `G` a subgroup of `Rˣ` which is a Lie group
for its subspace topology, for example a closed subgroup with the Lie group structure of the
closed-subgroup theorem. There are two ways to say that a function `f` on `G` is `C^k` (for
`k : ℕ∞`): that it is the restriction of a `C^k` function on the open set of units (or on the whole
vector space `R`), or that it is `C^k` on the Lie group `G`. This file shows that `C^k` functions
on `G` are always the restrictions of functions `C^k` on the units of `R`, and that they are the
restrictions of globally `C^k` functions on `R` when the support of `f` has closed image in `R`,
so in particular when `G` is closed in `R` and when `f` has compact support.

Some condition is needed for global extension to `R`: on `ℝˣ` the function `x ↦ x⁻¹` is smooth,
but it is not the restriction of a continuous function on `ℝ`.

## Main results

* `Subgroup.exists_contDiffOn_extension_iff_contMDiff`: a function on `G` is the restriction of a
  `C^k` function on the units of `R` if and only if it is `C^k` on `G`.
* `Subgroup.exists_contDiff_extension_iff_contMDiff`: a function on `G` with support closed in `R`
  is the restriction of a globally `C^k` function on `R` if and only if it is `C^k` on `G`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 5.34
  (extension of smooth functions from properly embedded submanifolds).
-/

public section

open Set Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **`C^k` functions on a linear group as restrictions from `Rˣ`.** Let `G` be a subgroup of
`Rˣ`, for a finite-dimensional real algebra `R`, with any Lie group structure for its subspace
topology. A function on `G` is the restriction of a function on `R` which is `C^k` on the open set
of units if and only if it is `C^k` on the Lie group `G`. Unlike
`Subgroup.exists_contDiff_extension_iff_contMDiff`, no closed-support hypothesis is needed. -/
theorem exists_contDiffOn_extension_iff_contMDiff (G : Subgroup Rˣ) (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G] {k : ℕ∞} {f : G → V} :
    (∃ F : R → V, ContDiffOn ℝ k F (range Units.val) ∧ ∀ g : G, F ((g : Rˣ) : R) = f g) ↔
      ContMDiff I 𝓘(ℝ, V) k f := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  refine ⟨fun ⟨F, hF, hFf⟩ ↦
    (hF.contMDiffOn.comp_contMDiff ((G.contMDiff_unitsVal_subtypeVal I).of_le
      (by exact_mod_cast le_top)) fun g ↦ mem_range_self g.val).congr fun g ↦ (hFf g).symm,
    fun hf ↦ ?_⟩
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have hG : IsClosed (G : Set Rˣ) := G.isClosed_of_weaklyLocallyCompactSpace
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, R)) hG
  have hid := @contMDiff_of_continuous_monoidHom _ _ _ _ _ _ G _ d.chartedSpace _ _ _ _ _ _ I G _
    ‹_› _ d.finiteDimensional _ d.lieGroup _ _ _ _ (MonoidHom.id G) continuous_id
  let _ : ChartedSpace _ G := d.chartedSpace
  have : LocallyCompactSpace Rˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hsub := d.isSmoothEmbedding_subtypeVal.of_le (show (k : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  obtain ⟨F₁, hF₁, hF₁f⟩ := hsub.exists_contMDiff_extension_of_isClosed_range
    (by simpa using hG) (hf.comp (hid.of_le (by exact_mod_cast le_top)))
  refine ⟨F₁ ∘ (Units.isOpenEmbedding_val.toOpenPartialHomeomorph Units.val).symm,
    (hF₁.comp_contMDiffOn (contMDiffOn_isOpenEmbedding_symm Units.isOpenEmbedding_val)).contDiffOn,
    fun g ↦ ?_⟩
  change F₁ ((Units.isOpenEmbedding_val.toOpenPartialHomeomorph Units.val).symm
    (Units.isOpenEmbedding_val.toOpenPartialHomeomorph Units.val g.val)) = f g
  rw [(Units.isOpenEmbedding_val.toOpenPartialHomeomorph Units.val).left_inv (mem_univ g.val)]
  exact congrFun hF₁f g

/-- **Smooth functions on a linear group.** Let `G` be a subgroup of `Rˣ`, for a finite-dimensional
real algebra `R`, with any Lie group structure for its subspace topology. A function on `G` whose
topological support has closed image in `R` is the restriction of a `C^k` function on `R` if and
only if it is `C^k` on the Lie group `G`. The support condition holds for every function if `G` is
closed in `R`, and for the functions with compact support in general. -/
theorem exists_contDiff_extension_iff_contMDiff (G : Subgroup Rˣ) (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G] {k : ℕ∞} {f : G → V}
    (hf : IsClosed ((fun g : G ↦ ((g : Rˣ) : R)) '' tsupport f)) :
    (∃ F : R → V, ContDiff ℝ k F ∧ ∀ g : G, F ((g : Rˣ) : R) = f g) ↔
      ContMDiff I 𝓘(ℝ, V) k f := by
  refine ⟨fun ⟨F, hF, hFf⟩ ↦
    (G.exists_contDiffOn_extension_iff_contMDiff I).1 ⟨F, hF.contDiffOn, hFf⟩,
    fun h ↦ ?_⟩
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  obtain ⟨F₀, hF₀, hF₀f⟩ := (G.exists_contDiffOn_extension_iff_contMDiff I).2 h
  obtain ⟨F, hF, -, hsupp, heq⟩ := hF₀.exists_contDiff_eventuallyEq_on_isClosed hf
    Units.isOpenEmbedding_val.isOpen_range (by rintro _ ⟨g, -, rfl⟩; exact mem_range_self g.val)
  refine ⟨F, hF, fun g ↦ ?_⟩
  by_cases hg : g ∈ tsupport f
  · exact (heq _ ⟨g, hg, rfl⟩).eq_of_nhds.trans (hF₀f g)
  · have h0 : f g = 0 := image_eq_zero_of_notMem_tsupport hg
    have hF0 : F ((g : Rˣ) : R) = 0 := by
      by_contra hne
      exact hsupp hne (by rw [hF₀f g, h0])
    exact hF0.trans h0.symm

end Subgroup
