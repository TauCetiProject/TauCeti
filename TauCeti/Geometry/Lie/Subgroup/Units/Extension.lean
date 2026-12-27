/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

import TauCeti.Analysis.Calculus.ContDiff.Gluing
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth functions on a linear group as restrictions of smooth functions

Let `R` be a finite-dimensional real normed algebra and `G` a subgroup of `Rˣ` which is a Lie group
for its subspace topology, for example a closed subgroup with the Lie group structure of the
closed-subgroup theorem. There are two ways to say that a function `f` on `G` is smooth: that it is
the restriction of a smooth function on the vector space `R`, or that it is smooth on the Lie group
`G`. This file shows that they agree when the support of `f` is closed in `R`, so in particular when
`G` is closed in `R` and when `f` has compact support.

Some condition is needed: on `ℝˣ` the function `x ↦ x⁻¹` is smooth, but it is not the restriction of
a continuous function on `ℝ`.

## Main results

* `Subgroup.contMDiff_unitsVal_subtypeVal`: the inclusion of `G` in `R` is smooth.
* `Subgroup.exists_contDiff_extension_iff_contMDiff`: a function on `G` with support closed in `R`
  is the restriction of a smooth function on `R` if and only if it is smooth on `G`.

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
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Subgroup Rˣ) [ChartedSpace H G] [LieGroup I ∞ G]

/-- The inclusion in `R` of a subgroup of `Rˣ` is smooth, for every Lie group structure on the
subgroup with its subspace topology. -/
theorem contMDiff_unitsVal_subtypeVal : ContMDiff I 𝓘(ℝ, R) ∞ fun g : G ↦ ((g : Rˣ) : R) :=
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  (Units.contMDiff_val (𝕜 := ℝ)).comp
    (contMDiff_of_continuous_monoidHom G.subtype continuous_subtypeVal)

variable {G}

omit [LieGroup I ∞ G] in
include I in
/-- A subgroup of `Rˣ` which is a finite-dimensional manifold for its subspace topology is
closed. -/
private theorem isClosed_of_chartedSpace :
    IsClosed (G : Set Rˣ) :=
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  Subgroup.isClosed_of_weaklyLocallyCompactSpace G

/-- A smooth function `f` on `G` has a smooth local extension to `R` near every point of `G`. -/
private theorem exists_contDiffOn_of_contMDiff {f : G → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (g : G) :
    ∃ W : Set R, IsOpen W ∧ ((g : Rˣ) : R) ∈ W ∧ ∃ F : R → V, ContDiffOn ℝ ∞ F W ∧
      ∀ x : G, ((x : Rˣ) : R) ∈ W → F ((x : Rˣ) : R) = f x := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  -- `G` is embedded in `R` for the closed-subgroup structure `d`, and the identity of `G` is smooth
  -- from `d` to the given structure, being a continuous homomorphism
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, R)) (isClosed_of_chartedSpace (G := G) I)
  have hid := @contMDiff_of_continuous_monoidHom _ _ _ _ _ _ G _ d.chartedSpace _ _ _ _ _ _ I G _
    ‹_› _ d.finiteDimensional _ d.lieGroup _ _ _ _ (MonoidHom.id G) continuous_id
  let _ : ChartedSpace _ G := d.chartedSpace
  have hd := d.isSmoothEmbedding_unitsVal_subtypeVal
  obtain ⟨W, hW, hgW, r, hr, hrG⟩ :=
    (hd.isImmersion.isImmersionAt g).exists_contMDiffOn_retraction hd.isEmbedding
  exact ⟨W, hW, hgW, f ∘ r, ((ContMDiff.comp (I' := I) hf hid).comp_contMDiffOn hr).contDiffOn,
    fun x hx ↦ congrArg f (hrG x hx)⟩

/-- **Smooth functions on a linear group.** Let `G` be a subgroup of `Rˣ`, for a finite-dimensional
real algebra `R`, with any Lie group structure for its subspace topology. A function on `G` whose
topological support has closed image in `R` is the restriction of a smooth function on `R` if and
only if it is smooth on the Lie group `G`. The support condition holds for every function if `G` is
closed in `R`, and for the functions with compact support in general. -/
theorem exists_contDiff_extension_iff_contMDiff {f : G → V}
    (hf : IsClosed ((fun g : G ↦ ((g : Rˣ) : R)) '' tsupport f)) :
    (∃ F : R → V, ContDiff ℝ ∞ F ∧ ∀ g : G, F ((g : Rˣ) : R) = f g) ↔
      ContMDiff I 𝓘(ℝ, V) ∞ f := by
  refine ⟨fun ⟨F, hF, hFf⟩ ↦
    (hF.contMDiff.comp (contMDiff_unitsVal_subtypeVal I G)).congr fun g ↦ (hFf g).symm,
    fun h ↦ ?_⟩
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  set ι : G → R := fun g ↦ ((g : Rˣ) : R)
  have hι : Function.Injective ι := Units.val_injective.comp Subtype.val_injective
  have hf₀ (x : G) : Function.extend ι f 0 (ι x) = f x := hι.extend_apply f 0 x
  -- Extend `f` by zero to the closed set `D` of the elements of `G` and the non-units of `R`.
  let D : Set R := (Units.val '' (G : Set Rˣ)ᶜ)ᶜ
  have hD : IsClosed D := (Units.isOpenEmbedding_val.isOpenMap _
    (isClosed_of_chartedSpace (G := G) I).isOpen_compl).isClosed_compl
  obtain ⟨F, hF, hFf⟩ := exists_contDiffOn_eqOn_inter_of_locally (n := ⊤)
    (f := Function.extend ι f 0) isOpen_univ hD fun a _ ↦ by
      by_cases ha : a ∈ ι '' tsupport f
      · -- near a point of the support, among the units, use a local extension
        obtain ⟨g, -, rfl⟩ := ha
        obtain ⟨W, hW, hgW, F, hF, hFf⟩ := exists_contDiffOn_of_contMDiff I h g
        refine ⟨W ∩ range Units.val,
          (hW.inter Units.isOpenEmbedding_val.isOpen_range).mem_nhds ⟨hgW, g.val, rfl⟩,
          F, hF.mono inter_subset_left, ?_⟩
        rintro _ ⟨⟨hxW, x, rfl⟩, hxD⟩
        have hxG : x ∈ G := by_contra fun hx ↦ hxD ⟨x, hx, rfl⟩
        exact (hFf ⟨x, hxG⟩ hxW).trans (hf₀ ⟨x, hxG⟩).symm
      · -- away from the support the extension by zero vanishes
        refine ⟨_, hf.isOpen_compl.mem_nhds ha, 0, contDiffOn_const, fun x hx ↦ ?_⟩
        by_cases hxι : ∃ y, ι y = x
        · obtain ⟨y, rfl⟩ := hxι
          rw [hf₀, image_eq_zero_of_notMem_tsupport fun hy ↦ hx.1 ⟨y, hy, rfl⟩, Pi.zero_apply]
        · rw [Function.extend_apply' _ _ _ hxι]
  refine ⟨F, contDiffOn_univ.1 hF, fun g ↦ (hFf ⟨trivial, ?_⟩).trans (hf₀ g)⟩
  rintro ⟨x, hx, hxg⟩
  exact hx (Units.ext hxg ▸ g.property)

end Subgroup
