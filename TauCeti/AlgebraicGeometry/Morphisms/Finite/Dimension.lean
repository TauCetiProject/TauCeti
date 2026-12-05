/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Finite morphisms and Krull dimension

A finite morphism to an irreducible scheme of finite dimension is dominant, hence surjective, as
soon as its source has dimension at least that of the target: its image is closed, and the source
has dimension at most that of its image, which would otherwise be a proper closed subset of
strictly smaller dimension.

In the other direction, a proper generalizing morphism to an irreducible scheme locally of finite
type over a field is finite if the source has Krull dimension at most that of the target. The
source is locally of finite type over the field via composition with the proper morphism.

For proper flat morphisms, the criterion gives finiteness from a dimension bound. In particular,
a surjective homomorphism between abelian varieties of equal dimension is an isogeny, since such
homomorphisms are proper and flat.

## References

* [Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS).
* The dominance criterion is adapted from QPainleve (Apache-2.0),
  [`Morphisms/Finite.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Morphisms/Finite.lean).
-/

public section

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A proper generalizing morphism to an irreducible scheme locally of finite type over a field
is finite if the source has Krull dimension at most that of the target. -/
theorem isFinite_of_generalizingMap_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IrreducibleSpace Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [IsProper f] (hf : GeneralizingMap f)
    (hdim : topologicalKrullDim X ≤ topologicalKrullDim Y) : IsFinite f := by
  let : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hX : LocallyOfFiniteType (X ↘ Spec (.of k)) := by
    rw [← comp_over f (Spec (.of k))]
    infer_instance
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦
    TauCeti.AlgebraicGeometry.finite_preimage_singleton_of_height_eq k f y fun x hx ↦
      hx ▸ (f.height_apply_eq_of_isClosedMap_of_generalizingMap k f.isClosedMap hf hdim x).symm
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- **A finite morphism onto a target of no larger dimension is dominant.** A finite morphism to
an irreducible scheme of finite Krull dimension is dominant if the source has Krull dimension at
least that of the target. -/
theorem isDominant_of_isFinite_of_topologicalKrullDim_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [IrreducibleSpace Y] (hY : topologicalKrullDim Y ≠ ⊤)
    (hXY : topologicalKrullDim Y ≤ topologicalKrullDim X) : IsDominant f := by
  have hclosed := f.isClosedMap.isClosed_range
  -- The image `f.image` is the closed subscheme supported on the range of `f`, and `f` factors
  -- through it by a finite morphism.
  have : IsFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : IsFinite f.toImage := .of_comp f.toImage f.imageι
  have hdim : topologicalKrullDim (Set.range f) = topologicalKrullDim f.image := by
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion f.imageι,
      IdealSheafData.range_subschemeι,
      Hom.support_ker, hclosed.closure_eq]
  refine ⟨denseRange_iff_closure_range.mpr ?_⟩
  rw [hclosed.closure_eq]
  by_contra hproper
  have hlt := hclosed.topologicalKrullDim_lt hproper
    (ne_top_of_le_ne_top hY (topologicalKrullDim_subspace_le Y _))
  rw [hdim] at hlt
  exact (hXY.trans f.toImage.topologicalKrullDim_le).not_gt hlt

end AlgebraicGeometry.Scheme.Hom
