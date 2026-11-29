/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Scheme-theoretic images

This file contains general results about Mathlib's scheme-theoretic image construction.
The map onto the scheme-theoretic image is scheme-theoretically dominant. For a reduced source
the image is the reduced induced closed subscheme on the closure of the topological image, so a
reduced source gives a reduced image, and an integral source an integral image. For a
quasi-compact morphism the underlying set of the image is the closure of the topological image,
an irreducible source gives an irreducible image, and when the topological image is closed the
factorization is surjective on points.

## Main declarations

* `TauCeti.specTargetImageIdeal_specMap`: the ideal defining the image of a spectrum map is the
  kernel of the corresponding ring homomorphism.
* `AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range`: the kernel of a morphism
  from a reduced scheme is the vanishing ideal of the closure of its topological image.

## References

* The Stacks Project, Tag 01R5, especially Lemmas 29.6.3 and 29.6.7.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

open AlgebraicGeometry

universe u

variable {R S : CommRingCat.{u}}

/-- The ideal defining the scheme-theoretic image of a spectrum map is the kernel of the
corresponding ring homomorphism. -/
@[simp]
theorem specTargetImageIdeal_specMap (f : R ⟶ S) :
    specTargetImageIdeal (Spec.map f) = RingHom.ker f.hom := by
  rw [specTargetImageIdeal, Adjunction.homEquiv_symm_apply]
  -- The image ideal is phrased through the `Γ ⊣ Spec` adjunction. Normalize its recovered
  -- coordinate map to the explicit global-sections map before using naturality of `ΓSpecIso`.
  change RingHom.ker (((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom) = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact (Scheme.ΓSpecIso S).symm.commRingCatIsoToRingEquiv.map_eq_zero_iff

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

open Scheme.IdealSheafData in
/-- The kernel of a morphism from a reduced scheme is the vanishing ideal of the closure of its
topological image, so its scheme-theoretic image is the reduced induced closed subscheme on that
closure. No quasi-compactness is needed. -/
theorem ker_eq_vanishingIdeal_closure_range {X Y : Scheme.{u}} [IsReduced X] (f : X ⟶ Y) :
    f.ker = vanishingIdeal (.closure (Set.range f)) := by
  rw [← map_bot, ← X.nilradical_eq_bot, ← vanishingIdeal_top, map_vanishingIdeal,
    TopologicalSpace.Closeds.coe_top, Set.image_univ]

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The factorization through the scheme-theoretic image is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_toImage : IsSchemeTheoreticallyDominant f.toImage := by
  -- The closed subscheme of `f.image` cut out by `ker f.toImage` maps to `Y` by a closed
  -- immersion with kernel `ker f`, so its inclusion into `f.image` is an isomorphism.
  rw [isSchemeTheoreticallyDominant_iff, ← Scheme.isIso_subschemeι_iff_eq_bot]
  refine IsClosedImmersion.isIso_of_ker_eq (f.toImage.ker.subschemeι ≫ f.imageι) f.imageι _ rfl ?_
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.map_ker,
    f.toImage_imageι, Scheme.IdealSheafData.ker_subschemeι]

/-- The scheme-theoretic image of a morphism from a reduced scheme is reduced. -/
instance isReduced_image [IsReduced X] : IsReduced f.image := by
  rw [Scheme.Hom.image, f.ker_eq_vanishingIdeal_closure_range]
  infer_instance

/-- The scheme-theoretic image of a morphism from an integral scheme is integral. -/
instance isIntegral_image [IsIntegral X] : IsIntegral f.image := by
  rw [Scheme.Hom.image, f.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal ?_
  rw [TopologicalSpace.Closeds.coe_closure, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn).closure

variable [QuasiCompact f]

/-- The scheme-theoretic image of a quasi-compact morphism is supported on the closure of the
topological image. -/
theorem range_imageι : Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]

/-- The scheme-theoretic image of a quasi-compact morphism from an irreducible scheme is
irreducible. -/
instance irreducibleSpace_image [IrreducibleSpace X] : IrreducibleSpace f.image :=
  f.toImage.irreducibleSpace_of_isDominant

/-- If a quasi-compact morphism has closed topological image, its map to the
scheme-theoretic image is surjective. -/
theorem toImage_surjective_of_isClosed_range (h : IsClosed (Set.range f)) :
    Function.Surjective f.toImage := by
  apply (surjective_of_isDominant_of_isClosed_range f.toImage ?_).surj
  have h' := h.preimage f.imageι.continuous
  simpa only [← f.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    f.imageι.isEmbedding.injective.preimage_image] using h'

/-- A quasi-compact morphism covers its scheme-theoretic image exactly when its
topological image is closed. -/
theorem toImage_surjective_iff : Function.Surjective f.toImage ↔ IsClosed (Set.range f) := by
  refine ⟨fun h ↦ ?_, f.toImage_surjective_of_isClosed_range⟩
  rw [← f.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp, h.range_comp]
  exact f.imageι.isClosedEmbedding.isClosed_range

end AlgebraicGeometry.Scheme.Hom
