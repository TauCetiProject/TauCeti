/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.Affine
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Dimension and regularity at a rational point

For an augmentation `f : A →ₐ[k] k`, the `Module.finrank` of `ker(f) / ker(f)²` over `k`
equals the `Module.finrank` of the local ring's cotangent space over its native residue field.
When this local ring is Noetherian, this common value is its embedding dimension and bounds
its Krull dimension, with equality exactly when the local ring is regular. These statements
allow tangent-space calculations in the coordinate algebra to detect regularity of the affine
scheme.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 11.
-/

public section

open AlgebraicGeometry IsLocalRing

namespace AlgHom

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (f : A →ₐ[k] k)

/-- The `Module.finrank` of the augmentation cotangent space over the ground field equals
the `Module.finrank` of the local cotangent space over the native residue field. -/
@[simp]
theorem finrank_kernelCotangent_eq_finrank_residueFieldCotangent :
    Module.finrank k (RingHom.ker (f : A →+* k)).Cotangent =
      Module.finrank
        (ResidueField ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)))
        (IsLocalRing.CotangentSpace
          ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f))) := by
  -- `k` and `A` may lie in different universes, so `Spec A` need not be a scheme over `Spec k`.
  let _ : Algebra k ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)) :=
    Algebra.restrictScalars k A _
  have : IsScalarTower k A ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)) :=
    .of_algebraMap_eq' rfl
  have h := lift_rank_eq_of_equiv_equiv (kernelResidueFieldAlgEquiv f).toRingEquiv
    (kernelCotangentLinearEquivZariski f).toAddEquiv
    (kernelResidueFieldAlgEquiv f).bijective (fun r x ↦ by
      have hr : kernelResidueFieldAlgEquiv f r = _ := (kernelResidueFieldAlgEquiv f).commutes r
      simpa only [AlgEquiv.coe_toRingEquiv, LinearEquiv.coe_toAddEquiv,
        LinearEquiv.coe_addEquiv_apply, hr,
        IsScalarTower.algebraMap_smul] using (kernelCotangentLinearEquivZariski f).map_smul r x)
  simpa only [Cardinal.toNat_lift, Module.finrank] using congrArg Cardinal.toNat h

/-- At a rational point with Noetherian local ring, local dimension is bounded by the
dimension of the augmentation cotangent space. -/
theorem ringKrullDim_kernelStalk_le_finrank_kernelCotangent
    [IsNoetherianRing ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f))] :
    ringKrullDim ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)) ≤
      Module.finrank k (RingHom.ker (f : A →+* k)).Cotangent := by
  let S := (Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)
  rw [finrank_kernelCotangent_eq_finrank_residueFieldCotangent,
    ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact ringKrullDim_le_spanFinrank_maximalIdeal S

/-- A Noetherian local ring at a rational point of an affine scheme is regular exactly when
its dimension equals the dimension of the augmentation cotangent space. -/
theorem isRegularLocalRing_kernelStalk_iff
    [IsNoetherianRing ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f))] :
    IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)) ↔
      (Module.finrank k (RingHom.ker (f : A →+* k)).Cotangent : WithBot ℕ∞) =
        ringKrullDim ((Spec (CommRingCat.of A)).presheaf.stalk (kernelPoint f)) := by
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,
    finrank_kernelCotangent_eq_finrank_residueFieldCotangent]

end AlgHom
