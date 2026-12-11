/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Effective Cartier divisors over the iso locus of a morphism

Let `f : X ⟶ Y` be a morphism of schemes and `I` an ideal sheaf on `Y` whose support lies in the
iso locus `f.isoLocus`, the open of `Y` over which `f` is an isomorphism. Being an effective
Cartier divisor is local, and near the support `f` is an isomorphism, while away from the support
both `I` and its inverse image `I.comap f` are the unit ideal. Hence `I` is an effective Cartier
divisor exactly when `I.comap f` is one. No flatness of `f` is needed, in contrast with the
general pullback `Scheme.IdealSheafData.IsEffectiveCartier.comap`.

This applies to a divisor disjoint from the centre of a proper birational morphism, such as a
curve on a surface away from the curves a contraction collapses.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_comap_iff_of_support_subset_isoLocus`:
  `I.comap f` is effective Cartier exactly when `I` is, if `f` is an isomorphism over the support
  of `I`.

## References

* Adapted from `QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Pullback.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Pullback.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- If `f` is an isomorphism over the support of an ideal sheaf `I`, then `I.comap f` is an
effective Cartier divisor exactly when `I` is. -/
theorem isEffectiveCartier_comap_iff_of_support_subset_isoLocus {X Y : Scheme.{u}}
    {I : Y.IdealSheafData} (f : X ⟶ Y) (h : (I.support : Set Y) ⊆ f.isoLocus) :
    (I.comap f).IsEffectiveCartier ↔ I.IsEffectiveCartier := by
  let U := f.isoLocus
  refine ⟨fun hI ↦ I.isEffectiveCartier_of_forall_exists_isOpenImmersion fun y ↦ ?_,
    fun hI ↦ (I.comap f).isEffectiveCartier_of_forall_exists_isOpenImmersion fun x ↦ ?_⟩
  · by_cases hy : y ∈ I.support
    · -- Near the support, `I` is the inverse image of `I.comap f` along a section of `f`.
      let g : U.toScheme ⟶ X := inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
      have hg : g ≫ f = U.ι := by
        rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      refine ⟨_, U.ι, inferInstance, ⟨⟨y, h hy⟩, rfl⟩, ?_⟩
      rw [← hg, comap_comp]
      exact hI.comap g
    · -- Away from the support, `I` is the unit ideal.
      let V : Y.Opens := I.support.compl
      refine ⟨_, V.ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      rw [(I.comap_eq_top_iff _).mpr (Scheme.Opens.ι_preimage_self V)]
      exact isEffectiveCartier_top _
  · by_cases hx : f x ∈ I.support
    · -- Over the iso locus, `I.comap f` is the inverse image of `I` along an isomorphism.
      refine ⟨_, (f ⁻¹ᵁ U).ι, inferInstance, ⟨⟨x, h hx⟩, rfl⟩, ?_⟩
      rw [← comap_comp, ← morphismRestrict_ι, comap_comp]
      exact (hI.comap U.ι).comap (f ∣_ U)
    · -- Away from the preimage of the support, `I.comap f` is the unit ideal.
      refine ⟨_, (f ⁻¹ᵁ I.support.compl).ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      rw [← comap_comp, (I.comap_eq_top_iff _).mpr ?_]
      · exact isEffectiveCartier_top _
      · rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]

end AlgebraicGeometry.Scheme.IdealSheafData
