/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PAlteration
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Nagata
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.Topology.Sober

/-!
# Normalization in the generic residue fields

For a scheme `X` with finitely many irreducible components, we use Mathlib's relative
normalization along `X.fromGenericPointScheme`. This normalizes the reduction of `X`:
the ambient fields are the residue fields of the component-generic points, not the possibly
nonreduced local rings there. The result is normal by `Scheme.Hom.isNormalScheme_normalization`.

The generic points of the normalization correspond to those of `X` and have unchanged residue
fields. Consequently, whenever the normalization is finite, it is an alteration of generic
degree one on every component. This holds in particular when the affine coordinate rings are
Nagata. No generic isomorphism with a nonreduced base is asserted.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, §4.1.2.
* Stacks Project, [Tag 035E](https://stacks.math.columbia.edu/tag/035E), Normalization.
-/

public section

open CategoryTheory Set

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) [Finite (irreducibleComponents X)]

/-- The image of the generic-point scheme in the normalization consists precisely of the
component-generic points of the normalization. -/
@[simp]
theorem range_toNormalization_fromGenericPointScheme :
    range X.fromGenericPointScheme.toNormalization =
      genericPoints X.fromGenericPointScheme.normalization := by
  let f := X.fromGenericPointScheme
  -- A finite dense image contains every component-generic point.
  have h : genericPoints f.normalization ⊆ range f.toNormalization := by
    intro y hy
    have hy' := f.toNormalization.denseRange y
    rw [range_eq_iUnion, closure_iUnion_of_finite, mem_iUnion] at hy'
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, TauCeti.mem_genericPoints_iff.mp hy _ (specializes_iff_mem_closure.mpr hx)⟩
  -- Conversely, any generic point above the same base point must be the given lift.
  refine Subset.antisymm ?_ h
  rintro _ ⟨x, rfl⟩
  have hx : f.fromNormalization (f.toNormalization x) ∈ genericPoints X := by
    rw [← Hom.comp_apply, Hom.toNormalization_fromNormalization, ← range_fromGenericPointScheme]
    exact mem_range_self x
  obtain ⟨y, hy, -, he⟩ :=
    f.fromNormalization.continuous.exists_mem_genericPoints_specializes_apply_eq hx
  obtain ⟨z, rfl⟩ := h hy
  rw [← Hom.comp_apply, ← Hom.comp_apply, Hom.toNormalization_fromNormalization] at he
  rwa [f.injective he] at hy

/-- Normalization in the generic residue fields is maximally dominating. -/
theorem isMaximallyDominating_fromNormalization_fromGenericPointScheme :
    X.fromGenericPointScheme.fromNormalization.IsMaximallyDominating := by
  rw [Hom.isMaximallyDominating_iff, ← X.range_toNormalization_fromGenericPointScheme]
  rintro _ ⟨x, rfl⟩
  rw [← Hom.comp_apply, Hom.toNormalization_fromNormalization, ← range_fromGenericPointScheme]
  exact mem_range_self x

/-- The normalization map has residue degree one at each component-generic point, even
without finiteness of the normalization. -/
theorem residueDegree_fromNormalization_fromGenericPointScheme
    {y : X.fromGenericPointScheme.normalization}
    (hy : y ∈ genericPoints X.fromGenericPointScheme.normalization) :
    X.fromGenericPointScheme.fromNormalization.residueDegree y = 1 := by
  rw [← X.range_toNormalization_fromGenericPointScheme] at hy
  obtain ⟨x, rfl⟩ := hy
  apply Nat.eq_one_of_mul_eq_one_right
    (n := X.fromGenericPointScheme.toNormalization.residueDegree x)
  rw [← Hom.residueDegree_comp, Hom.toNormalization_fromNormalization,
    Hom.residueDegree_eq_one_of_surjectiveOnStalks]

/-- A finite normalization in the generic residue fields is a degree-one alteration. -/
theorem isPAlteration_empty_fromNormalization_fromGenericPointScheme
    [IsFinite X.fromGenericPointScheme.fromNormalization] :
    X.fromGenericPointScheme.fromNormalization.IsPAlteration ∅ := by
  rw [Hom.isPAlteration_empty_iff]
  exact ⟨Hom.isNoetherianAlteration_of_isFinite _
    X.isMaximallyDominating_fromNormalization_fromGenericPointScheme,
    fun _ ↦ X.residueDegree_fromNormalization_fromGenericPointScheme⟩

/-- Over a scheme with Nagata affine coordinate rings, normalization in the generic residue
fields is finite. -/
theorem isFinite_fromNormalization_fromGenericPointScheme_of_isNagata
    (hX : ∀ U : X.affineOpens, TauCeti.Ring.IsNagata Γ(X, U)) :
    IsFinite X.fromGenericPointScheme.fromNormalization := by
  refine X.fromGenericPointScheme.isFinite_fromNormalization_of_isNagata hX
    finite_univ dense_univ fun x _ ↦ ?_
  have h := ConcreteCategory.bijective_of_isIso (X.fromGenericPointScheme.residueFieldMap x)
  exact (RingHom.FiniteType.of_surjective _ h.surjective).essFiniteType

end AlgebraicGeometry.Scheme
