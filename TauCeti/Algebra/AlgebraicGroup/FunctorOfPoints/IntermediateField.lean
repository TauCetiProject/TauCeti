/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Points of an affine group with values in intermediate fields

Let `G` be an affine group over a commutative ring `k`, with coordinate ring `H`, and let `L / K` be
an extension of fields over `k`. For an intermediate field `E` the group `G(E)` is the image of
`AlgHom.mapValue` in `G(L)`. It consists of the points all of whose coordinates lie in `E`, and it
grows with `E`. If `L / K` is algebraic and `G` is of finite type, then `G(L)` is the directed union
of the groups `G(E)` for the intermediate fields `E` that are finite over `K`.

## Main results

* `AlgHom.mem_range_mapValue_intermediateField_iff`: the points with values in `E`.
* `AlgHom.directed_range_mapValue_intermediateField`: the groups `G(E)` for `E` finite over
  `K` form a directed family.
* `AlgHom.exists_finiteDimensional_mem_range_mapValue`: they cover `G(L)`.
-/

public section

open WithConv

namespace AlgHom

variable {k H K L : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

/-- A point with values in `L` comes from a point with values in an intermediate field `E` exactly
when all its coordinates lie in `E`. -/
theorem mem_range_mapValue_intermediateField_iff {E : IntermediateField K L}
    {x : WithConv (H →ₐ[k] L)} :
    x ∈ (mapValue (H := H) (IsScalarTower.toAlgHom k E L)).range ↔ ∀ h, x.ofConv h ∈ E := by
  rw [← SetLike.mem_coe, MonoidHom.coe_range, ← MonoidHom.coe_mrange, SetLike.mem_coe,
    mem_mrange_mapValue_iff (algebraMap E L).injective]
  simp

/-- The group of points with values in an intermediate field grows with the field. -/
theorem range_mapValue_intermediateField_mono {E E' : IntermediateField K L} (h : E ≤ E') :
    (mapValue (H := H) (IsScalarTower.toAlgHom k E L)).range ≤
      (mapValue (H := H) (IsScalarTower.toAlgHom k E' L)).range := fun x ↦ by
  simp only [mem_range_mapValue_intermediateField_iff]
  exact fun hx a ↦ h (hx a)

variable (k H K L) in
/-- The groups of points with values in the intermediate fields that are finite over `K` form a
directed family. -/
theorem directed_range_mapValue_intermediateField :
    Directed (· ≤ ·) fun E : {E : IntermediateField K L // FiniteDimensional K E} ↦
      (mapValue (H := H) (IsScalarTower.toAlgHom k E.val L)).range := fun E E' ↦
  have := E.property
  have := E'.property
  ⟨⟨E.val ⊔ E'.val, inferInstance⟩, range_mapValue_intermediateField_mono le_sup_left,
    range_mapValue_intermediateField_mono le_sup_right⟩

variable (K) in
/-- If `L / K` is algebraic, then every point of an affine group of finite type with values in `L`
has values in an intermediate field that is finite over `K`. -/
theorem exists_finiteDimensional_mem_range_mapValue [Algebra.IsAlgebraic K L]
    [Algebra.FiniteType k H] (x : WithConv (H →ₐ[k] L)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      x ∈ (mapValue (H := H) (IsScalarTower.toAlgHom k E L)).range := by
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType k H›
  have := (S.finite_toSet.image x.ofConv).to_subtype
  let E := IntermediateField.adjoin K (x.ofConv '' S)
  -- The coordinates that lie in `E` form a subalgebra that contains the generators.
  have hE : (⊤ : Subalgebra k H) ≤ (E.toSubalgebra.restrictScalars k).comap x.ofConv :=
    hS ▸ Algebra.adjoin_le fun h hh ↦ IntermediateField.subset_adjoin _ _ ⟨h, hh, rfl⟩
  exact ⟨E, inferInstance,
    mem_range_mapValue_intermediateField_iff.2 fun h ↦ hE (Algebra.mem_top (x := h))⟩

end AlgHom
