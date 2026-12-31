/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Small
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Prime divisors along a modification

Let `f : X ⟶ Y` be a modification with reduced source and integral target, and suppose that the
local rings of `Y` at its points of codimension one are valuation rings. For locally Noetherian `Y`
this means that `Y` is regular in codimension one, and it holds when `Y` is moreover normal
(`TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk`). Then `f` is an
isomorphism over every point of codimension one of `Y`, so each prime divisor of `Y` is the image of
exactly one prime divisor of `X`, its *strict transform*. Prime divisors are recorded by their
generic points, the codimension-one points. The strict transforms are exactly the prime divisors of
`X` that `f` does not contract, that is, those outside the exceptional locus, and equivalently those
whose image again has codimension one.

When `f` is small there are no contracted prime divisors, and the strict transform is the inverse of
the bijection `AlgebraicGeometry.Scheme.Hom.codimensionOnePointEquivOfIsSmall f` between the prime
divisors of `X` and those of `Y`.

## Main definitions

All in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `strictTransformCodimensionOnePoint f`: the strict transform of a prime divisor of the target of
  a modification `f`.

## Main results

* `strictTransformCodimensionOnePoint_eq_iff`: the strict transform of `y` is the only prime divisor
  over `y`.
* `mem_range_strictTransformCodimensionOnePoint_iff`: the strict transforms are the prime divisors
  outside the exceptional locus, and `coheight_apply_eq_one_iff_notMem_exceptionalLocus`: these are
  the prime divisors whose image has codimension one.
* `strictTransformCodimensionOnePoint_id` and `strictTransformCodimensionOnePoint_comp`:
  functoriality.
* `codimensionOnePointEquivOfIsSmall_symm_apply`: for small `f`, the strict transform is the inverse
  of the bijection on prime divisors given by `f`.
* `isSmall_iff_surjective_strictTransformCodimensionOnePoint`: a modification is small exactly when
  every prime divisor of its source is a strict transform.
-/

public section

open CategoryTheory Order TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [IsReduced X] [IsIntegral Y]
  [∀ y : CodimensionOnePoint Y, ValuationRing (Y.presheaf.stalk (y : Y))] (f : X ⟶ Y)

section Modification

variable [IsModification f]

/-- The *strict transform* of a prime divisor of the target of a modification `f : X ⟶ Y`: the only
point of `X` over its generic point `y`, near which `f` is an isomorphism. -/
noncomputable def strictTransformCodimensionOnePoint (y : CodimensionOnePoint Y) :
    CodimensionOnePoint X :=
  have h := (f.surjective y).choose_spec
  ⟨(f.surjective y).choose, by
    rw [← f.coheight_apply_of_mem_isoLocus (by
      rw [h]; exact f.mem_isoLocus_of_valuationRing y), h, y.property]⟩

/-- The strict transform of `y` lies over `y`. -/
@[simp]
theorem apply_strictTransformCodimensionOnePoint (y : CodimensionOnePoint Y) :
    f (f.strictTransformCodimensionOnePoint y : X) = y :=
  (f.surjective y).choose_spec

/-- **Uniqueness of the strict transform.** The strict transform of `y` is the only prime divisor
over `y`. -/
@[simp]
theorem strictTransformCodimensionOnePoint_eq_iff {y : CodimensionOnePoint Y}
    {x : CodimensionOnePoint X} : f.strictTransformCodimensionOnePoint y = x ↔ f x = y := by
  refine ⟨fun h ↦ h ▸ f.apply_strictTransformCodimensionOnePoint y, fun h ↦ Subtype.ext ?_⟩
  have hy := f.mem_isoLocus_of_valuationRing y
  exact f.injOn_preimage_isoLocus (by simpa using hy) (by simpa [h] using hy) (by simp [h])

/-- Distinct prime divisors have distinct strict transforms. -/
theorem strictTransformCodimensionOnePoint_injective :
    Function.Injective f.strictTransformCodimensionOnePoint := fun y y' h ↦
  Subtype.ext <| ((f.strictTransformCodimensionOnePoint_eq_iff).mp h).symm.trans (by simp)

/-- Strict transforms are not exceptional. -/
theorem strictTransformCodimensionOnePoint_notMem_exceptionalLocus (y : CodimensionOnePoint Y) :
    (f.strictTransformCodimensionOnePoint y : X) ∉ f.exceptionalLocus := by
  simpa using f.mem_isoLocus_of_valuationRing y

/-- The image of a prime divisor is a prime divisor exactly when it is not contracted. -/
theorem coheight_apply_eq_one_iff_notMem_exceptionalLocus {x : CodimensionOnePoint X} :
    coheight (f x) = 1 ↔ (x : X) ∉ f.exceptionalLocus :=
  ⟨fun h ↦ by simpa using f.mem_isoLocus_of_valuationRing (⟨f x, h⟩ : CodimensionOnePoint Y),
    f.coheight_apply_eq_one_of_notMem_exceptionalLocus⟩

/-- **The strict transforms are the prime divisors that are not contracted.** -/
theorem mem_range_strictTransformCodimensionOnePoint_iff {x : CodimensionOnePoint X} :
    x ∈ Set.range f.strictTransformCodimensionOnePoint ↔ (x : X) ∉ f.exceptionalLocus := by
  refine ⟨?_, fun h ↦ ⟨⟨f x, f.coheight_apply_eq_one_of_notMem_exceptionalLocus h⟩,
    f.strictTransformCodimensionOnePoint_eq_iff.mpr rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact f.strictTransformCodimensionOnePoint_notMem_exceptionalLocus y

/-- The image of the closure of the strict transform of `y` is the closure of `y`. -/
theorem image_closure_strictTransformCodimensionOnePoint (y : CodimensionOnePoint Y) :
    f '' closure {(f.strictTransformCodimensionOnePoint y : X)} = closure {(y : Y)} := by
  rw [← f.isClosedMap.closure_image_eq_of_continuous f.continuous, Set.image_singleton,
    apply_strictTransformCodimensionOnePoint]

/-- **Strict transforms along a composite are iterated strict transforms.** -/
@[simp]
theorem strictTransformCodimensionOnePoint_comp [IsIntegral Z]
    [∀ z : CodimensionOnePoint Z, ValuationRing (Z.presheaf.stalk (z : Z))]
    (g : Y ⟶ Z) [IsModification g] (z : CodimensionOnePoint Z) :
    (f ≫ g).strictTransformCodimensionOnePoint z =
      f.strictTransformCodimensionOnePoint (g.strictTransformCodimensionOnePoint z) := by
  simp [strictTransformCodimensionOnePoint_eq_iff]

/-- Strict transforms along the identity. -/
@[simp]
theorem strictTransformCodimensionOnePoint_id (y : CodimensionOnePoint Y) :
    strictTransformCodimensionOnePoint (𝟙 Y) y = y := by
  simp [strictTransformCodimensionOnePoint_eq_iff]

/-- The inverse of `codimensionOnePointEquivOfIsSmall f` is the strict transform. -/
@[simp]
theorem codimensionOnePointEquivOfIsSmall_symm_apply [IsSmall f] (y : CodimensionOnePoint Y) :
    f.codimensionOnePointEquivOfIsSmall.symm y = f.strictTransformCodimensionOnePoint y :=
  (f.strictTransformCodimensionOnePoint_eq_iff.mpr (by simp)).symm

/-- `codimensionOnePointEquivOfIsSmall f` sends the strict transform of `y` to `y`. -/
@[simp]
theorem codimensionOnePointEquivOfIsSmall_strictTransformCodimensionOnePoint [IsSmall f]
    (y : CodimensionOnePoint Y) :
    f.codimensionOnePointEquivOfIsSmall (f.strictTransformCodimensionOnePoint y) = y :=
  Subtype.ext (by simp)

/-- `codimensionOnePointEquivOfIsSmall f` followed by the strict transform is the identity. -/
@[simp]
theorem strictTransformCodimensionOnePoint_codimensionOnePointEquivOfIsSmall [IsSmall f]
    (x : CodimensionOnePoint X) :
    f.strictTransformCodimensionOnePoint (f.codimensionOnePointEquivOfIsSmall x) = x := by
  simp [strictTransformCodimensionOnePoint_eq_iff]

/-- **Small modifications and prime divisors.** A modification with reduced source of an integral
scheme whose local rings in codimension one are valuation rings is small exactly when every prime
divisor of its source is the strict transform of a prime divisor of its target. -/
theorem isSmall_iff_surjective_strictTransformCodimensionOnePoint :
    IsSmall f ↔ Function.Surjective f.strictTransformCodimensionOnePoint := by
  refine ⟨fun _ x ↦ ⟨_, f.strictTransformCodimensionOnePoint_codimensionOnePointEquivOfIsSmall x⟩,
    fun h ↦ ?_⟩
  have := (IsModification.birational f).irreducibleSpace
  have hne := (IsModification.dense_isoLocus f).nonempty.preimage f.surjective
  exact ⟨fun x hx ↦ Scheme.two_le_coheight_of_notMem (U := f ⁻¹ᵁ f.isoLocus) hne
    (fun z hz ↦ by simpa using f.mem_range_strictTransformCodimensionOnePoint_iff.mp (h ⟨z, hz⟩))
    (f.mem_exceptionalLocus_iff.mp hx)⟩

end Modification

/-- The strict transform along an isomorphism is the image under its inverse. -/
theorem strictTransformCodimensionOnePoint_eq_isoCongr_symm [IsIso f] (y : CodimensionOnePoint Y) :
    f.strictTransformCodimensionOnePoint y = (CodimensionOnePoint.isoCongr (asIso f)).symm y := by
  simp [strictTransformCodimensionOnePoint_eq_iff, ← Scheme.Hom.comp_apply]

end AlgebraicGeometry.Scheme.Hom
