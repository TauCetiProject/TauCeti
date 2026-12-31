/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Small
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Basic

/-!
# Prime divisors along a modification

Let `f : X ⟶ Y` be a modification with reduced source and normal, locally Noetherian, integral
target. It is an isomorphism over every point of codimension one of `Y`, so each prime divisor of
`Y` is the image of exactly one prime divisor of `X`, its *strict transform*. Prime divisors are
recorded by their generic points, the codimension-one points. The strict transforms are exactly the
prime divisors of `X` that `f` does not contract, that is, those outside the exceptional locus,
and equivalently those whose image again has codimension one.

When `f` is small there are no contracted prime divisors, so that `f` and the strict transform are
mutually inverse bijections between the prime divisors of `X` and those of `Y`.

## Main definitions

* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.strictTransform f`: the strict transform of a
  prime divisor of the target of a modification `f`.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.equivOfIsSmall f`: for small `f`, the bijection
  between prime divisors of the source and of the target.

## Main results

* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.strictTransform_eq_iff`: the strict transform of
  `y` is the only prime divisor over `y`.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.mem_range_strictTransform_iff`: the strict
  transforms are the prime divisors outside the exceptional locus, and
  `TauCeti.AlgebraicGeometry.CodimensionOnePoint.coheight_apply_eq_one_iff`: these are the prime
  divisors whose image has codimension one.
* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.strictTransform_id` and
  `TauCeti.AlgebraicGeometry.CodimensionOnePoint.strictTransform_comp`: functoriality.
* `TauCeti.AlgebraicGeometry.isSmall_iff_surjective_strictTransform`: a modification is small
  exactly when every prime divisor of its source is a strict transform.
-/

public section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry

namespace CodimensionOnePoint

/-- The image of a prime divisor outside the exceptional locus of a morphism is a prime divisor. -/
theorem coheight_apply_eq_one {X Y : Scheme.{u}} {f : X ⟶ Y} {x : CodimensionOnePoint X}
    (hx : (x : X) ∉ f.exceptionalLocus) : coheight (f x) = 1 := by
  rw [f.mem_exceptionalLocus_iff, not_not] at hx
  rw [f.coheight_apply_of_mem_isoLocus hx, x.property]

/-- No prime divisor lies in the exceptional locus of a small morphism. -/
theorem notMem_exceptionalLocus {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSmall f]
    (x : CodimensionOnePoint X) : (x : X) ∉ f.exceptionalLocus := fun hx ↦
  IsSmall.not_isDivisorial f ⟨x, hx, x.property⟩

variable {X Y Z : Scheme.{u}} [IsReduced X] [IsIntegral Y] [IsNormalScheme Y]
  [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsModification f]

/-- The *strict transform* of a prime divisor of the target of a modification `f : X ⟶ Y`: the only
point of `X` over its generic point `y`, near which `f` is an isomorphism. -/
noncomputable def strictTransform (y : CodimensionOnePoint Y) : CodimensionOnePoint X :=
  have h := (f.surjective y).choose_spec
  ⟨(f.surjective y).choose, by
    rw [← f.coheight_apply_of_mem_isoLocus (by
      rw [h]; exact f.mem_isoLocus_of_coheight_eq_one y.property), h, y.property]⟩

/-- The strict transform of `y` lies over `y`. -/
@[simp]
theorem apply_strictTransform (y : CodimensionOnePoint Y) : f (strictTransform f y : X) = y :=
  (f.surjective y).choose_spec

/-- **Uniqueness of the strict transform.** The strict transform of `y` is the only prime divisor
over `y`. -/
@[simp]
theorem strictTransform_eq_iff {y : CodimensionOnePoint Y} {x : CodimensionOnePoint X} :
    strictTransform f y = x ↔ f x = y := by
  refine ⟨fun h ↦ h ▸ apply_strictTransform f y, fun h ↦ Subtype.ext ?_⟩
  have hy := f.mem_isoLocus_of_coheight_eq_one y.property
  exact f.injOn_preimage_isoLocus (by simpa using hy) (by simpa [h] using hy) (by simp [h])

/-- Distinct prime divisors have distinct strict transforms. -/
theorem strictTransform_injective : Function.Injective (strictTransform f) := fun y y' h ↦
  Subtype.ext <| by rw [← apply_strictTransform f y, h, apply_strictTransform]

/-- Strict transforms are not exceptional. -/
theorem strictTransform_notMem_exceptionalLocus (y : CodimensionOnePoint Y) :
    (strictTransform f y : X) ∉ f.exceptionalLocus := by
  simpa using f.mem_isoLocus_of_coheight_eq_one y.property

/-- The image of a prime divisor is a prime divisor exactly when it is not contracted. -/
theorem coheight_apply_eq_one_iff {x : CodimensionOnePoint X} :
    coheight (f x) = 1 ↔ (x : X) ∉ f.exceptionalLocus :=
  ⟨fun h ↦ by simpa using f.mem_isoLocus_of_coheight_eq_one h, coheight_apply_eq_one⟩

/-- **The strict transforms are the prime divisors that are not contracted.** -/
theorem mem_range_strictTransform_iff {x : CodimensionOnePoint X} :
    x ∈ Set.range (strictTransform f) ↔ (x : X) ∉ f.exceptionalLocus := by
  refine ⟨?_, fun h ↦ ⟨⟨f x, coheight_apply_eq_one h⟩, (strictTransform_eq_iff f).mpr rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact strictTransform_notMem_exceptionalLocus f y

/-- The image of the closure of the strict transform of `y` is the closure of `y`. -/
theorem image_closure_strictTransform (y : CodimensionOnePoint Y) :
    f '' closure {(strictTransform f y : X)} = closure {(y : Y)} := by
  rw [← f.isClosedMap.closure_image_eq_of_continuous f.continuous, Set.image_singleton,
    apply_strictTransform]

/-- **Strict transforms along a composite are iterated strict transforms.** -/
@[simp]
theorem strictTransform_comp [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    (g : Y ⟶ Z) [IsModification g] (z : CodimensionOnePoint Z) :
    strictTransform (f ≫ g) z = strictTransform f (strictTransform g z) := by
  simp [strictTransform_eq_iff]

/-- Strict transforms along the identity. -/
@[simp]
theorem strictTransform_id (y : CodimensionOnePoint Y) : strictTransform (𝟙 Y) y = y := by
  simp [strictTransform_eq_iff]

/-- The strict transform along an isomorphism is the image under its inverse. -/
theorem strictTransform_eq_isoCongr_symm [IsIso f] (y : CodimensionOnePoint Y) :
    strictTransform f y = (isoCongr (asIso f)).symm y := by
  simp [strictTransform_eq_iff, ← Scheme.Hom.comp_apply]

/-- **A small modification is a bijection on prime divisors**, with inverse the strict
transform. -/
noncomputable def equivOfIsSmall [IsSmall f] : CodimensionOnePoint X ≃ CodimensionOnePoint Y where
  toFun := f.codimensionOneMap fun x hx ↦
    coheight_apply_eq_one (x := ⟨x, hx⟩) (notMem_exceptionalLocus f ⟨x, hx⟩)
  invFun := strictTransform f
  left_inv _ := (strictTransform_eq_iff f).mpr (f.codimensionOneMap_apply _ _).symm
  right_inv y := Subtype.ext ((f.codimensionOneMap_apply _ _).trans (apply_strictTransform f y))

/-- `equivOfIsSmall f` sends a prime divisor to its image. -/
@[simp]
theorem coe_equivOfIsSmall_apply [IsSmall f] (x : CodimensionOnePoint X) :
    (equivOfIsSmall f x : Y) = f x :=
  f.codimensionOneMap_apply _ x

/-- The inverse of `equivOfIsSmall f` is the strict transform. -/
@[simp]
theorem equivOfIsSmall_symm_apply [IsSmall f] (y : CodimensionOnePoint Y) :
    (equivOfIsSmall f).symm y = strictTransform f y :=
  (rfl)

end CodimensionOnePoint

variable {X Y : Scheme.{u}} [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]

/-- **Small modifications and prime divisors.** A modification with reduced source of a normal,
locally Noetherian, integral scheme is small exactly when every prime divisor of its source is the
strict transform of a prime divisor of its target. -/
theorem isSmall_iff_surjective_strictTransform (f : X ⟶ Y) [IsModification f] :
    IsSmall f ↔ Function.Surjective (CodimensionOnePoint.strictTransform f) := by
  refine ⟨fun _ ↦ (CodimensionOnePoint.equivOfIsSmall f).symm.surjective, fun h ↦ ?_⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rw [isSmall_iff_not_isDivisorial]
  rintro ⟨x, hx, hx1⟩
  exact (CodimensionOnePoint.mem_range_strictTransform_iff f).mp (h ⟨x, hx1⟩) hx

end TauCeti.AlgebraicGeometry
