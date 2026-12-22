/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic

/-!
# The integral group ring of the maximal elementary-2 quotient

For a commutative group `G`, this file studies the integral group ring `ℤ[G/G²]` of the maximal
elementary-2 quotient `G/G²` (`TauCeti.ElementaryTwoQuotient`). It is the coefficient ring of the
refined pre-Bloch module of a commutative ring `A`, for `G = Aˣ`: there the class `⟨u⟩` of a unit
`u` is the basis element of its square class.

Since `G/G²` is written additively, the group ring is the additive monoid algebra
`AddMonoidAlgebra ℤ (ElementaryTwoQuotient G)`. The class map `G →* ℤ[G/G²]` sends `g` to the
basis element of the square class of `g`, so `⟨g⟩ * ⟨g⟩ = 1` and `⟨g⁻¹⟩ = ⟨g⟩`. The augmentation
`ℤ[G/G²] → ℤ`, sending every class to `1`, is the counit `Bialgebra.counitAlgHom` of the group
bialgebra. A homomorphism `G →* H` induces a ring homomorphism `ℤ[G/G²] →+* ℤ[H/H²]` commuting with
the class maps and the augmentations. For a commutative
monoid `M`, extending the class map of `Mˣ` by zero gives a multiplicative map
`M →* ℤ[Mˣ/(Mˣ)²]`, since a product is a unit exactly when both factors are.

## Main definitions

* `TauCeti.ElementaryTwoQuotientGroupRing G`: the integral group ring `ℤ[G/G²]`.
* `TauCeti.ElementaryTwoQuotientGroupRing.of`: the class map `G →* ℤ[G/G²]`.
* `TauCeti.ElementaryTwoQuotientGroupRing.map`: the ring homomorphism induced by `G →* H`.
* `TauCeti.unitSquareClass`: for a commutative monoid `M`, the multiplicative map
  `M →* ℤ[Mˣ/(Mˣ)²]` sending a unit to its class and a non-unit to `0`.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] {H K : Type*} [CommGroup H] [CommGroup K]

/-- The integral group ring `ℤ[G/G²]` of the maximal elementary-2 quotient of a commutative group
`G`. The quotient is written additively, so this is an additive monoid algebra. -/
abbrev ElementaryTwoQuotientGroupRing : Type _ :=
  AddMonoidAlgebra ℤ (ElementaryTwoQuotient G)

namespace ElementaryTwoQuotientGroupRing

variable {G}

variable (G) in
/-- The class map `G →* ℤ[G/G²]`, sending `g` to the basis element of the square class of `g`. -/
noncomputable def of : G →* ElementaryTwoQuotientGroupRing G where
  toFun g := AddMonoidAlgebra.single (elementaryTwoQuotientMk g) 1
  map_one' := by rw [elementaryTwoQuotientMk_one, AddMonoidAlgebra.one_def]
  map_mul' g h := by
    rw [elementaryTwoQuotientMk_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem of_apply (g : G) :
    of G g = AddMonoidAlgebra.single (elementaryTwoQuotientMk g) 1 :=
  (rfl)

/-- Two elements have the same class exactly when they differ by a square. -/
theorem of_eq_of_iff {g h : G} : of G g = of G h ↔ IsSquare (g / h) := by
  rw [of_apply, of_apply, AddMonoidAlgebra.single_left_inj one_ne_zero,
    elementaryTwoQuotientMk_eq_iff]

/-- The class of a square is `1`. -/
@[simp]
theorem of_mul_self (g : G) : of G (g * g) = 1 := by
  rw [← map_one (of G), of_eq_of_iff, div_one]
  exact IsSquare.mul_self g

/-- Every class squares to `1`. -/
@[simp]
theorem of_mul_of_self (g : G) : of G g * of G g = 1 := by
  rw [← map_mul, of_mul_self]

@[simp]
theorem of_inv (g : G) : of G g⁻¹ = of G g := by
  rw [of_eq_of_iff, div_eq_mul_inv, ← mul_inv]
  exact (IsSquare.mul_self g).inv

/-- Two ring homomorphisms out of `ℤ[G/G²]` agreeing on every class are equal. -/
theorem ringHom_ext {S : Type*} [Semiring S] {f g : ElementaryTwoQuotientGroupRing G →+* S}
    (h : ∀ x : G, f (of G x) = g (of G x)) : f = g := by
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun a => ?_)
  obtain ⟨x, hx⟩ := elementaryTwoQuotientMk_surjective a.toAdd
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply, ← hx, ← of_apply]
  exact h x

/-! ### The augmentation

The augmentation `ℤ[G/G²] → ℤ` is the counit `Bialgebra.counitAlgHom ℤ` of the group bialgebra. -/

/-- The augmentation sends every class to `1`. -/
@[simp]
theorem counit_of (g : G) :
    Coalgebra.counit (R := ℤ) (of G g) = 1 := by
  simp [of_apply]

/-! ### Functoriality -/

/-- The ring homomorphism `ℤ[G/G²] →+* ℤ[H/H²]` induced by a homomorphism `f : G →* H`. -/
noncomputable def map (f : G →* H) :
    ElementaryTwoQuotientGroupRing G →+* ElementaryTwoQuotientGroupRing H :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (elementaryTwoQuotientMap f).toAddMonoidHom

@[simp]
theorem map_of (f : G →* H) (g : G) : map f (of G g) = of H (f g) := by
  rw [map, of_apply, of_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, LinearMap.toAddMonoidHom_coe, elementaryTwoQuotientMap_mk]

@[simp]
theorem map_id : map (MonoidHom.id G) = RingHom.id _ :=
  ringHom_ext fun x => by rw [map_of, MonoidHom.id_apply, RingHom.id_apply]

theorem map_comp (g : H →* K) (f : G →* H) : map (g.comp f) = (map g).comp (map f) :=
  ringHom_ext fun x => by rw [RingHom.comp_apply, map_of, map_of, map_of, MonoidHom.comp_apply]

/-- The induced ring homomorphisms commute with the augmentations. -/
@[simp]
theorem counit_map (f : G →* H) (r : ElementaryTwoQuotientGroupRing G) :
    Coalgebra.counit (R := ℤ) (map f r) = Coalgebra.counit (R := ℤ) r :=
  CoalgHomClass.counit_comp_apply
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (elementaryTwoQuotientMap f).toAddMonoidHom) r

end ElementaryTwoQuotientGroupRing

open ElementaryTwoQuotientGroupRing (of counit_of map_of)

/-! ### Square classes of elements of a commutative monoid -/

section CommMonoid

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

variable (M) in
/-- The square class `⟨x⟩ ∈ ℤ[Mˣ/(Mˣ)²]` of an element `x` of a commutative monoid: the class of
`x` when `x` is a unit and `0` otherwise. A product is a unit exactly when both factors are, so
this extension by zero is multiplicative. -/
noncomputable def unitSquareClass : M →* ElementaryTwoQuotientGroupRing Mˣ :=
  (MulChar.ofUnitHom (of Mˣ).toHomUnits).toMonoidHom

@[simp]
theorem unitSquareClass_coe (u : Mˣ) : unitSquareClass M u = of _ u :=
  MulChar.ofUnitHom_coe (of Mˣ).toHomUnits u

theorem unitSquareClass_of_isUnit {x : M} (hx : IsUnit x) :
    unitSquareClass M x = of _ hx.unit := by
  rw [← unitSquareClass_coe, IsUnit.unit_spec]

theorem unitSquareClass_of_not_isUnit {x : M} (hx : ¬IsUnit x) : unitSquareClass M x = 0 :=
  MulChar.map_nonunit (MulChar.ofUnitHom (of Mˣ).toHomUnits) hx

/-- The augmentation sends the square class of a unit to `1`. -/
@[simp]
theorem counit_unitSquareClass {x : M} (hx : IsUnit x) :
    Coalgebra.counit (R := ℤ) (unitSquareClass M x) = 1 := by
  rw [unitSquareClass_of_isUnit hx, counit_of]

/-- A monoid homomorphism maps the square class of a unit to the square class of its image. -/
theorem map_unitSquareClass {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) {x : M}
    (hx : IsUnit x) :
    ElementaryTwoQuotientGroupRing.map (Units.map (f : M →* N)) (unitSquareClass M x) =
      unitSquareClass N (f x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [unitSquareClass_coe, map_of, ← MonoidHom.coe_ofClass f, ← Units.coe_map,
    unitSquareClass_coe]

/-- A homomorphism that reflects units maps the square class of every element to the square class
of its image: an element is a unit exactly when its image is, and both classes vanish otherwise. -/
@[simp]
theorem map_unitSquareClass_of_isLocalHom {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (f : F) [IsLocalHom f] (x : M) :
    ElementaryTwoQuotientGroupRing.map (Units.map (f : M →* N)) (unitSquareClass M x) =
      unitSquareClass N (f x) := by
  by_cases hx : IsUnit x
  · exact map_unitSquareClass f hx
  · rw [unitSquareClass_of_not_isUnit hx, map_zero,
      unitSquareClass_of_not_isUnit ((isUnit_map_iff f x).not.2 hx)]

/-- Multiplying an element by the square of a unit does not change its square class. Not
`@[simp]`: `simp` proves it, through `map_mul`. -/
theorem unitSquareClass_mul_self_mul (u : Mˣ) (x : M) :
    unitSquareClass M (u * u * x) = unitSquareClass M x := by
  rw [map_mul, map_mul, unitSquareClass_coe, ElementaryTwoQuotientGroupRing.of_mul_of_self,
    one_mul]

/-- Two elements that differ by the square of a unit have the same square class. -/
theorem unitSquareClass_eq_of_eq_mul_self_mul {x y t : M} (ht : IsUnit t) (h : x = t * t * y) :
    unitSquareClass M x = unitSquareClass M y := by
  obtain ⟨u, rfl⟩ := ht
  rw [h, unitSquareClass_mul_self_mul]

end CommMonoid

end TauCeti
