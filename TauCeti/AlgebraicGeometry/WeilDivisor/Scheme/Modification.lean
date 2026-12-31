/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.PrimeDivisor
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Congr
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Weil divisors along a modification

Let `f : X ⟶ Y` be a modification with reduced source and integral target, and suppose that the
local rings of `Y` at its points of codimension one are valuation rings, for instance that `Y` is
normal and locally Noetherian. A prime divisor of `X` either is contracted by `f` or is the strict
transform of its image, a prime divisor of `Y`. The *pushforward* `f_*` of Weil divisors sends the
prime divisors of the first kind to zero and those of the second kind to their image, and the
*strict transform* of Weil divisors extends that of prime divisors linearly. The strict transform is
a section of `f_*`, and the kernel of `f_*` consists of the divisors all of whose components are
contracted.

If `f` is small, then no prime divisor is contracted, and `f_*` and the strict transform are
mutually inverse. More generally, any surjective small morphism `f : X ⟶ Y` is a bijection on prime
divisors, so it identifies the Weil divisors of `X` and `Y`.

Suppose moreover that `X` is integral and that `X` and `Y` are Noetherian, so that principal
divisors are defined on both. Then the pushforward commutes with principal divisors,
`f_* div (f^* g) = div g`, so it preserves linear equivalence. A surjective small morphism of
Noetherian integral schemes identifies the divisor class groups of `X` and `Y`.

The pushforward agrees with Mathlib's pushforward of algebraic cycles, weighted by codimension
(`AlgebraicGeometry.Scheme.Hom.toAlgebraicCycle_pushforwardWeilDivisor`). Over a field,
`TauCeti.AlgebraicGeometry.IsModification.map_height_div_functionFieldMap` is the corresponding
statement on principal cycles for the weights by dimension.

## Main definitions

All in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `pushforwardWeilDivisor f` and `strictTransformWeilDivisor f`: the two homomorphisms between Weil
  divisors.
* `weilDivisorEquivOfIsSmall f` and `divisorClassGroupEquivOfIsSmall f`: for `f` small and
  surjective, the isomorphisms between Weil divisors and, for Noetherian integral `X` and `Y`,
  between divisor class groups.

## Main results

* `pushforwardWeilDivisor_strictTransformWeilDivisor`: the pushforward of the strict transform of
  `D` is `D`.
* `pushforwardWeilDivisor_eq_zero_iff`: `f_* D` vanishes exactly when every component of `D` is
  contracted.
* `pushforwardWeilDivisor_id`, `pushforwardWeilDivisor_comp`, `strictTransformWeilDivisor_id` and
  `strictTransformWeilDivisor_comp`: functoriality.
* `pushforwardWeilDivisor_principalDivisor_functionFieldMap`: `f_* div (f^* g) = div g`, for
  Noetherian `X` and `Y`.
* `linearlyEquivalent_pushforwardWeilDivisor`: `f_*` preserves linear equivalence, for Noetherian
  `X` and `Y`.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek, *Globally
  +-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  [arXiv:2012.15801](https://arxiv.org/abs/2012.15801), Section 2.
-/

public section

noncomputable section

open CategoryTheory Order TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

section SurjectiveSmall

variable (f : X ⟶ Y) [Surjective f] [IsSmall f]

/-- **A surjective small morphism identifies Weil divisors**, by reindexing along the bijection
`codimensionOnePointEquivOfIsSmall f` of prime divisors. For a small modification this is `f_*`,
with inverse the strict transform (`weilDivisorEquivOfIsSmall_apply` and
`weilDivisorEquivOfIsSmall_symm_apply`). -/
def weilDivisorEquivOfIsSmall : SchemeWeilDivisor X ≃+ SchemeWeilDivisor Y :=
  Finsupp.domCongr f.codimensionOnePointEquivOfIsSmall

/-- `weilDivisorEquivOfIsSmall f` is reindexing along `codimensionOnePointEquivOfIsSmall f`. -/
theorem weilDivisorEquivOfIsSmall_def :
    f.weilDivisorEquivOfIsSmall = Finsupp.domCongr f.codimensionOnePointEquivOfIsSmall :=
  (rfl)

/-- The coefficient of `weilDivisorEquivOfIsSmall f D` at `y` is that of `D` at the prime divisor
over `y`. -/
@[simp]
theorem coeff_weilDivisorEquivOfIsSmall (D : SchemeWeilDivisor X) (y : CodimensionOnePoint Y) :
    (f.weilDivisorEquivOfIsSmall D).coeff y =
      D.coeff (f.codimensionOnePointEquivOfIsSmall.symm y) := by
  simp [weilDivisorEquivOfIsSmall_def, WeilDivisor.coeff_eq_apply]

/-- The coefficient of `(weilDivisorEquivOfIsSmall f).symm D` at `x` is that of `D` at the image of
`x`. -/
@[simp]
theorem coeff_weilDivisorEquivOfIsSmall_symm (D : SchemeWeilDivisor Y)
    (x : CodimensionOnePoint X) :
    (f.weilDivisorEquivOfIsSmall.symm D).coeff x =
      D.coeff (f.codimensionOnePointEquivOfIsSmall x) := by
  simp [weilDivisorEquivOfIsSmall_def, WeilDivisor.coeff_eq_apply]

/-- `weilDivisorEquivOfIsSmall f` sends a prime divisor to its image. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_ofPoint (x : CodimensionOnePoint X) :
    f.weilDivisorEquivOfIsSmall (.ofPoint x) = .ofPoint (f.codimensionOnePointEquivOfIsSmall x) :=
  WeilDivisor.domCongr_ofPoint _ x

/-- The isomorphism of Weil divisors given by the identity is the identity. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_id : weilDivisorEquivOfIsSmall (𝟙 X) = .refl _ :=
  AddEquiv.ext fun D ↦ WeilDivisor.ext fun x ↦ by simp

/-- The isomorphism of Weil divisors given by a composite is the composite of the isomorphisms. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_comp (g : Y ⟶ Z) [Surjective g] [IsSmall g] :
    (f ≫ g).weilDivisorEquivOfIsSmall =
      f.weilDivisorEquivOfIsSmall.trans g.weilDivisorEquivOfIsSmall :=
  AddEquiv.ext fun D ↦ WeilDivisor.ext fun z ↦ by simp

end SurjectiveSmall

section Reduced

variable [IsReduced X] [IsIntegral Y]
  [∀ y : CodimensionOnePoint Y, ValuationRing (Y.presheaf.stalk (y : Y))]
  (f : X ⟶ Y) [IsModification f]

/-- The *pushforward* `f_* D` of a Weil divisor `D` along a modification `f : X ⟶ Y`: the
coefficient of `f_* D` at a prime divisor of `Y` is that of `D` at its strict transform. Prime
divisors contracted by `f` go to zero. -/
def pushforwardWeilDivisor : SchemeWeilDivisor X →+ SchemeWeilDivisor Y :=
  WeilDivisor.pullback f.strictTransformCodimensionOnePoint_injective

/-- The *strict transform* of a Weil divisor along a modification `f : X ⟶ Y`: the linear extension
of the strict transform of prime divisors. -/
def strictTransformWeilDivisor : SchemeWeilDivisor Y →+ SchemeWeilDivisor X :=
  WeilDivisor.pushforward f.strictTransformCodimensionOnePoint

/-- The pushforward along `f` is the pullback of formal divisors along the strict transform of prime
divisors. -/
theorem pushforwardWeilDivisor_def :
    f.pushforwardWeilDivisor =
      WeilDivisor.pullback f.strictTransformCodimensionOnePoint_injective :=
  (rfl)

/-- The strict transform of Weil divisors is the pushforward of formal divisors along the strict
transform of prime divisors. -/
theorem strictTransformWeilDivisor_def :
    f.strictTransformWeilDivisor =
      WeilDivisor.pushforward f.strictTransformCodimensionOnePoint :=
  (rfl)

/-- The coefficient of `f_* D` at `y` is the coefficient of `D` at the strict transform of `y`. -/
@[simp]
theorem coeff_pushforwardWeilDivisor (D : SchemeWeilDivisor X) (y : CodimensionOnePoint Y) :
    (f.pushforwardWeilDivisor D).coeff y = D.coeff (f.strictTransformCodimensionOnePoint y) :=
  WeilDivisor.coeff_pullback _ D y

/-- The coefficient of the strict transform of `D` at the strict transform of `y` is the coefficient
of `D` at `y`. -/
@[simp]
theorem coeff_strictTransformWeilDivisor_strictTransformCodimensionOnePoint
    (D : SchemeWeilDivisor Y) (y : CodimensionOnePoint Y) :
    (f.strictTransformWeilDivisor D).coeff (f.strictTransformCodimensionOnePoint y) = D.coeff y :=
  WeilDivisor.coeff_pushforward_of_injective f.strictTransformCodimensionOnePoint_injective D y

/-- The strict transform of a prime divisor is a prime divisor. -/
@[simp]
theorem strictTransformWeilDivisor_ofPoint (y : CodimensionOnePoint Y) :
    f.strictTransformWeilDivisor (.ofPoint y) =
      .ofPoint (f.strictTransformCodimensionOnePoint y) :=
  WeilDivisor.pushforward_ofPoint _ y

/-- The strict transform of a Weil divisor has coefficient zero at every contracted prime
divisor. -/
theorem coeff_strictTransformWeilDivisor_of_mem_exceptionalLocus (D : SchemeWeilDivisor Y)
    {x : CodimensionOnePoint X} (hx : (x : X) ∈ f.exceptionalLocus) :
    (f.strictTransformWeilDivisor D).coeff x = 0 := by
  rw [strictTransformWeilDivisor_def, WeilDivisor.pushforward_apply, WeilDivisor.coeff_eq_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun h ↦
    f.mem_range_strictTransformCodimensionOnePoint_iff.mp h hx

/-- The coefficient of the strict transform of `D` at a prime divisor that is not contracted is the
coefficient of `D` at its image. -/
theorem coeff_strictTransformWeilDivisor_of_notMem_exceptionalLocus (D : SchemeWeilDivisor Y)
    {x : CodimensionOnePoint X} (hx : (x : X) ∉ f.exceptionalLocus) :
    (f.strictTransformWeilDivisor D).coeff x =
      D.coeff ⟨f x, CodimensionOnePoint.coheight_apply_eq_one hx⟩ := by
  rw [← f.coeff_strictTransformWeilDivisor_strictTransformCodimensionOnePoint,
    f.strictTransformCodimensionOnePoint_eq_iff.mpr rfl]

/-- **`f_*` is a retraction of the strict transform.** -/
@[simp]
theorem pushforwardWeilDivisor_strictTransformWeilDivisor (D : SchemeWeilDivisor Y) :
    f.pushforwardWeilDivisor (f.strictTransformWeilDivisor D) = D :=
  WeilDivisor.pullback_pushforward f.strictTransformCodimensionOnePoint_injective D

/-- The pushforward of the strict transform of a prime divisor is that prime divisor. -/
@[simp]
theorem pushforwardWeilDivisor_ofPoint_strictTransformCodimensionOnePoint
    (y : CodimensionOnePoint Y) :
    f.pushforwardWeilDivisor (.ofPoint (f.strictTransformCodimensionOnePoint y)) = .ofPoint y :=
  WeilDivisor.pullback_ofPoint f.strictTransformCodimensionOnePoint_injective y

/-- The pushforward of a prime divisor that is not contracted is its image. -/
theorem pushforwardWeilDivisor_ofPoint {x : CodimensionOnePoint X}
    (hx : (x : X) ∉ f.exceptionalLocus) :
    f.pushforwardWeilDivisor (.ofPoint x) =
      .ofPoint ⟨f x, CodimensionOnePoint.coheight_apply_eq_one hx⟩ := by
  rw [← f.pushforwardWeilDivisor_ofPoint_strictTransformCodimensionOnePoint,
    f.strictTransformCodimensionOnePoint_eq_iff.mpr rfl]

/-- **`f_*` kills exactly the exceptional divisors.** The pushforward of a Weil divisor vanishes
exactly when all of its components are contracted. -/
theorem pushforwardWeilDivisor_eq_zero_iff {D : SchemeWeilDivisor X} :
    f.pushforwardWeilDivisor D = 0 ↔ ∀ x ∈ D.support, (x : X) ∈ f.exceptionalLocus := by
  refine (WeilDivisor.pullback_eq_zero_iff _).trans ⟨fun h x hx ↦ ?_, fun h y ↦ ?_⟩
  · by_contra hxe
    obtain ⟨y, rfl⟩ := f.mem_range_strictTransformCodimensionOnePoint_iff.mpr hxe
    exact WeilDivisor.mem_support_iff.mp hx (h y)
  · by_contra hy
    exact f.strictTransformCodimensionOnePoint_notMem_exceptionalLocus y
      (h _ (WeilDivisor.mem_support_iff.mpr hy))

/-- A contracted prime divisor pushes forward to zero. -/
theorem pushforwardWeilDivisor_ofPoint_of_mem_exceptionalLocus {x : CodimensionOnePoint X}
    (hx : (x : X) ∈ f.exceptionalLocus) : f.pushforwardWeilDivisor (.ofPoint x) = 0 :=
  f.pushforwardWeilDivisor_eq_zero_iff.mpr (by simpa using hx)

/-- Pushforward along a modification preserves the order of Weil divisors, in particular
effectivity. -/
theorem pushforwardWeilDivisor_mono : Monotone f.pushforwardWeilDivisor :=
  WeilDivisor.pullback_mono _

/-- The strict transform along a modification preserves the order of Weil divisors. -/
theorem strictTransformWeilDivisor_mono : Monotone f.strictTransformWeilDivisor := fun D E h ↦ by
  simpa only [strictTransformWeilDivisor_def, WeilDivisor.pushforward_apply] using
    Finsupp.mapDomain_mono h

/-- The strict transform of an effective Weil divisor is effective. -/
theorem strictTransformWeilDivisor_nonneg {D : SchemeWeilDivisor Y} (hD : 0 ≤ D) :
    0 ≤ f.strictTransformWeilDivisor D :=
  WeilDivisor.pushforward_nonneg hD f.strictTransformCodimensionOnePoint

/-- Pushforward of Weil divisors along the identity. -/
@[simp]
theorem pushforwardWeilDivisor_id (D : SchemeWeilDivisor Y) :
    pushforwardWeilDivisor (𝟙 Y) D = D :=
  WeilDivisor.ext fun y ↦ by simp

/-- The strict transform of Weil divisors along the identity. -/
@[simp]
theorem strictTransformWeilDivisor_id (D : SchemeWeilDivisor Y) :
    strictTransformWeilDivisor (𝟙 Y) D = D :=
  (pushforwardWeilDivisor_id _).symm.trans
    (pushforwardWeilDivisor_strictTransformWeilDivisor (𝟙 Y) D)

/-- Pushforward of Weil divisors along modifications is functorial. -/
@[simp]
theorem pushforwardWeilDivisor_comp [IsIntegral Z]
    [∀ z : CodimensionOnePoint Z, ValuationRing (Z.presheaf.stalk (z : Z))]
    (g : Y ⟶ Z) [IsModification g] (D : SchemeWeilDivisor X) :
    (f ≫ g).pushforwardWeilDivisor D = g.pushforwardWeilDivisor (f.pushforwardWeilDivisor D) :=
  WeilDivisor.ext fun z ↦ by simp

/-- The strict transform of Weil divisors along modifications is functorial. -/
@[simp]
theorem strictTransformWeilDivisor_comp [IsIntegral Z]
    [∀ z : CodimensionOnePoint Z, ValuationRing (Z.presheaf.stalk (z : Z))]
    (g : Y ⟶ Z) [IsModification g] (D : SchemeWeilDivisor Z) :
    (f ≫ g).strictTransformWeilDivisor D =
      f.strictTransformWeilDivisor (g.strictTransformWeilDivisor D) := by
  simp only [strictTransformWeilDivisor_def, ← AddMonoidHom.comp_apply,
    ← WeilDivisor.pushforward_comp]
  congr 2
  exact funext (f.strictTransformCodimensionOnePoint_comp g)

section Small

variable [IsSmall f]

/-- `weilDivisorEquivOfIsSmall f` is the pushforward along `f`. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_apply (D : SchemeWeilDivisor X) :
    f.weilDivisorEquivOfIsSmall D = f.pushforwardWeilDivisor D :=
  WeilDivisor.ext fun y ↦ by simp

/-- The inverse of `weilDivisorEquivOfIsSmall f` is the strict transform along `f`. -/
@[simp]
theorem weilDivisorEquivOfIsSmall_symm_apply (D : SchemeWeilDivisor Y) :
    f.weilDivisorEquivOfIsSmall.symm D = f.strictTransformWeilDivisor D := by
  simp [AddEquiv.symm_apply_eq]

/-- Along a small modification, the pushforward of a prime divisor is its image. -/
@[simp]
theorem pushforwardWeilDivisor_ofPoint_of_isSmall (x : CodimensionOnePoint X) :
    f.pushforwardWeilDivisor (.ofPoint x) = .ofPoint (f.codimensionOnePointEquivOfIsSmall x) := by
  simpa using f.pushforwardWeilDivisor_ofPoint_strictTransformCodimensionOnePoint
    (f.codimensionOnePointEquivOfIsSmall x)

/-- Along a small modification, the coefficient of the strict transform of `D` at a prime divisor is
the coefficient of `D` at its image. -/
@[simp]
theorem coeff_strictTransformWeilDivisor_of_isSmall (D : SchemeWeilDivisor Y)
    (x : CodimensionOnePoint X) :
    (f.strictTransformWeilDivisor D).coeff x =
      D.coeff (f.codimensionOnePointEquivOfIsSmall x) := by
  simpa using f.coeff_strictTransformWeilDivisor_strictTransformCodimensionOnePoint D
    (f.codimensionOnePointEquivOfIsSmall x)

/-- For a small modification the strict transform is inverse to the pushforward. -/
@[simp]
theorem strictTransformWeilDivisor_pushforwardWeilDivisor (D : SchemeWeilDivisor X) :
    f.strictTransformWeilDivisor (f.pushforwardWeilDivisor D) = D := by
  simpa using f.weilDivisorEquivOfIsSmall.symm_apply_apply D

end Small

/-- **`f_*` is the pushforward of cycles of codimension one.** Weighted by codimension, Mathlib's
pushforward of algebraic cycles along a modification agrees with `f_*` on Weil divisors. -/
theorem toAlgebraicCycle_pushforwardWeilDivisor (D : SchemeWeilDivisor X) :
    toAlgebraicCycle (f.pushforwardWeilDivisor D) =
      (toAlgebraicCycle D).map f coheight coheight := by
  ext z
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hz : coheight z = 1
  -- The only point over `z` is its strict transform, and `f` has residue degree one there.
  · let x := f.strictTransformCodimensionOnePoint ⟨z, hz⟩
    have hx : f x = z := f.apply_strictTransformCodimensionOnePoint ⟨z, hz⟩
    have hiso : z ∈ f.isoLocus :=
      f.mem_isoLocus_of_valuationRing (⟨z, hz⟩ : CodimensionOnePoint Y)
    have hfib : f ⁻¹' {z} = {(x : X)} :=
      (f.subsingleton_preimage_singleton_of_mem_isoLocus hiso).eq_singleton_of_mem hx
    have hdeg : AlgebraicCycle.mapCoeff f coheight coheight x = 1 := by
      simp [AlgebraicCycle.mapCoeff, x.property, hx, hz,
        f.residueDegree_eq_one_of_isIso_morphismRestrict (U := f.isoLocus) (hx.symm ▸ hiso)]
    have hsum : ∑ᶠ y ∈ f ⁻¹' {z}, toAlgebraicCycle D y *
        (AlgebraicCycle.mapCoeff f coheight coheight y : ℤ) = D x := by
      simp only [hfib, finsum_mem_singleton, hdeg, Nat.cast_one, mul_one,
        toAlgebraicCycle_apply D x]
    rw [hsum, toAlgebraicCycle_apply _ ⟨z, hz⟩]
    simpa only [WeilDivisor.coeff_eq_apply] using f.coeff_pushforwardWeilDivisor D ⟨z, hz⟩
  -- A prime divisor over `z` changes codimension, so it does not contribute.
  · rw [toAlgebraicCycle_apply_of_coheight_ne_one _ _ hz, finsum_mem_eq_zero_of_forall_eq_zero]
    rintro x rfl
    by_cases hx : coheight x = 1
    · simp [AlgebraicCycle.mapCoeff, hx, Ne.symm hz]
    · rw [toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx, zero_mul]

end Reduced

open WeilDivisor.OrderSystem (ofScheme)

section SurjectiveSmallPrincipal

variable [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y] (f : X ⟶ Y)
  [Surjective f] [IsSmall f]

/-- A surjective small morphism `f` identifies the divisor of `f^* g` with that of `g`, for every
rational function `g` on the target. -/
theorem weilDivisorEquivOfIsSmall_principalDivisor_functionFieldMap
    (g : Additive Y.functionFieldˣ) :
    f.weilDivisorEquivOfIsSmall ((ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul))) =
      (ofScheme Y).principalDivisor g := by
  refine WeilDivisor.ext fun y ↦ ?_
  have := f.isIso_stalkMap_of_mem_isoLocus
    (x := (f.codimensionOnePointEquivOfIsSmall.symm y : X))
    (by simpa using f.mem_isoLocus_of_isSmall y.property.le)
  -- `f` preserves the order of vanishing at a point where its stalk map is an isomorphism.
  simp

/-- **A surjective small morphism identifies divisor class groups**, by reindexing Weil divisors
along the bijection of prime divisors. -/
def divisorClassGroupEquivOfIsSmall : (ofScheme X).ClassGroup ≃+ (ofScheme Y).ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr f.codimensionOnePointEquivOfIsSmall
    (Units.mapEquiv f.functionFieldEquiv.toMulEquiv).toAdditive.symm fun g ↦ by
      obtain ⟨g, rfl⟩ := (Units.mapEquiv f.functionFieldEquiv.toMulEquiv).toAdditive.surjective g
      rw [AddEquiv.symm_apply_apply, ← weilDivisorEquivOfIsSmall_def,
        ← f.weilDivisorEquivOfIsSmall_principalDivisor_functionFieldMap g]
      exact congrArg _ (congrArg _ (Additive.toMul.injective (Units.ext (by simp))))

/-- `divisorClassGroupEquivOfIsSmall f` sends the class of `D` to the class of
`weilDivisorEquivOfIsSmall f D`, which is `f_* D` when `f` is a modification. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_divisorClass (D : SchemeWeilDivisor X) :
    f.divisorClassGroupEquivOfIsSmall ((ofScheme X).divisorClass D) =
      (ofScheme Y).divisorClass (f.weilDivisorEquivOfIsSmall D) :=
  WeilDivisor.OrderSystem.classGroupCongr_divisorClass _ _ _ D

/-- The inverse of `divisorClassGroupEquivOfIsSmall f` sends the class of `D` to the class of
`(weilDivisorEquivOfIsSmall f).symm D`, the strict transform of `D` when `f` is a modification. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_symm_divisorClass (D : SchemeWeilDivisor Y) :
    f.divisorClassGroupEquivOfIsSmall.symm ((ofScheme Y).divisorClass D) =
      (ofScheme X).divisorClass (f.weilDivisorEquivOfIsSmall.symm D) :=
  WeilDivisor.OrderSystem.classGroupCongr_symm_divisorClass _ _ _ D

/-- The isomorphism of divisor class groups given by the identity is the identity. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_id : divisorClassGroupEquivOfIsSmall (𝟙 X) = .refl _ :=
  AddEquiv.ext fun c ↦ by
    obtain ⟨D, rfl⟩ := (ofScheme X).divisorClass_surjective c
    simp

/-- The isomorphism of divisor class groups given by a composite is the composite of the
isomorphisms. -/
@[simp]
theorem divisorClassGroupEquivOfIsSmall_comp [IsIntegral Z] [IsNoetherian Z] (g : Y ⟶ Z)
    [Surjective g] [IsSmall g] :
    (f ≫ g).divisorClassGroupEquivOfIsSmall =
      f.divisorClassGroupEquivOfIsSmall.trans g.divisorClassGroupEquivOfIsSmall :=
  AddEquiv.ext fun c ↦ by
    obtain ⟨D, rfl⟩ := (ofScheme X).divisorClass_surjective c
    simp

end SurjectiveSmallPrincipal

section Principal

variable [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
  [∀ y : CodimensionOnePoint Y, ValuationRing (Y.presheaf.stalk (y : Y))]
  (f : X ⟶ Y) [IsModification f]

/-- **`f_*` commutes with principal divisors.** For a rational function `g` on `Y`, the pushforward
of the divisor of `f^* g` is the divisor of `g`. -/
theorem pushforwardWeilDivisor_principalDivisor_functionFieldMap (g : Additive Y.functionFieldˣ) :
    f.pushforwardWeilDivisor ((ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul))) =
      (ofScheme Y).principalDivisor g := by
  refine WeilDivisor.ext fun y ↦ ?_
  have := f.isIso_stalkMap_of_mem_isoLocus (x := (f.strictTransformCodimensionOnePoint y : X))
    (by simpa using f.mem_isoLocus_of_valuationRing y)
  -- `f` preserves the order of vanishing at a point where its stalk map is an isomorphism.
  simp

/-- A principal divisor on the source of a modification `f` pushes forward to the principal divisor
of the same rational function, read on the target through the isomorphism of function fields. -/
theorem pushforwardWeilDivisor_principalDivisor (g : Additive X.functionFieldˣ) :
    f.pushforwardWeilDivisor ((ofScheme X).principalDivisor g) =
      (ofScheme Y).principalDivisor
        (.ofMul (Units.map (inv f.functionFieldMap).hom.toMonoidHom g.toMul)) := by
  rw [← f.pushforwardWeilDivisor_principalDivisor_functionFieldMap]
  congr 2
  exact Additive.toMul.injective (Units.ext (by simp))

/-- Pushforward along a modification preserves linear equivalence. -/
theorem linearlyEquivalent_pushforwardWeilDivisor {D E : SchemeWeilDivisor X}
    (h : (ofScheme X).LinearlyEquivalent D E) :
    (ofScheme Y).LinearlyEquivalent (f.pushforwardWeilDivisor D) (f.pushforwardWeilDivisor E) := by
  obtain ⟨g, hg⟩ := (ofScheme X).linearlyEquivalent_iff_exists_principalDivisor.mp h
  exact (ofScheme Y).linearlyEquivalent_iff_exists_principalDivisor.mpr
    ⟨_, by rw [← f.pushforwardWeilDivisor_principalDivisor g, hg, map_sub]⟩

/-- For a small modification, the strict transform of the divisor of a rational function `g` is the
divisor of `f^* g`. -/
theorem strictTransformWeilDivisor_principalDivisor [IsSmall f] (g : Additive Y.functionFieldˣ) :
    f.strictTransformWeilDivisor ((ofScheme Y).principalDivisor g) =
      (ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul)) := by
  rw [← f.pushforwardWeilDivisor_principalDivisor_functionFieldMap g,
    strictTransformWeilDivisor_pushforwardWeilDivisor]

end Principal

end AlgebraicGeometry.Scheme.Hom
