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

Let `f : X ⟶ Y` be a modification with reduced source and normal, locally Noetherian, integral
target. A prime divisor of `X` either is contracted by `f` or is the strict transform of its image,
a prime divisor of `Y`. The *pushforward* `f_*` of Weil divisors sends the prime divisors of the
first kind to zero and those of the second kind to their image, and the *strict transform* of Weil
divisors extends that of prime divisors linearly. The strict transform is a section of `f_*`, and
the kernel of `f_*` consists of the divisors all of whose components are contracted.

If `f` is small, then no prime divisor is contracted, `f_*` and the strict transform are mutually
inverse, and `X` and `Y` have the same Weil divisors.

Suppose moreover that `X` is integral and that `X` and `Y` are Noetherian, so that principal
divisors are defined on both. Then the pushforward commutes with principal divisors,
`f_* div (f^* g) = div g`, so it preserves linear equivalence, and if `f` is small it identifies the
divisor class groups of `X` and `Y`.

The pushforward agrees with Mathlib's pushforward of algebraic cycles, weighted by codimension
(`SchemeWeilDivisor.toAlgebraicCycle_pushforward`). Over a field,
`TauCeti.AlgebraicGeometry.IsModification.map_height_div_functionFieldMap` is the corresponding
statement on principal cycles for the weights by dimension.

## Main definitions

All in the namespace `TauCeti.AlgebraicGeometry.SchemeWeilDivisor`.

* `pushforward f` and `strictTransform f`: the two homomorphisms between Weil divisors.
* `pushforwardEquivOfIsSmall f` and `classGroupEquivOfIsSmall f`: for small `f`, the isomorphisms
  they give between Weil divisors and, for Noetherian `X` and `Y`, between divisor class groups.

## Main results

* `pushforward_strictTransform`: the pushforward of the strict transform of `D` is `D`.
* `pushforward_eq_zero_iff`: `f_* D` vanishes exactly when every component of `D` is contracted.
* `pushforward_id`, `pushforward_comp`, `strictTransform_id` and `strictTransform_comp`:
  functoriality.
* `pushforward_principalDivisor_functionFieldMap`: `f_* div (f^* g) = div g`, for Noetherian `X` and
  `Y`.
* `linearlyEquivalent_pushforward`: `f_*` preserves linear equivalence, for Noetherian `X` and `Y`.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek, *Globally
  +-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  [arXiv:2012.15801](https://arxiv.org/abs/2012.15801), Section 2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

variable {X Y Z : Scheme.{u}}

section Reduced

variable [IsReduced X] [IsIntegral Y] [IsNormalScheme Y]
  [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsModification f]

/-- The *pushforward* `f_* D` of a Weil divisor `D` along a modification `f : X ⟶ Y`: the
coefficient of `f_* D` at a prime divisor of `Y` is that of `D` at its strict transform. Prime
divisors contracted by `f` go to zero. -/
def pushforward : SchemeWeilDivisor X →+ SchemeWeilDivisor Y :=
  WeilDivisor.pullback (CodimensionOnePoint.strictTransform_injective f)

/-- The *strict transform* of a Weil divisor along a modification `f : X ⟶ Y`: the linear extension
of the strict transform of prime divisors. -/
def strictTransform : SchemeWeilDivisor Y →+ SchemeWeilDivisor X :=
  WeilDivisor.pushforward (CodimensionOnePoint.strictTransform f)

/-- The coefficient of `f_* D` at `y` is the coefficient of `D` at the strict transform of `y`. -/
@[simp]
theorem coeff_pushforward (D : SchemeWeilDivisor X) (y : CodimensionOnePoint Y) :
    (pushforward f D).coeff y = D.coeff (CodimensionOnePoint.strictTransform f y) :=
  WeilDivisor.coeff_pullback _ D y

/-- The coefficient of the strict transform of `D` at the strict transform of `y` is the coefficient
of `D` at `y`. -/
@[simp]
theorem coeff_strictTransform_strictTransform (D : SchemeWeilDivisor Y)
    (y : CodimensionOnePoint Y) :
    (strictTransform f D).coeff (CodimensionOnePoint.strictTransform f y) = D.coeff y :=
  WeilDivisor.coeff_pushforward_of_injective (CodimensionOnePoint.strictTransform_injective f) D y

/-- The strict transform of a prime divisor is a prime divisor. -/
@[simp]
theorem strictTransform_ofPoint (y : CodimensionOnePoint Y) :
    strictTransform f (.ofPoint y) = .ofPoint (CodimensionOnePoint.strictTransform f y) :=
  WeilDivisor.pushforward_ofPoint _ y

/-- The strict transform of a Weil divisor has coefficient zero at every contracted prime
divisor. -/
theorem coeff_strictTransform_of_mem_exceptionalLocus (D : SchemeWeilDivisor Y)
    {x : CodimensionOnePoint X} (hx : (x : X) ∈ f.exceptionalLocus) :
    (strictTransform f D).coeff x = 0 := by
  rw [strictTransform, WeilDivisor.pushforward_apply, WeilDivisor.coeff_eq_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun h ↦
    (CodimensionOnePoint.mem_range_strictTransform_iff f).mp h hx

/-- The coefficient of the strict transform of `D` at a prime divisor that is not contracted is the
coefficient of `D` at its image. -/
theorem coeff_strictTransform_of_notMem_exceptionalLocus (D : SchemeWeilDivisor Y)
    {x : CodimensionOnePoint X} (hx : (x : X) ∉ f.exceptionalLocus) :
    (strictTransform f D).coeff x =
      D.coeff ⟨f x, CodimensionOnePoint.coheight_apply_eq_one hx⟩ := by
  rw [← coeff_strictTransform_strictTransform f,
    (CodimensionOnePoint.strictTransform_eq_iff f).mpr rfl]

/-- **`f_*` is a retraction of the strict transform.** -/
@[simp]
theorem pushforward_strictTransform (D : SchemeWeilDivisor Y) :
    pushforward f (strictTransform f D) = D :=
  WeilDivisor.pullback_pushforward (CodimensionOnePoint.strictTransform_injective f) D

/-- The pushforward of a prime divisor that is not contracted is its image. -/
theorem pushforward_ofPoint {x : CodimensionOnePoint X} (hx : (x : X) ∉ f.exceptionalLocus) :
    pushforward f (.ofPoint x) =
      .ofPoint ⟨f x, CodimensionOnePoint.coheight_apply_eq_one hx⟩ := by
  obtain ⟨y, rfl⟩ := (CodimensionOnePoint.mem_range_strictTransform_iff f).mpr hx
  rw [← strictTransform_ofPoint, pushforward_strictTransform]
  exact congrArg _ (Subtype.ext (CodimensionOnePoint.apply_strictTransform f y).symm)

/-- **`f_*` kills exactly the exceptional divisors.** The pushforward of a Weil divisor vanishes
exactly when all of its components are contracted. -/
theorem pushforward_eq_zero_iff {D : SchemeWeilDivisor X} :
    pushforward f D = 0 ↔ ∀ x ∈ D.support, (x : X) ∈ f.exceptionalLocus := by
  refine (WeilDivisor.pullback_eq_zero_iff _).trans ⟨fun h x hx ↦ ?_, fun h y ↦ ?_⟩
  · by_contra hxe
    obtain ⟨y, rfl⟩ := (CodimensionOnePoint.mem_range_strictTransform_iff f).mpr hxe
    exact Finsupp.mem_support_iff.mp hx (h y)
  · by_contra hy
    exact CodimensionOnePoint.strictTransform_notMem_exceptionalLocus f y
      (h _ (Finsupp.mem_support_iff.mpr hy))

/-- A contracted prime divisor pushes forward to zero. -/
theorem pushforward_ofPoint_of_mem_exceptionalLocus {x : CodimensionOnePoint X}
    (hx : (x : X) ∈ f.exceptionalLocus) : pushforward f (.ofPoint x) = 0 :=
  (pushforward_eq_zero_iff f).mpr (by simpa using hx)

/-- Pushforward along a modification preserves the order of Weil divisors, in particular
effectivity. -/
theorem pushforward_mono : Monotone (pushforward f) :=
  WeilDivisor.pullback_mono _

/-- The strict transform along a modification preserves the order of Weil divisors. -/
theorem strictTransform_mono : Monotone (strictTransform f) := fun D E h ↦ by
  rw [← sub_nonneg, ← map_sub]
  exact WeilDivisor.pushforward_nonneg (sub_nonneg.mpr h) _

/-- The strict transform of an effective Weil divisor is effective. -/
theorem strictTransform_nonneg {D : SchemeWeilDivisor Y} (hD : 0 ≤ D) :
    0 ≤ strictTransform f D :=
  (map_zero (strictTransform f)).symm.trans_le (strictTransform_mono f hD)

/-- Pushforward of Weil divisors along the identity. -/
@[simp]
theorem pushforward_id (D : SchemeWeilDivisor Y) : pushforward (𝟙 Y) D = D :=
  WeilDivisor.ext fun y ↦ by simp

/-- The strict transform of Weil divisors along the identity. -/
@[simp]
theorem strictTransform_id (D : SchemeWeilDivisor Y) : strictTransform (𝟙 Y) D = D :=
  (pushforward_id _).symm.trans (pushforward_strictTransform (𝟙 Y) D)

/-- Pushforward of Weil divisors along modifications is functorial. -/
theorem pushforward_comp [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    (g : Y ⟶ Z) [IsModification g] (D : SchemeWeilDivisor X) :
    pushforward (f ≫ g) D = pushforward g (pushforward f D) :=
  WeilDivisor.ext fun z ↦ by simp [CodimensionOnePoint.strictTransform_comp]

/-- The strict transform of Weil divisors along modifications is functorial. -/
theorem strictTransform_comp [IsIntegral Z] [IsNormalScheme Z] [IsLocallyNoetherian Z]
    (g : Y ⟶ Z) [IsModification g] (D : SchemeWeilDivisor Z) :
    strictTransform (f ≫ g) D = strictTransform f (strictTransform g D) := by
  simp only [strictTransform, ← AddMonoidHom.comp_apply, ← WeilDivisor.pushforward_comp]
  congr 2
  exact funext (CodimensionOnePoint.strictTransform_comp f g)

section Small

variable [IsSmall f]

/-- Along a small modification, `f_*` reindexes Weil divisors by the bijection
`CodimensionOnePoint.equivOfIsSmall f` of prime divisors. -/
theorem domCongr_equivOfIsSmall (D : SchemeWeilDivisor X) :
    Finsupp.domCongr (CodimensionOnePoint.equivOfIsSmall f) D = pushforward f D :=
  WeilDivisor.ext fun y ↦ by
    rw [coeff_pushforward, Finsupp.domCongr_apply, WeilDivisor.coeff_eq_apply,
      Finsupp.equivMapDomain_apply, WeilDivisor.coeff_eq_apply,
      CodimensionOnePoint.equivOfIsSmall_symm_apply]

/-- **A small modification identifies Weil divisors**: `f_*` as an isomorphism, with inverse the
strict transform. -/
def pushforwardEquivOfIsSmall : SchemeWeilDivisor X ≃+ SchemeWeilDivisor Y :=
  Finsupp.domCongr (CodimensionOnePoint.equivOfIsSmall f)

/-- `pushforwardEquivOfIsSmall f` is the pushforward along `f`. -/
@[simp]
theorem pushforwardEquivOfIsSmall_apply (D : SchemeWeilDivisor X) :
    pushforwardEquivOfIsSmall f D = pushforward f D :=
  domCongr_equivOfIsSmall f D

/-- The inverse of `pushforwardEquivOfIsSmall f` is the strict transform along `f`. -/
@[simp]
theorem pushforwardEquivOfIsSmall_symm_apply (D : SchemeWeilDivisor Y) :
    (pushforwardEquivOfIsSmall f).symm D = strictTransform f D := by
  rw [AddEquiv.symm_apply_eq, pushforwardEquivOfIsSmall_apply, pushforward_strictTransform]

/-- For a small modification the strict transform is inverse to the pushforward. -/
@[simp]
theorem strictTransform_pushforward (D : SchemeWeilDivisor X) :
    strictTransform f (pushforward f D) = D := by
  rw [← pushforwardEquivOfIsSmall_apply, ← pushforwardEquivOfIsSmall_symm_apply,
    AddEquiv.symm_apply_apply]

end Small

/-- **`f_*` is the pushforward of cycles of codimension one.** Weighted by codimension, Mathlib's
pushforward of algebraic cycles along a modification agrees with `f_*` on Weil divisors. -/
theorem toAlgebraicCycle_pushforward (D : SchemeWeilDivisor X) :
    toAlgebraicCycle (pushforward f D) = (toAlgebraicCycle D).map f coheight coheight := by
  ext z
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  by_cases hz : coheight z = 1
  -- The only point over `z` is its strict transform, and `f` has residue degree one there.
  · let x := CodimensionOnePoint.strictTransform f ⟨z, hz⟩
    have hx : f x = z := CodimensionOnePoint.apply_strictTransform f ⟨z, hz⟩
    have hiso := f.mem_isoLocus_of_coheight_eq_one hz
    have hfib : f ⁻¹' {z} = {(x : X)} :=
      (f.subsingleton_preimage_singleton_of_mem_isoLocus hiso).eq_singleton_of_mem hx
    have hdeg : AlgebraicCycle.mapCoeff f coheight coheight x = 1 := by
      rw [AlgebraicCycle.mapCoeff, ite_eq_left (by rw [x.property]; exact (hx ▸ hz).symm),
        f.residueDegree_eq_one_of_isIso_morphismRestrict (U := f.isoLocus) (hx.symm ▸ hiso)]
    rw [hfib, finsum_mem_singleton, hdeg, Nat.cast_one, mul_one, toAlgebraicCycle_apply D x,
      toAlgebraicCycle_apply (pushforward f D) ⟨z, hz⟩, ← WeilDivisor.coeff_eq_apply,
      coeff_pushforward, WeilDivisor.coeff_eq_apply]
  -- A prime divisor over `z` changes codimension, so it does not contribute.
  · rw [toAlgebraicCycle_apply_of_coheight_ne_one _ _ hz, finsum_mem_eq_zero_of_forall_eq_zero]
    rintro x rfl
    by_cases hx : coheight x = 1
    · simp [AlgebraicCycle.mapCoeff, hx, Ne.symm hz]
    · rw [toAlgebraicCycle_apply_of_coheight_ne_one _ _ hx, zero_mul]

end Reduced

section Principal

variable [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  (f : X ⟶ Y) [IsModification f]

open WeilDivisor.OrderSystem (ofScheme)

/-- **`f_*` commutes with principal divisors.** For a rational function `g` on `Y`, the pushforward
of the divisor of `f^* g` is the divisor of `g`. -/
theorem pushforward_principalDivisor_functionFieldMap (g : Additive Y.functionFieldˣ) :
    pushforward f ((ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul))) =
      (ofScheme Y).principalDivisor g := by
  refine WeilDivisor.ext fun y ↦ ?_
  have := f.isIso_stalkMap_of_mem_isoLocus (x := (CodimensionOnePoint.strictTransform f y : X))
    (by simpa using f.mem_isoLocus_of_coheight_eq_one y.property)
  rw [coeff_pushforward, coeff_principalDivisor, coeff_principalDivisor, toMul_ofMul,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine (f.ord_functionFieldMap_of_isIso_stalkMap _).trans ?_
  rw [CodimensionOnePoint.apply_strictTransform]

/-- A principal divisor on the source of a modification `f` pushes forward to the principal divisor
of the same rational function, read on the target through the isomorphism of function fields. -/
theorem pushforward_principalDivisor (g : Additive X.functionFieldˣ) :
    pushforward f ((ofScheme X).principalDivisor g) =
      (ofScheme Y).principalDivisor
        (.ofMul (Units.map (inv f.functionFieldMap).hom.toMonoidHom g.toMul)) := by
  rw [← pushforward_principalDivisor_functionFieldMap f]
  congr 2
  exact Additive.toMul.injective (Units.ext (by simp))

/-- Pushforward along a modification preserves linear equivalence. -/
theorem linearlyEquivalent_pushforward {D E : SchemeWeilDivisor X}
    (h : (ofScheme X).LinearlyEquivalent D E) :
    (ofScheme Y).LinearlyEquivalent (pushforward f D) (pushforward f E) := by
  obtain ⟨g, hg⟩ := (ofScheme X).linearlyEquivalent_iff_exists_principalDivisor.mp h
  exact (ofScheme Y).linearlyEquivalent_iff_exists_principalDivisor.mpr
    ⟨_, by rw [← pushforward_principalDivisor f g, hg, map_sub]⟩

section Small

variable [IsSmall f]

/-- For a small modification, the strict transform of the divisor of a rational function `g` is the
divisor of `f^* g`. -/
theorem strictTransform_principalDivisor (g : Additive Y.functionFieldˣ) :
    strictTransform f ((ofScheme Y).principalDivisor g) =
      (ofScheme X).principalDivisor
        (.ofMul (Units.map f.functionFieldMap.hom.toMonoidHom g.toMul)) := by
  rw [← pushforward_principalDivisor_functionFieldMap f g, strictTransform_pushforward]

/-- **A small modification identifies divisor class groups**, by pushforward of divisors. -/
def classGroupEquivOfIsSmall : (ofScheme X).ClassGroup ≃+ (ofScheme Y).ClassGroup :=
  WeilDivisor.OrderSystem.classGroupCongr (CodimensionOnePoint.equivOfIsSmall f)
    (Units.mapEquiv (asIso f.functionFieldMap).symm.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive
    fun g ↦ by
      rw [domCongr_equivOfIsSmall, pushforward_principalDivisor]
      -- The two units are the image of `g` under `inv f.functionFieldMap`, by definition the
      -- inverse of the isomorphism `asIso f.functionFieldMap`.
      exact congrArg _ (Additive.toMul.injective (Units.ext rfl))

/-- `classGroupEquivOfIsSmall f` sends the class of `D` to the class of `f_* D`. -/
@[simp]
theorem classGroupEquivOfIsSmall_divisorClass (D : SchemeWeilDivisor X) :
    classGroupEquivOfIsSmall f ((ofScheme X).divisorClass D) =
      (ofScheme Y).divisorClass (pushforward f D) := by
  rw [classGroupEquivOfIsSmall, WeilDivisor.OrderSystem.classGroupCongr_divisorClass,
    domCongr_equivOfIsSmall]

/-- The inverse of `classGroupEquivOfIsSmall f` sends the class of `D` to the class of its strict
transform. -/
@[simp]
theorem classGroupEquivOfIsSmall_symm_divisorClass (D : SchemeWeilDivisor Y) :
    (classGroupEquivOfIsSmall f).symm ((ofScheme Y).divisorClass D) =
      (ofScheme X).divisorClass (strictTransform f D) := by
  rw [AddEquiv.symm_apply_eq, classGroupEquivOfIsSmall_divisorClass, pushforward_strictTransform]

end Small

end Principal

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
