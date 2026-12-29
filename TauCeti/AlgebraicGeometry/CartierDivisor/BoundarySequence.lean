/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.CartierDivisor.Units
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# The units–divisors–Picard sequence of an open subscheme

Let `X` be a Noetherian integral scheme whose local rings are factorial (for instance a regular
Noetherian integral scheme, by `TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`), let
`U ⊆ X` be a nonempty open subscheme, and let
`D : ι → CodimensionOnePoint X` be an injective family enumerating the codimension-one points of
`X` outside `U`; equivalently, the generic points of the pairwise distinct prime divisors
`D₁, …, D_r` making up the codimension-one part of `X ∖ U`. This file proves that

`Γ(X, 𝒪_X)ˣ → Γ(U, 𝒪_X)ˣ → ⊕ᵢ ℤ·[Dᵢ] → Pic(X) → Pic(U) → 0`

is exact (Hartshorne, Proposition II.6.5). The first map restricts units, the second records the
orders of vanishing of a unit on `U` along the boundary divisors
(`AlgebraicGeometry.Scheme.unitBoundaryDivisor`), the third sends `Σᵢ aᵢ [Dᵢ]` to the class of
`𝒪_X(Σᵢ aᵢ Dᵢ)`, and the last restricts line bundles to `U`.

The orders of a unit on `U` vanish at the codimension-one points of `U`, so its principal divisor
on `X` is the push-forward of its boundary divisor
(`AlgebraicGeometry.Scheme.pushforward_unitBoundaryDivisor`); this identifies the boundary divisor
with the Weil divisor of the Cartier divisor `AlgebraicGeometry.Scheme.unitDivisor`. Exactness
at the units holds on normal schemes by injectivity of the Cartier-to-Weil map and the Cartier
statement `AlgebraicGeometry.Scheme.unitDivisor_eq_zero_iff`. Exactness at the boundary divisors
is algebraic Hartogs' principle: a rational function whose divisor is supported on the boundary
has neither zeros nor poles on `U`, so it is a unit on `U` (`TauCeti.AlgebraicGeometry.Scheme`'s
`exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed`).
Exactness at `Pic(X)` and surjectivity onto `Pic(U)` follow from the open-immersion excision
results
`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_eq_one_iff_mem_closure_of_isOpenImmersion` and
`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_surjective_of_isOpenImmersion`.

## Main results

* `AlgebraicGeometry.Scheme.unitBoundaryDivisor`: the orders `(ord_{Dᵢ} f)ᵢ` of a unit `f` on `U`
  along the boundary divisors, and `AlgebraicGeometry.Scheme.toWeilDivisor_unitDivisor`, its
  comparison with the Cartier divisor `AlgebraicGeometry.Scheme.unitDivisor`.
* `AlgebraicGeometry.Scheme.exact_units_unitBoundaryDivisor`: exactness at `Γ(U, 𝒪_X)ˣ`.
* `AlgebraicGeometry.Scheme.exact_unitBoundaryDivisor_weilToLineBundleClassHom`: exactness at
  `⊕ᵢ ℤ·[Dᵢ]`.

Exactness at `Pic(X)` and the quotient form `Pic(X) / ⟨[D₁], …, [D_r]⟩ ≃ Pic(U)` are
`TauCeti.AlgebraicGeometry.LineBundleClass.exact_weilToLineBundleClassHom_pullbackHom` and
`TauCeti.AlgebraicGeometry.LineBundleClass.quotientRangeWeilToLineBundleClassHomEquiv` in
`TauCeti.AlgebraicGeometry.CartierDivisor.Excision`.

* `LineBundleClass.boundaryDivisorEquiv`: if every unit on `U` extends to a global unit and
  `Pic(U)` is trivial, then the boundary prime divisors freely generate `Pic(X)`.
* `LineBundleClass.primeDivisorClassEquiv`: for one boundary prime divisor, this gives
  `ℤ ≃+ Pic(X)` sending one to its class.

* `LineBundleClass.weightedDegree`: weights that give every principal divisor degree zero
  define an additive degree on the Picard group without any assumption on an open.
* `LineBundleClass.primeDivisorClassEquiv_symm_eq_weightedDegree`: under the hypotheses
  of the one-point equivalence and with such a weight taking value one at the boundary point,
  the inverse equivalence is this degree.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 6.5.
* W. Fulton, *Intersection Theory*, Proposition 1.8.
* [The Stacks Project, Tag 02RX](https://stacks.math.columbia.edu/tag/02RX) (Lemma 42.19.3).
* The exactness at the boundary divisors is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/CartierDivisor/Excision.lean`
  (`exact_weilToLineBundleClassHom_of_complement`).
-/

public section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (U : X.Opens) [Nonempty U] {ι : Type*}
  {D : ι → CodimensionOnePoint X} (hD : Function.Injective D)

/-- The **boundary divisor** of a unit `f` on a nonempty open subset `U`: the formal sum
`Σᵢ ord_{Dᵢ}(f) · [i]` of the orders of vanishing of `f`, viewed as a rational function on `X`,
along the codimension-one points `Dᵢ`. When the `Dᵢ` are the codimension-one points outside `U`,
the principal divisor of `f` on `X` is the push-forward of this divisor
(`AlgebraicGeometry.Scheme.pushforward_unitBoundaryDivisor`). -/
def unitBoundaryDivisor : Additive Γ(X, U)ˣ →+ WeilDivisor ι :=
  (WeilDivisor.pullback hD).comp ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor.comp
    (regularUnitToFunctionField X U).toAdditive)

/-- The boundary divisor of a unit `f` is the restriction to the `Dᵢ` of the principal Weil
divisor of `f`. -/
theorem unitBoundaryDivisor_apply (f : Γ(X, U)ˣ) :
    X.unitBoundaryDivisor U hD (Additive.ofMul f) =
      WeilDivisor.pullback hD ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (regularUnitToFunctionField X U f))) := by
  simp [unitBoundaryDivisor]

/-- The coefficient of the boundary divisor of a unit `f` at `i` is the order of `f` along `Dᵢ`. -/
@[simp]
theorem coeff_unitBoundaryDivisor (f : Γ(X, U)ˣ) (i : ι) :
    WeilDivisor.coeff (X.unitBoundaryDivisor U hD (Additive.ofMul f)) i =
      X.ord (X.germToFunctionField U f) (D i) := by
  simp [unitBoundaryDivisor_apply, WeilDivisor.coeff_pullback,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, regularUnitToFunctionField_apply]

variable {U}

/-- If every codimension-one point outside `U` is one of the `Dᵢ`, then the principal Weil divisor
of a unit `f` on `U` is the push-forward of its boundary divisor: `f` has neither zeros nor poles
at the codimension-one points of `U`. -/
theorem pushforward_unitBoundaryDivisor
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U → x ∈ Set.range D) (f : Γ(X, U)ˣ) :
    WeilDivisor.pushforward D (X.unitBoundaryDivisor U hD (Additive.ofMul f)) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (regularUnitToFunctionField X U f)) := by
  rw [unitBoundaryDivisor_apply]
  refine WeilDivisor.pushforward_pullback_of_support_subset hD _ fun x hx ↦ hU x fun hxU ↦ ?_
  simp only [Finset.mem_coe, WeilDivisor.mem_support_iff,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_regularUnitToFunctionField U f x hxU, ne_self_iff_false] at hx

/-- If every codimension-one point outside `U` is one of the `Dᵢ`, the Weil divisor of the Cartier
divisor `unitDivisor X U f` of a unit `f` on `U` is the push-forward of its boundary divisor. -/
theorem toWeilDivisor_unitDivisor
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U → x ∈ Set.range D) (f : Γ(X, U)ˣ) :
    (unitDivisor X U (Additive.ofMul f)).toWeilDivisor =
      WeilDivisor.pushforward D (X.unitBoundaryDivisor U hD (Additive.ofMul f)) := by
  rw [unitDivisor_apply, ← toMul_ofMul (regularUnitToFunctionField X U f),
    toWeilDivisor_principalCartierDivisor, X.pushforward_unitBoundaryDivisor hD hU]

/-- **Exactness at the units on `U`.** On a normal scheme, if every codimension-one point outside
`U` is one of the `Dᵢ`, then a unit on `U` has zero boundary divisor exactly when it is the
restriction of a global unit of `X`. -/
theorem exact_units_unitBoundaryDivisor [IsNormalScheme X]
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U → x ∈ Set.range D) :
    Function.Exact (Units.map ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom :
      Γ(X, ⊤) →* Γ(X, U))).toAdditive
      (X.unitBoundaryDivisor U hD) := by
  intro f
  obtain ⟨f, rfl⟩ : ∃ f' : Γ(X, U)ˣ, Additive.ofMul f' = f := ⟨f.toMul, rfl⟩
  have hinj : Function.Injective (WeilDivisor.pushforward D) :=
    Function.LeftInverse.injective (WeilDivisor.pullback_pushforward hD)
  rw [← map_eq_zero_iff _ hinj, ← X.toWeilDivisor_unitDivisor hD hU,
    toWeilDivisor_eq_zero_iff, unitDivisor_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨Additive.ofMul g, by rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, hg]⟩
  · rintro ⟨g, hg⟩
    refine ⟨g.toMul, Additive.ofMul.injective ?_⟩
    rw [← hg, MonoidHom.toAdditive_apply_apply]

/-- **Exactness at the boundary divisors.** If the codimension-one points outside `U` are the
`Dᵢ`, then a formal sum `Σᵢ aᵢ [Dᵢ]` has trivial line-bundle class on `X` exactly when it is the
boundary divisor of a unit on `U`. -/
theorem exact_unitBoundaryDivisor_weilToLineBundleClassHom
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D) :
    Function.Exact (X.unitBoundaryDivisor U hD)
      ((weilToLineBundleClassHom X).comp (WeilDivisor.pushforward D)) := by
  intro a
  rw [AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker, ker_weilToLineBundleClassHom,
    WeilDivisor.OrderSystem.mem_principalSubgroup]
  constructor
  · rintro ⟨g, hg⟩
    -- The rational function `g` has no zeros or poles on `U`, so it is a unit on `U`.
    have hzero (y : CodimensionOnePoint X) (hy : (y : X) ∈ U) :
        X.ord ((g.toMul : X.functionFieldˣ) : X.functionField) y = 0 := by
      have hyD : y ∉ Set.range D := fun h ↦ (hU y).mpr h hy
      have hcoeff := congrArg (fun E ↦ WeilDivisor.coeff E y) hg
      simp only [WeilDivisor.OrderSystem.coeff_principalDivisor,
        WeilDivisor.OrderSystem.ofScheme_ord, SchemeWeilDivisor.orderAt_apply] at hcoeff
      rw [hcoeff, WeilDivisor.coeff_eq_apply, WeilDivisor.pushforward_apply]
      exact Finsupp.mapDomain_of_notMem_range _ _ hyD
    obtain ⟨f, hf⟩ := exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed
      (fun _ _ ↦ inferInstance) hzero
    refine ⟨Additive.ofMul f, ?_⟩
    have hfg : regularUnitToFunctionField X U f = g.toMul := by
      ext
      simp [← hf, regularUnitToFunctionField_apply]
    rw [← WeilDivisor.pullback_pushforward hD a, ← hg, unitBoundaryDivisor_apply, hfg,
      ofMul_toMul]
  · rintro ⟨f, rfl⟩
    exact ⟨Additive.ofMul (regularUnitToFunctionField X U f.toMul),
      (X.pushforward_unitBoundaryDivisor hD (fun x ↦ (hU x).mp) f.toMul).symm⟩

end

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry Scheme.CartierDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {U : X.Opens} [Nonempty U] [Subsingleton (LineBundleClass U.toScheme)]
  {ι : Type*} {D : ι → CodimensionOnePoint X}
  (hD : Function.Injective D)
  (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D)
  (hunits : Function.Surjective (Units.map
    ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom : Γ(X, ⊤) →* Γ(X, U))))

/-- On an integral Noetherian scheme with factorial stalks, a weight giving degree zero to
every principal divisor defines an integer degree on the Picard group. -/
def weightedDegree (w : CodimensionOnePoint X → ℤ)
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w) :
    Additive (LineBundleClass X) →+ ℤ :=
  (WeilDivisor.OrderSystem.weightedDegreeClass w hw).comp
    (weilClassGroupAddEquivLineBundleClass X).symm.toAddMonoidHom

/-- Weighted degree on the Picard group evaluates the degree of the associated divisor class. -/
theorem weightedDegree_apply (w : CodimensionOnePoint X → ℤ)
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w)
    (L : Additive (LineBundleClass X)) :
    weightedDegree w hw L = WeilDivisor.OrderSystem.weightedDegreeClass w hw
      ((weilClassGroupAddEquivLineBundleClass X).symm L) := (rfl)

/-- The class of a Weil divisor has its weighted degree when principal divisors have degree
zero for the given weight. -/
@[simp]
theorem weightedDegree_weilToLineBundleClassHom (w : CodimensionOnePoint X → ℤ)
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w)
    (A : SchemeWeilDivisor X) :
    weightedDegree w hw (weilToLineBundleClassHom X A) = WeilDivisor.weightedDegree w A := by
  rw [weightedDegree_apply, weilClassGroupAddEquivLineBundleClass_symm_weilToLineBundleClassHom,
    WeilDivisor.OrderSystem.weightedDegreeClass_divisorClass]

/-- If the Picard group of a nonempty open is trivial and every unit on it extends to a global
unit, the boundary prime divisors freely generate the Picard group of a locally factorial
integral Noetherian scheme. The family `D` lists the codimension-one points outside `U` once. -/
def boundaryDivisorEquiv
    (hD : Function.Injective D)
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D)
    (hunits : Function.Surjective (Units.map
      ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom : Γ(X, ⊤) →* Γ(X, U)))) :
    WeilDivisor ι ≃+ Additive (LineBundleClass X) :=
  AddEquiv.ofBijective ((weilToLineBundleClassHom X).comp (WeilDivisor.pushforward D)) (by
    have := IsNormalScheme.of_uniqueFactorizationMonoid_stalk (X := X)
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
      obtain ⟨f, hf⟩ := (X.exact_unitBoundaryDivisor_weilToLineBundleClassHom hD hU a).mp ha
      rw [← hf]
      obtain ⟨g, hg⟩ := hunits f.toMul
      exact (X.exact_units_unitBoundaryDivisor hD (fun x ↦ (hU x).mp) f).mpr
        ⟨Additive.ofMul g, congrArg Additive.ofMul hg⟩
    · exact fun a ↦ (exact_weilToLineBundleClassHom_pullbackHom hU a).mp
        (Subsingleton.elim _ _))

/-- The boundary equivalence sends a divisor to the class of its push-forward on `X`. -/
@[simp]
theorem boundaryDivisorEquiv_apply (a : WeilDivisor ι) :
    boundaryDivisorEquiv hD hU hunits a =
      weilToLineBundleClassHom X (WeilDivisor.pushforward D a) :=
  (rfl)

variable (η : CodimensionOnePoint X)
  (hη : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x = η)

/-- With one boundary prime divisor, trivial Picard group on the open and extension of units,
the class of that divisor identifies the integers with the Picard group of the scheme. -/
def primeDivisorClassEquiv
    (hunits : Function.Surjective (Units.map
      ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom : Γ(X, ⊤) →* Γ(X, U))))
    (η : CodimensionOnePoint X)
    (hη : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x = η) :
    ℤ ≃+ Additive (LineBundleClass X) :=
  (Finsupp.uniqueAddEquiv ()).symm.trans
    (boundaryDivisorEquiv (D := fun _ : Unit ↦ η) (Function.injective_of_subsingleton _)
      (fun x ↦ by simp [hη]) hunits)

/-- The integer `n` corresponds to the `n`th power of the boundary prime divisor class. -/
@[simp]
theorem primeDivisorClassEquiv_apply (n : ℤ) :
    primeDivisorClassEquiv hunits η hη n = Additive.ofMul (primeDivisorClass η ^ n) := by
  simp only [primeDivisorClassEquiv, AddEquiv.trans_apply, boundaryDivisorEquiv_apply]
  rw [Finsupp.uniqueAddEquiv_symm_apply, WeilDivisor.single_eq_zsmul_ofPoint]
  rw [map_zsmul, WeilDivisor.pushforward_ofPoint, map_zsmul, weilToLineBundleClassHom_ofPoint,
    ofMul_zpow]

/-- If the unique missing prime has weight one and principal divisors have weighted degree
zero, the inverse of the one-point equivalence is the weighted degree on the Picard group.
The nonempty open must have trivial Picard group and every unit on it must extend globally. -/
theorem primeDivisorClassEquiv_symm_eq_weightedDegree
    {w : CodimensionOnePoint X → ℤ}
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero w) (hηw : w η = 1) :
    (primeDivisorClassEquiv hunits η hη).symm.toAddMonoidHom = weightedDegree w hw := by
  refine AddMonoidHom.ext fun L ↦ ?_
  obtain ⟨n, rfl⟩ := (primeDivisorClassEquiv hunits η hη).surjective L
  rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  rw [primeDivisorClassEquiv_apply, ofMul_zpow, map_zsmul, ← weilToLineBundleClassHom_ofPoint]
  rw [weightedDegree_weilToLineBundleClassHom, WeilDivisor.weightedDegree_ofPoint, hηw]
  simp

end

end TauCeti.AlgebraicGeometry.LineBundleClass
