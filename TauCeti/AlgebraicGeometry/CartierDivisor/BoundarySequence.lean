/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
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
at the units then follows from the Cartier statement
`AlgebraicGeometry.Scheme.unitDivisor_eq_zero_iff`. Exactness at the boundary divisors is algebraic
Hartogs' principle: a rational function whose divisor is supported on the boundary has neither
zeros nor poles on `U`, so it is a unit on `U` (`TauCeti.AlgebraicGeometry.Scheme`'s
`exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed`).
Exactness at `Pic(X)` and surjectivity onto `Pic(U)` are the open-immersion excision results
`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_eq_one_iff_mem_closure_of_isOpenImmersion` and
`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_surjective_of_isOpenImmersion`.

## Main results

* `TauCeti.AlgebraicGeometry.CodimensionOnePoint.notMem_iff_mem_range_of_compl_eq_iUnion_closure`:
  if `X ∖ U` is the union of the prime divisors `closure {Dᵢ}`, the `Dᵢ` are exactly the
  codimension-one points outside `U`.
* `AlgebraicGeometry.Scheme.unitBoundaryDivisor`: the orders `(ord_{Dᵢ} f)ᵢ` of a unit `f` on `U`
  along the boundary divisors, and `AlgebraicGeometry.Scheme.toWeilDivisor_unitDivisor`, its
  comparison with the Cartier divisor `AlgebraicGeometry.Scheme.unitDivisor`.
* `AlgebraicGeometry.Scheme.exact_units_unitBoundaryDivisor`: exactness at `Γ(U, 𝒪_X)ˣ`.
* `AlgebraicGeometry.Scheme.exact_unitBoundaryDivisor_weilToLineBundleClassHom`: exactness at
  `⊕ᵢ ℤ·[Dᵢ]`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.exact_weilToLineBundleClassHom_pullbackHom`:
  exactness at `Pic(X)`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.quotientRangeWeilToLineBundleClassHomEquiv`:
  `Pic(X) / ⟨[D₁], …, [D_r]⟩ ≃ Pic(U)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 6.5.
* W. Fulton, *Intersection Theory*, Proposition 1.8.
* [The Stacks Project, Tag 02RX](https://stacks.math.columbia.edu/tag/02RX) (Lemma 42.19.3).
* The exactness at the boundary divisors and at `Pic(X)` is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/CartierDivisor/Excision.lean`
  (`exact_weilToLineBundleClassHom_of_complement`,
  `surjective_weilToLineBundleClassHom_of_complement` and
  `quotientPrimeDivisorSpanComplEquiv`).
-/

public section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

universe u

namespace TauCeti.AlgebraicGeometry.CodimensionOnePoint

/-- A codimension-one point lies outside an open subset `U` exactly when it is the generic point
of one of the prime divisors `closure {Dᵢ}` whose union is the complement of `U`. This converts
a description of `X ∖ U` as a union of prime divisors into the hypothesis on codimension-one
points used throughout this file. -/
theorem notMem_iff_mem_range_of_compl_eq_iUnion_closure {X : _root_.AlgebraicGeometry.Scheme.{u}}
    {U : X.Opens} {ι : Type*}
    {D : ι → CodimensionOnePoint X} (h : (U : Set X)ᶜ = ⋃ i, closure {(D i : X)})
    (x : CodimensionOnePoint X) : (x : X) ∉ U ↔ x ∈ Set.range D := by
  constructor
  · intro hx
    have hx' : (x : X) ∈ (U : Set X)ᶜ := hx
    rw [h, Set.mem_iUnion] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, eq_of_specializes (specializes_iff_mem_closure.mpr hi)⟩
  · rintro ⟨i, rfl⟩
    have hi : (D i : X) ∈ ⋃ j, closure {(D j : X)} :=
      Set.mem_iUnion.mpr ⟨i, subset_closure rfl⟩
    rw [← h] at hi
    exact hi

end TauCeti.AlgebraicGeometry.CodimensionOnePoint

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
  (WeilDivisor.pullback hD).comp ((WeilDivisor.OrderSystem.ofScheme X).principalHom.comp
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
  rw [unitBoundaryDivisor_apply, WeilDivisor.coeff_pullback,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, toMul_ofMul]
  simp [regularUnitToFunctionField_apply]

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
  rw [Finset.mem_coe, WeilDivisor.mem_support_iff,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_regularUnitToFunctionField U f x hxU] at hx
  exact hx rfl

/-- If every codimension-one point outside `U` is one of the `Dᵢ`, the Weil divisor of the Cartier
divisor `unitDivisor X U f` of a unit `f` on `U` is the push-forward of its boundary divisor. -/
theorem toWeilDivisor_unitDivisor
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U → x ∈ Set.range D) (f : Γ(X, U)ˣ) :
    (unitDivisor X U (Additive.ofMul f)).toWeilDivisor =
      WeilDivisor.pushforward D (X.unitBoundaryDivisor U hD (Additive.ofMul f)) := by
  rw [unitDivisor_apply, ← toMul_ofMul (regularUnitToFunctionField X U f),
    toWeilDivisor_principalCartierDivisor, X.pushforward_unitBoundaryDivisor hD hU]

/-- **Exactness at the units on `U`.** If every codimension-one point outside `U` is one of the
`Dᵢ`, then a unit on `U` has zero boundary divisor exactly when it is the restriction of a global
unit of `X`. -/
theorem exact_units_unitBoundaryDivisor [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U → x ∈ Set.range D) :
    Function.Exact (Units.map ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom :
      Γ(X, ⊤) →* Γ(X, U))).toAdditive
      (X.unitBoundaryDivisor U hD) := by
  intro f
  obtain ⟨f, rfl⟩ : ∃ f' : Γ(X, U)ˣ, Additive.ofMul f' = f := ⟨f.toMul, rfl⟩
  have hinj : Function.Injective (WeilDivisor.pushforward D) :=
    Function.LeftInverse.injective (WeilDivisor.pullback_pushforward hD)
  rw [← map_eq_zero_iff _ hinj, ← X.toWeilDivisor_unitDivisor hD hU,
    ← toWeilDivisorAddEquiv_apply, AddEquiv.map_eq_zero_iff, unitDivisor_eq_zero_iff]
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
      rw [hcoeff, WeilDivisor.pushforward_apply, WeilDivisor.coeff,
        Finsupp.mapDomain_of_notMem_range _ _ hyD]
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

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] {U : X.Opens} {ι : Type*}
  {D : ι → CodimensionOnePoint X}

/-- **Exactness at `Pic(X)`.** If the codimension-one points outside `U` are the `Dᵢ`, then a line
bundle on `X` becomes trivial on `U` exactly when it is `𝒪_X(Σᵢ aᵢ Dᵢ)` for some integers `aᵢ`. -/
theorem exact_weilToLineBundleClassHom_pullbackHom
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D) :
    Function.Exact ((weilToLineBundleClassHom X).comp (WeilDivisor.pushforward D))
      (pullbackHom U.ι).toAdditive := by
  intro b
  rw [MonoidHom.toAdditive_apply_apply, pullbackHom_apply, ← ofMul_one,
    Additive.ofMul.apply_eq_iff_eq, pullback_eq_one_iff_mem_closure_of_isOpenImmersion,
    Scheme.Opens.range_ι]
  constructor
  · intro hb
    refine Subgroup.closure_induction
      (p := fun c _ ↦ ∃ a, (weilToLineBundleClassHom X).comp (WeilDivisor.pushforward D) a =
        Additive.ofMul c) ?_ ⟨0, by simp⟩ ?_ ?_ hb
    · rintro _ ⟨η, hη, rfl⟩
      obtain ⟨i, rfl⟩ := (hU η).mp hη
      exact ⟨WeilDivisor.ofPoint i, by
        rw [AddMonoidHom.comp_apply, WeilDivisor.pushforward_ofPoint,
          weilToLineBundleClassHom_ofPoint]⟩
    · rintro _ _ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, ofMul_mul]⟩
    · rintro _ _ ⟨a, ha⟩
      exact ⟨-a, by rw [map_neg, ha, ofMul_inv]⟩
  · rintro ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => rw [map_add, toMul_add]; exact mul_mem h₁ h₂
    | single i n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, toMul_zsmul, AddMonoidHom.comp_apply,
        WeilDivisor.pushforward_ofPoint, weilToLineBundleClassHom_ofPoint, toMul_ofMul]
      refine zpow_mem (Subgroup.subset_closure ?_) n
      exact ⟨D i, (hU (D i)).mpr ⟨i, rfl⟩, rfl⟩

/-- **Picard excision as a quotient.** If the codimension-one points outside `U` are the `Dᵢ`,
restriction to `U` identifies `Pic(X)` modulo the classes of the prime divisors `Dᵢ` with
`Pic(U)`. -/
def quotientRangeWeilToLineBundleClassHomEquiv
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D) :
    Additive (LineBundleClass X) ⧸
        ((weilToLineBundleClassHom X).comp (WeilDivisor.pushforward D)).range ≃+
      Additive (LineBundleClass U) :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (exact_weilToLineBundleClassHom_pullbackHom hU).addMonoidHom_ker_eq.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ fun b ↦ by
      obtain ⟨a, ha⟩ := pullback_surjective_of_isOpenImmersion U.ι b.toMul
      exact ⟨Additive.ofMul a, by
        rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, pullbackHom_apply, ha, ofMul_toMul]⟩)

/-- The excision equivalence sends the class of a line bundle on `X` to its restriction to `U`. -/
@[simp]
theorem quotientRangeWeilToLineBundleClassHomEquiv_mk
    (hU : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range D) (a : LineBundleClass X) :
    quotientRangeWeilToLineBundleClassHomEquiv hU (QuotientAddGroup.mk (Additive.ofMul a)) =
      Additive.ofMul (pullback U.ι a) := by
  rw [quotientRangeWeilToLineBundleClassHomEquiv, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk, ← pullbackHom_apply, ← toMul_ofMul a,
    ← MonoidHom.toAdditive_apply_apply, ofMul_toMul]
  -- `quotientKerEquivOfSurjective` is `kerLift` on representatives.
  exact QuotientAddGroup.kerLift_mk (pullbackHom U.ι).toAdditive (Additive.ofMul a)

end

end TauCeti.AlgebraicGeometry.LineBundleClass
