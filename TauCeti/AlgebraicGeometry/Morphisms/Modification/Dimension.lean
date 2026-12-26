/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.KrullDimension.DimensionInequality
import TauCeti.Topology.KrullDimension.Basic

/-!
# Birational morphisms do not raise dimension

Let `f : X ⟶ Y` be a dominant morphism of integral schemes, locally of finite type over a locally
Noetherian `Y`, which induces an isomorphism `K(Y) ≅ K(X)` of function fields, for instance a
modification. Over affine opens `U ∋ f x` and `V ∋ x` with `V ⊆ f⁻¹ U`, the ring `Γ(X, V)` is a
finitely generated `Γ(Y, U)`-algebra contained in the common fraction field, hence algebraic over
`Γ(Y, U)`, and the dimension inequality (`Ideal.height_le_height_of_isAlgebraic`) gives
`dim 𝒪_{X,x} ≤ dim 𝒪_{Y,f x}`. No catenarity of `Y` is needed. Consequently a modification of an
integral locally Noetherian scheme by an integral scheme does not raise the Krull dimension; for
instance, every modification of the spectrum of a two-dimensional Noetherian local domain by an
integral scheme is a scheme of dimension at most two.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isAlgebraic_appLE_of_isIso_functionFieldMap`: along a dominant
  morphism of integral schemes inducing an isomorphism of function fields, the sections over a
  nonempty open are algebraic over the sections over an affine open below it.
* `AlgebraicGeometry.Scheme.Hom.ringKrullDim_stalk_le_of_isIso_functionFieldMap`: such a morphism,
  locally of finite type over a locally Noetherian scheme, does not raise the dimension of local
  rings.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_isIso_functionFieldMap` and
  `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: nor the dimension of the
  scheme.

## References

* [Stacks Project, Lemma 10.113.1](https://stacks.math.columbia.edu/tag/02IJ), the dimension
  inequality.
* [Stacks Project, Lemma 29.53.1](https://stacks.math.columbia.edu/tag/02JU), dimension of local
  rings along morphisms locally of finite type between integral schemes.
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
  [IsIso f.functionFieldMap]

/-- **Sections of a birational morphism are algebraic.** Let `f : X ⟶ Y` be a dominant morphism of
integral schemes inducing an isomorphism `K(Y) ≅ K(X)` of function fields. For an affine open `U`
of `Y` and a nonempty open `V ⊆ f⁻¹ U`, the ring `Γ(X, V)` is algebraic over `Γ(Y, U)` along
`f.appLE U V e`: every section `b` satisfies `a₂ b = a₁` for some `a₁, a₂ ∈ Γ(Y, U)` with
`a₂ ≠ 0`, as `K(Y) = Frac Γ(Y, U)`. -/
theorem isAlgebraic_appLE_of_isIso_functionFieldMap {U : Y.Opens} (hU : IsAffineOpen U)
    (V : X.Opens) [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) :
    letI := (f.appLE U V e).hom.toAlgebra
    Algebra.IsAlgebraic Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  have : Nonempty U := ⟨⟨_, e (Classical.arbitrary V).property⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  refine ⟨fun b ↦ ?_⟩
  -- The germ of `b` is the pullback of a rational function `a₁ / a₂` on `U`.
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso f.functionFieldMap).2
    (X.germToFunctionField V b)
  obtain ⟨a₁, a₂, ha₂, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Y, U)) c
  have ha₂' : a₂ ≠ 0 := nonZeroDivisors.ne_zero ha₂
  have hcomm (a : Γ(Y, U)) : X.germToFunctionField V (f.appLE U V e a) =
      f.functionFieldMap (Y.germToFunctionField U a) :=
    ConcreteCategory.congr_hom (f.appLE_germToFunctionField U V e) a
  -- So `a₂ b = a₁` in `Γ(X, V)`, which embeds into `K(X)`.
  have hb : f.appLE U V e a₂ * b = f.appLE U V e a₁ := by
    refine X.germToFunctionField_injective V ?_
    have h₂ : (Y.germToFunctionField U a₂ : Y.functionField) ≠ 0 :=
      (map_ne_zero_iff _ (Y.germToFunctionField_injective U)).mpr ha₂'
    rw [map_mul, hcomm, hcomm, ← hc, ← map_mul, RingHom.algebraMap_toAlgebra,
      mul_div_cancel₀ _ h₂]
  refine ⟨Polynomial.C a₂ * Polynomial.X - Polynomial.C a₁, fun h ↦ ha₂' ?_, ?_⟩
  · simpa using congrArg (fun p : Polynomial Γ(Y, U) ↦ p.coeff 1) h
  · simp [RingHom.algebraMap_toAlgebra, hb]

/-- **Birational morphisms do not raise the dimension of local rings** (Stacks, Lemma 29.53.1
(02JU), from the dimension inequality). Let `f : X ⟶ Y` be a dominant morphism of integral
schemes, locally of finite type over a locally Noetherian `Y`, inducing an isomorphism of function
fields. Then `dim 𝒪_{X,x} ≤ dim 𝒪_{Y,f x}` for every point `x`. -/
theorem ringKrullDim_stalk_le_of_isIso_functionFieldMap [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ ringKrullDim (Y.presheaf.stalk (f x)) := by
  -- Choose affine opens `U ∋ f x` and `V ∋ x` with `V ⊆ f⁻¹ U`. The two local rings are the
  -- localizations of `Γ(Y, U) ⟶ Γ(X, V)` at the primes of `f x` and `x`.
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (U := f ⁻¹ᵁ U) (x := x) hxU
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hft := LocallyOfFiniteType.finiteType_appLE (f := f) hU hV e
  have halg := f.isAlgebraic_appLE_of_isIso_functionFieldMap hU V e
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  algebraize [(f.appLE U V e).hom]
  have : FaithfulSMul Γ(Y, U) Γ(X, V) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (f.appLE_injective_of_isDominant U V e)
  set q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  set p := (hU.primeIdealOf ⟨f x, e hxV⟩).asIdeal
  have : q.LiesOver p := ⟨(congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e hxV)).symm⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, e hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have := hU.isLocalization_stalk ⟨f x, e hxV⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height p]
  exact WithBot.coe_le_coe.mpr (Ideal.height_le_height_of_isAlgebraic p q)

/-- **Birational morphisms do not raise dimension.** A dominant morphism of integral schemes,
locally of finite type over a locally Noetherian scheme and inducing an isomorphism of function
fields, has `dim X ≤ dim Y`. -/
theorem topologicalKrullDim_le_of_isIso_functionFieldMap [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight X]
  refine iSup_le fun x ↦ ?_
  rw [← ringKrullDim_stalk_eq_coheight]
  exact (f.ringKrullDim_stalk_le_of_isIso_functionFieldMap x).trans
    ((ringKrullDim_stalk_eq_coheight (f x)).trans_le (TauCeti.coheight_le_topologicalKrullDim _))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

/-- **Modifications do not raise dimension.** A modification `f : X ⟶ Y` of an integral locally
Noetherian scheme by an integral scheme has `dim X ≤ dim Y`. -/
theorem topologicalKrullDim_le {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsModification f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y :=
  f.topologicalKrullDim_le_of_isIso_functionFieldMap

end TauCeti.AlgebraicGeometry.IsModification
