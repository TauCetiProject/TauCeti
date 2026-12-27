/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.FunctionField
import TauCeti.RingTheory.KrullDimension.DimensionInequality
import TauCeti.Topology.KrullDimension.Basic

/-!
# Dimension does not grow along generically algebraic morphisms of finite type

Let `f : X ⟶ Y` be a dominant morphism locally of finite type between integral schemes, with `Y`
locally Noetherian, such that the function field `K(X)` is algebraic over `K(Y)`. Then every point
`x` of `X` has coheight at most that of `f x`, the Krull dimension of the local ring
`𝒪_{X,x}` being at most that of `𝒪_{Y,f x}`
(`AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`), so `dim X ≤ dim Y`
(`AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_isAlgebraic`). On affine charts
`Spec B ⟶ Spec A` this is the dimension inequality `ht Q ≤ ht (Q ∩ A)` for the algebraic
extension `A ⊆ B` of finite type (`Ideal.height_le_height_under_of_isAlgebraic`).

A modification of integral schemes is birational, so this applies to it: a modification of an
integral locally Noetherian scheme of dimension at most `d` has dimension at most `d`
(`TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`). For instance a normal
modification of a two-dimensional Noetherian local domain is a surface, to which Zariski's
domination by point blowups applies.

## Main results

* `AlgebraicGeometry.Scheme.Hom.coheight_le_coheight_apply_of_isAlgebraic`: the coheight of a point
  is at most the coheight of its image.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_isAlgebraic`: the dimension of the
  source is at most that of the target.
* `TauCeti.AlgebraicGeometry.IsModification.coheight_le` and
  `TauCeti.AlgebraicGeometry.IsModification.topologicalKrullDim_le`: the same for modifications.

## References

* [The Stacks Project, Lemma 10.113.1 (02IJ)](https://stacks.math.columbia.edu/tag/02IJ), the
  dimension inequality.
* H. Matsumura, *Commutative Ring Theory*, Theorem 15.5.
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The dimension inequality for generically algebraic morphisms.** Let `f : X ⟶ Y` be a
dominant morphism locally of finite type between integral schemes, with `Y` locally Noetherian and
`K(X)` algebraic over `K(Y)`. Then the coheight of every point of `X`, the Krull dimension of its
local ring, is at most the coheight of its image. -/
theorem coheight_le_coheight_apply_of_isAlgebraic [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [IsDominant f]
    (hf : letI := f.functionFieldMap.hom.toAlgebra
      Algebra.IsAlgebraic Y.functionField X.functionField) (x : X) :
    coheight x ≤ coheight (f x) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) hxV
  replace hUV : U ≤ f ⁻¹ᵁ V := hUV
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Nonempty V := ⟨⟨f x, hxV⟩⟩
  -- The chart `Γ(Y, V) ⟶ Γ(X, U)`: an injective homomorphism of finite type from a Noetherian
  -- ring to a domain.
  algebraize [(f.appLE V U hUV).hom]
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : FaithfulSMul Γ(Y, V) Γ(X, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.appLE_injective_of_isDominant V U hUV)
  have : Algebra.FiniteType Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨V, hV⟩ ⟨U, hU⟩ hUV
  -- It is algebraic, because the function fields are its fraction fields.
  let _ : Algebra Γ(Y, V) X.functionField :=
    ((algebraMap Y.functionField X.functionField).comp
      (algebraMap Γ(Y, V) Y.functionField)).toAlgebra
  have : IsScalarTower Γ(Y, V) Y.functionField X.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, V) Γ(X, U) X.functionField := .of_algebraMap_eq' <| by
    have h := congrArg CommRingCat.Hom.hom (f.appLE_germToFunctionField V U hUV)
    simp only [CommRingCat.hom_comp] at h
    exact h.symm
  have := functionField_isFractionRing_of_isAffineOpen Y V hV
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : Module.IsTorsionFree Γ(Y, V) X.functionField :=
    .trans_faithfulSMul Γ(Y, V) Γ(X, U) X.functionField
  have : Algebra.IsAlgebraic Γ(Y, V) Γ(X, U) :=
    (IsFractionRing.isAlgebraic_iff' Γ(Y, V) Γ(X, U) X.functionField).mpr
      ((IsFractionRing.comap_isAlgebraic_iff (K := Y.functionField)).mpr hf)
  -- The prime of `x` contracts to the prime of `f x`, and heights are coheights on both charts.
  have hcontract : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.under Γ(Y, V) =
      (hV.primeIdealOf ⟨f x, hxV⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE V hV U hU hUV hxU)
  let q : Spec Γ(Y, V) := hV.primeIdealOf ⟨f x, hxV⟩
  let Q : Spec Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  have htarget : coheight (f x) = coheight q := by
    rw [← coheight_eq_of_isOpenImmersion hV.fromSpec, hV.fromSpec_primeIdealOf]
  have hsource : coheight x = coheight Q := by
    rw [← coheight_eq_of_isOpenImmersion hU.fromSpec, hU.fromSpec_primeIdealOf]
  rw [htarget, hsource, ← idealHeight_eq_coheight, ← idealHeight_eq_coheight, ← hcontract]
  exact Ideal.height_le_height_under_of_isAlgebraic _

/-- **Dimension does not grow along generically algebraic morphisms.** Let `f : X ⟶ Y` be a
dominant morphism locally of finite type between integral schemes, with `Y` locally Noetherian and
`K(X)` algebraic over `K(Y)`. Then `dim X ≤ dim Y`. -/
theorem topologicalKrullDim_le_of_isAlgebraic [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [IsDominant f]
    (hf : letI := f.functionFieldMap.hom.toAlgebra
      Algebra.IsAlgebraic Y.functionField X.functionField) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  exact iSup_le fun x ↦ (WithBot.coe_le_coe.mpr
    (f.coheight_le_coheight_apply_of_isAlgebraic hf x)).trans
      (TauCeti.coheight_le_topologicalKrullDim (f x))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The function field of the source of a modification of integral schemes is algebraic over that
of the target, as `f^* : K(Y) ⟶ K(X)` is an isomorphism. -/
theorem isAlgebraic_functionField [IsIntegral X] [IsIntegral Y] [IsModification f] :
    letI := f.functionFieldMap.hom.toAlgebra
    Algebra.IsAlgebraic Y.functionField X.functionField := by
  let _ := f.functionFieldMap.hom.toAlgebra
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso f.functionFieldMap).2 z
  exact isAlgebraic_algebraMap (R := Y.functionField) y

/-- A point of the source of a modification of integral schemes, with locally Noetherian target,
has coheight at most that of its image. -/
theorem coheight_le [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsModification f]
    (x : X) : coheight x ≤ coheight (f x) :=
  f.coheight_le_coheight_apply_of_isAlgebraic (isAlgebraic_functionField f) x

/-- **A modification does not raise dimension.** The source of a modification of integral schemes,
with locally Noetherian target, has dimension at most that of the target. -/
theorem topologicalKrullDim_le [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsModification f] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  f.topologicalKrullDim_le_of_isAlgebraic (isAlgebraic_functionField f)

end TauCeti.AlgebraicGeometry.IsModification
