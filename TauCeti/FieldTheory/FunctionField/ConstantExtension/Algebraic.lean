/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
public import TauCeti.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-!
# Algebraic extensions of the constant field

Adjoining an arbitrary algebraic extension of constants to a function field produces an
algebraic extension of it, and a function field over the enlarged constants, even when the
extension is infinite.  An element of `F` transcendental over `k` stays transcendental over `k'`
in `F'`.  If the extension of constants is Galois, so is the extension of `F`.  Conversely, a finite
Galois extension of `F` induces every automorphism of a normal extension of the exact constants.

## Reference

H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open scoped IntermediateField

namespace TauCeti

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- The compositum with an algebraic algebra of constants is algebraic over the original field.
The constants need only form a commutative ring, and their map into the ambient field need not
be injective. -/
theorem isAlgebraic_constantCompositum
    {k' : Type u'} [CommRing k'] [Algebra k k'] [Algebra k' F']
    [IsScalarTower k k' F'] [Algebra.IsAlgebraic k k'] :
    Algebra.IsAlgebraic F (constantCompositum F k' F') := by
  rw [constantCompositum_def]
  apply IntermediateField.isAlgebraic_adjoin
  rintro x ⟨c, rfl⟩
  exact (IsIntegral.algebraMap
    ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).isIntegral)).tower_top

/-- If `F'` is the compositum of `F` with an algebraic algebra of constants, then `F'` is
algebraic over `F`. -/
theorem isAlgebraic_of_constantCompositum_eq_top
    {k' : Type u'} [CommRing k'] [Algebra k k'] [Algebra k' F']
    [IsScalarTower k k' F'] [Algebra.IsAlgebraic k k'] (h : constantCompositum F k' F' = ⊤) :
    Algebra.IsAlgebraic F F' := by
  have halg := isAlgebraic_constantCompositum (k := k) (k' := k') (F := F) (F' := F')
  rw [h] at halg
  exact IntermediateField.topEquiv.isAlgebraic_iff.mp halg

/-- A Galois extension of the constant field produces a Galois compositum over the original
field. -/
theorem isGalois_of_constantCompositum_eq_top [IsGalois k k']
    (hcomp : constantCompositum F k' F' = ⊤) : IsGalois F F' :=
  .tower_top_of_fieldRange_sup_fieldRange_eq_top (F := k) (H := k') <|
    (AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top
      (IsScalarTower.toAlgHom k k' F')).1 <| by
        rwa [IsScalarTower.coe_toAlgHom', ← constantCompositum_def]

/-- An algebraic extension of the exact constants of `F` inside a separable extension of `F` is
separable. -/
theorem isSeparable_constants_of_isIntegrallyClosedIn [Algebra.IsAlgebraic k k']
    [Algebra.IsSeparable F F'] (hex : IsIntegrallyClosedIn k F) : Algebra.IsSeparable k k' :=
  ⟨fun c ↦ by
    have h := Algebra.IsSeparable.isSeparable F (algebraMap k' F' c)
    have hc : IsIntegral k (algebraMap k' F' c) :=
      (Algebra.IsIntegral.isIntegral (R := k) c).algebraMap
    rwa [IsSeparable, ← minpoly.map_algebraMap_of_isIntegrallyClosedIn hex hc,
      Polynomial.separable_map, minpoly.algebraMap_eq (algebraMap k' F').injective] at h⟩

/-- An algebraic extension of the exact constants of `F` inside a finite separable extension of `F`
is finite. -/
theorem finiteDimensional_constants_of_isIntegrallyClosedIn [Algebra.IsAlgebraic k k']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (hex : IsIntegrallyClosedIn k F) :
    FiniteDimensional k k' := by
  have := isSeparable_constants_of_isIntegrallyClosedIn (k' := k') (F' := F') hex
  refine .of_finrank_pos ?_
  rw [← finrank_constantCompositum_eq_finrank_of_isSeparable F k' F' hex]
  exact Module.finrank_pos

/-- **Every automorphism of the constants extends**: if `k` is integrally closed in `F` and `F' / F`
is a finite Galois extension, then restriction to a normal extension `k' / k` inside `F'` maps
`Gal(F'/F)` onto `Gal(k'/k)`. -/
theorem restrictRestrictAlgEquivMapHom_surjective_of_isIntegrallyClosedIn [Normal k k']
    [FiniteDimensional F F'] [IsGalois F F'] (hex : IsIntegrallyClosedIn k F) :
    Function.Surjective (IntermediateField.restrictRestrictAlgEquivMapHom k k' F F') := by
  have := finiteDimensional_constants_of_isIntegrallyClosedIn (k' := k') (F' := F') hex
  rw [← MonoidHom.range_eq_top, ← IntermediateField.fixingSubgroup_fixedField
    (IntermediateField.restrictRestrictAlgEquivMapHom k k' F F').range,
    IntermediateField.fixedField_range_restrictRestrictAlgEquivMapHom,
    ← IntermediateField.fixingSubgroup_bot]
  congr 1
  refine eq_bot_iff.2 fun c hc ↦ ?_
  -- A constant that lies in `F` is integral over `k`, so it lies in `k`.
  rw [IntermediateField.mem_comap, AlgHom.mem_fieldRange] at hc
  obtain ⟨a, ha⟩ := hc
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at ha
  have hint : IsIntegral k a := by
    rw [← isIntegral_algebraMap_iff (A := F) (B := F'), ha]
    exact (Algebra.IsIntegral.isIntegral (R := k) c).algebraMap
  obtain ⟨b, rfl⟩ := hex.isIntegral_iff.1 hint
  refine IntermediateField.mem_bot.2 ⟨b, (algebraMap k' F').injective ?_⟩
  rw [← ha, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The compositum is finitely generated over the new constants. A finite field-generating
set for `F / k` also generates `F' / k'`, since the two fields generate the compositum. -/
theorem essFiniteType_of_constantCompositum_eq_top [Algebra.EssFiniteType k F]
    (h : constantCompositum F k' F' = ⊤) : Algebra.EssFiniteType k' F' := by
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k F
  apply IntermediateField.fg_top_iff.mp
  rw [← adjoin_image_eq_top_of_constantCompositum_eq_top hS h]
  exact IntermediateField.fg_adjoin_of_finite (S.finite_toSet.image _)

/-- Adjoining an arbitrary algebraic extension of constants to a function field gives a
function field over the enlarged constants, provided the ambient field is their compositum.
No finite-degree or separability assumption on the constants is needed. -/
theorem IsFunctionField.of_constantCompositum_eq_top
    [Algebra.IsAlgebraic k k'] (hF : IsFunctionField k F)
    (h : constantCompositum F k' F' = ⊤) : IsFunctionField k' F' := by
  let : Algebra.EssFiniteType k F := hF.essFiniteType
  let : Algebra.EssFiniteType k' F' := essFiniteType_of_constantCompositum_eq_top (k := k) h
  rw [isFunctionField_iff_trdeg_eq_one]
  have := isAlgebraic_of_constantCompositum_eq_top (k := k) h
  rw [trdeg_eq_of_isAlgebraic_base (R := k)]
  exact hF.trdeg_eq_one_of_isAlgebraic

end TauCeti
