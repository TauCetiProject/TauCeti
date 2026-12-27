/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
public import TauCeti.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Algebraic extensions of the constant field

Adjoining an arbitrary algebraic extension of constants to a function field produces an
algebraic extension of it, and a function field over the enlarged constants, even when the
extension is infinite.  An element of `F` transcendental over `k` stays transcendental over `k'`
in `F'`.  If the extension of constants is normal or Galois, so is the extension of `F`.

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

/-- A normal extension of the constant field produces a normal compositum over the original
field. -/
theorem normal_of_constantCompositum_eq_top [Normal k k']
    (hcomp : constantCompositum F k' F' = ⊤) : Normal F F' := by
  have := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  refine normal_iff.2 fun x ↦ ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
  -- It suffices that the minimal polynomials of the constants split.
  refine IntermediateField.splits_of_mem_adjoin F F' (S := Set.range (algebraMap k' F')) ?_
    (by rw [← constantCompositum_def, hcomp]; exact IntermediateField.mem_top)
  rintro _ ⟨c, rfl⟩
  refine ⟨Algebra.IsIntegral.isIntegral _,
    .of_dvd (g := (minpoly k c).map (algebraMap k F')) ?_ ?_ ?_⟩
  · rw [IsScalarTower.algebraMap_eq k k' F', ← Polynomial.map_map]
    exact (Normal.splits ‹_› c).map _
  · exact Polynomial.map_ne_zero (minpoly.ne_zero (Normal.isIntegral ‹_› c))
  · rw [IsScalarTower.algebraMap_eq k F F', ← Polynomial.map_map, Polynomial.map_dvd_map']
    exact minpoly.dvd _ _ (by simp [Polynomial.aeval_algebraMap_apply])

/-- A Galois extension of the constant field produces a Galois compositum over the original
field. -/
theorem isGalois_of_constantCompositum_eq_top [IsGalois k k']
    (hcomp : constantCompositum F k' F' = ⊤) : IsGalois F F' where
  to_isSeparable := isSeparable_of_constantCompositum_eq_top (k := k) hcomp
  to_normal := normal_of_constantCompositum_eq_top (k := k) hcomp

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
