/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Geometric simplicity of abelian varieties

An abelian variety is geometrically simple if it is simple over an algebraic closure.
This is stronger than simplicity over the ground field, since new abelian subvarieties
can appear over extensions. Geometric simplicity is invariant under
algebraic extension and under isogeny. In particular, one may pass to a finite extension
and replace a geometrically simple factor by an isogenous variety there.

Every abelian variety of dimension one is geometrically simple. These results hold in
every characteristic, including for inseparable isogenies.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

open scoped Hom

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- An abelian variety is geometrically simple if it is simple over an algebraic closure. -/
def IsGeomSimple (A : AbelianVariety K) : Prop :=
  (A.baseChange (AlgebraicClosure K)).IsSimple

theorem isGeomSimple_def : A.IsGeomSimple ↔ (A.baseChange (AlgebraicClosure K)).IsSimple :=
  Iff.rfl

/-- A geometrically simple abelian variety is simple over its ground field. -/
theorem IsGeomSimple.isSimple (h : A.IsGeomSimple) : A.IsSimple :=
  (isGeomSimple_def.mp h).of_baseChange

variable (A) in
/-- Geometric simplicity can be tested over any algebraic closure. -/
theorem isGeomSimple_iff_of_isAlgClosure (L : Type u) [Field L] [Algebra K L]
    [IsAlgClosure K L] : A.IsGeomSimple ↔ (A.baseChange L).IsSimple := by
  rw [isGeomSimple_def]
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  exact ⟨fun h ↦ h.baseChange_of_isAlgClosed L,
    fun h ↦ h.baseChange_of_isAlgClosed (AlgebraicClosure K)⟩

variable (A) in
/-- Geometric simplicity is invariant under algebraic extensions, including inseparable ones. -/
@[simp]
theorem isGeomSimple_baseChange_iff (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : (A.baseChange L).IsGeomSimple ↔ A.IsGeomSimple := by
  rw [isGeomSimple_def, isGeomSimple_iff_of_isAlgClosure A (AlgebraicClosure L)]
  exact isSimple_iff_of_iso (A.baseChangeTowerIso L (AlgebraicClosure L))

/-- Isogenous abelian varieties are geometrically simple simultaneously. -/
theorem IsIsogeny.isGeomSimple_iff {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsGeomSimple ↔ B.IsGeomSimple := by
  rw [isGeomSimple_def, isGeomSimple_def]
  exact (hf.baseChange (AlgebraicClosure K)).isSimple_iff

/-- Every abelian variety of dimension one is geometrically simple. -/
theorem isGeomSimple_of_dim_eq_one (h : A.dim = 1) : A.IsGeomSimple :=
  isGeomSimple_def.mpr (isSimple_of_dim_eq_one
    ((topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      (A.isPullback_baseChangeπ (AlgebraicClosure K))).trans h))

/-- The trivial abelian variety is not geometrically simple. -/
@[simp]
theorem not_isGeomSimple_trivial : ¬ (trivial K).IsGeomSimple :=
  fun h ↦ not_isSimple_trivial h.isSimple

/-- A product of positive-dimensional abelian varieties is never geometrically simple. -/
theorem not_isGeomSimple_prod (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ (A.prod B).IsGeomSimple :=
  fun h ↦ not_isSimple_prod hA hB h.isSimple

end TauCeti.AlgebraicGeometry.AbelianVariety
