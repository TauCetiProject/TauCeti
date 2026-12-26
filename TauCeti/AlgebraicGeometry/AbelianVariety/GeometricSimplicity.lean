/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Tower
public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Geometric simplicity of abelian varieties

An abelian variety is geometrically simple if it is simple over an algebraic closure.
This is stronger than simplicity over the ground field, since new abelian subvarieties
can appear over extensions. Geometric simplicity is invariant under
algebraic extension and under isogeny. In particular, one may pass to a finite extension
and replace a geometrically simple factor by an isogenous variety there.

The dimension criterion for proper subvarieties and the isogeny argument work in every
characteristic. For the reverse isogeny we use `IsIsogeny.exists_comp_eq_mulBy_deg`,
the integral quasi-inverse of Milne, *Abelian Varieties* (2008), I, Remark 8.6.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

open scoped Hom

variable {K : Type u} [Field K] {A B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]

/-- Simplicity descends along every extension of the ground field. -/
theorem IsSimple.of_baseChange (h : (A.baseChange L).IsSimple) : A.IsSimple := by
  have hA := topologicalKrullDim_eq_of_isPullback_Spec_map_of_field (A.isPullback_baseChangeπ L)
  refine ⟨fun hz ↦ h.dim_ne_zero (hA.trans hz), fun {B} i hi ↦ ?_⟩
  have hB := topologicalKrullDim_eq_of_isPullback_Spec_map_of_field (B.isPullback_baseChangeπ L)
  rcases h.dim_eq_zero_or_isIso (Hom.baseChange i L) inferInstance with hz | hiso
  · exact .inl (hB.symm.trans hz)
  · right
    by_contra hn
    have he := dim_eq_of_iso (asIso (Hom.baseChange i L))
    exact (dim_lt_of_isClosedImmersion_of_not_isIso i hn).ne (hB.symm.trans (he.trans hA))

/-- Simplicity over an algebraically closed extension implies simplicity over every
algebraic extension of the ground field. -/
theorem IsSimple.baseChange_of_isAlgClosed {M : Type u} [Field M] [Algebra K M] [IsAlgClosed M]
    (h : (A.baseChange M).IsSimple) (L : Type u) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : (A.baseChange L).IsSimple := by
  let i : L →ₐ[K] M := IsAlgClosed.lift
  let _ := i.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  exact (h.of_iso (A.baseChangeTowerIso L M).symm).of_baseChange

/-- The source of an isogeny onto a simple abelian variety is simple. -/
theorem IsSimple.of_isIsogeny (h : B.IsSimple) {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsSimple := by
  refine ⟨hf.dim_eq ▸ h.dim_ne_zero, fun {C} i hi ↦ ?_⟩
  by_cases hz : C.dim = 0
  · exact .inl hz
  right
  -- A positive-dimensional subvariety cannot map to zero under a finite homomorphism.
  have hne : i ≫ f ≠ 1 := by
    intro he
    have := hf.isFinite
    have hfin : IsFinite (Hom.toSchemeHom (i ≫ f)) := by
      rw [Hom.toSchemeHom_comp]
      infer_instance
    rw [he, Hom.toSchemeHom_one] at hfin
    exact hz ((isFinite_toOver_hom_iff C).mp (IsFinite.of_comp _ B.zeroSection))
  by_contra hn
  exact (dim_lt_of_isClosedImmersion_of_not_isIso i hn).not_ge
    (hf.dim_eq.le.trans (h.dim_le_of_ne_one hne))

/-- Isogenous abelian varieties are simple simultaneously. -/
theorem IsIsogeny.isSimple_iff {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsSimple ↔ B.IsSimple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_isIsogeny hf⟩
  obtain ⟨g, hfg, -⟩ := hf.exists_comp_eq_mulBy_deg
  have hcomp : IsIsogeny (f ≫ g) := by
    rw [hfg]
    exact isIsogeny_mulBy A (Int.natCast_ne_zero.mpr (deg_pos hf).ne')
  exact h.of_isIsogeny ((isIsogeny_comp_iff f g hf.dim_eq.ge).mp hcomp).2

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

/-- The trivial abelian variety is excluded by the positive dimension condition. -/
@[simp]
theorem not_isGeomSimple_trivial : ¬ (trivial K).IsGeomSimple :=
  fun h ↦ not_isSimple_trivial h.isSimple

/-- A product of positive-dimensional abelian varieties is never geometrically simple. -/
theorem not_isGeomSimple_prod (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ (A.prod B).IsGeomSimple :=
  fun h ↦ not_isSimple_prod hA hB h.isSimple

end TauCeti.AlgebraicGeometry.AbelianVariety
