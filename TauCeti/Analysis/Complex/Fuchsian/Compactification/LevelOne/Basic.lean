/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Cusps

/-!
# Compactness of the level-one modular compactification

The modular group has one cusp orbit, represented by infinity. Its standard closed fundamental
domain has a compact truncation at each height. These two facts turn the general compactness
criterion for Fuchsian compactifications into compactness of the level-one carrier.

Mathlib's `ModularGroup.isCompact_truncatedFundamentalDomain` supplies the geometric compact
set, and `isCusp_SL2Z_iff'` supplies the classification of modular cusps.

## Main results

* `Subgroup.isCusp_map_mapGL_iff`: for every subgroup of `SL(2, ℤ)`, Mathlib's cusps are the cusp
  points of its image in `PSL(2, ℝ)`; at level one, `TauCeti.ModularGroup.isCuspPoint_iff_isCusp`.
* `TauCeti.ModularGroup.cuspOrbitInfty` and `instUniqueCuspOrbit`: the unique modular cusp orbit.
* `TauCeti.ModularGroup.compactSpace_compactifiedQuotient`: compactness of the level-one
  compactified quotient.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, §2.4.
-/

public section

noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup MulAction OnePoint Set
  TauCeti.Subgroup.CuspDatum UpperHalfPlane
open scoped MatrixGroups Modular

namespace TauCeti.ModularGroup

/-- **The cusps of `H` in the sense of Mathlib are the cusp points of `X(H)`.** The cusps of the
image of `H ≤ SL(2, ℤ)` in `GL(2, ℝ)` are the cusp points of its image in `PSL(2, ℝ)`: both are
the fixed points of the parabolic elements of `H`. -/
theorem _root_.Subgroup.isCusp_map_mapGL_iff (H : Subgroup SL(2, ℤ)) {c : OnePoint ℝ} :
    _root_.IsCusp c H ↔ (H.map sl2zToPSL2R).IsCuspPoint c := by
  have hpar (a : SL(2, ℤ)) :
      IsParabolic (sl2zToPSL2R a) ↔ (mapGL ℝ a).IsParabolic := by
    rw [sl2zToPSL2R_apply, isParabolic_mk_iff]
    -- both sides are the matrix of `a`, read in `GL(2, ℝ)`
    rfl
  rw [Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hp, hc⟩
    refine ⟨⟨sl2zToPSL2R a, Subgroup.mem_map_of_mem _ ha⟩, mem_stabilizer_iff.mpr ?_,
      (hpar a).mpr hp⟩
    simpa only [MulAction.subgroup_smul_def, sl2zToPSL2R_smul_eq_mapGL_smul] using hc
  · rintro ⟨⟨_, a, ha, rfl⟩, hc, hp⟩
    refine ⟨_, Subgroup.mem_map_of_mem _ ha, (hpar a).mp hp, ?_⟩
    simpa only [MulAction.subgroup_smul_def, sl2zToPSL2R_smul_eq_mapGL_smul] using
      mem_stabilizer_iff.mp hc

/-- The projective cusp points of the effective modular group are Mathlib's cusps of
`SL(2, ℤ)`; in particular, they are the rational projective boundary points. -/
theorem isCuspPoint_iff_isCusp (c : OnePoint ℝ) :
    psl2zToPSL2R.range.IsCuspPoint c ↔ _root_.IsCusp c 𝒮ℒ := by
  rw [← range_sl2zToPSL2R_eq_range_psl2zToPSL2R, MonoidHom.range_eq_map sl2zToPSL2R,
    MonoidHom.range_eq_map (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)]
  exact (Subgroup.isCusp_map_mapGL_iff ⊤).symm

/-- Every cusp of the effective level-one modular group is equivalent to infinity. -/
theorem cuspPoint_mem_orbit_infty {c : OnePoint ℝ}
    (hc : psl2zToPSL2R.range.IsCuspPoint c) :
    c ∈ orbit psl2zToPSL2R.range (∞ : OnePoint ℝ) := by
  obtain ⟨a, ha⟩ := (_root_.isCusp_SL2Z_iff').mp ((isCuspPoint_iff_isCusp c).mp hc)
  refine mem_orbit_iff.mpr ⟨⟨psl2zToPSL2R (a : PSL(2, ℤ)), ⟨a, rfl⟩⟩, ?_⟩
  simpa only [MulAction.subgroup_smul_def, psl2zToPSL2R_coe_smul_eq_mapGL_smul] using ha.symm

/-- Infinity is a cusp point of the effective level-one modular group. -/
theorem isCuspPoint_infty :
    psl2zToPSL2R.range.IsCuspPoint (∞ : OnePoint ℝ) := by
  apply (isCuspPoint_iff_isCusp ∞).mpr
  exact (_root_.isCusp_SL2Z_iff').mpr ⟨1, by simp⟩

/-- The unique cusp orbit of the effective level-one modular group, represented by infinity. -/
def cuspOrbitInfty : psl2zToPSL2R.range.CuspOrbit :=
  psl2zToPSL2R.range.cuspOrbitMk ⟨(∞ : OnePoint ℝ), Subgroup.mem_cuspPoints.mpr
    isCuspPoint_infty⟩

@[simp]
theorem cuspOrbitInfty_val :
    (cuspOrbitInfty : psl2zToPSL2R.range.BoundaryOrbit) = Quotient.mk'' (∞ : OnePoint ℝ) :=
  Subgroup.cuspOrbitMk_val _

/-- The effective level-one modular group has exactly one cusp orbit. -/
instance instUniqueCuspOrbit : Unique psl2zToPSL2R.range.CuspOrbit where
  default := cuspOrbitInfty
  uniq C := by
    obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
    apply (Subgroup.cuspOrbitMk_eq_iff _ _).mpr
    exact cuspPoint_mem_orbit_infty (Subgroup.mem_cuspPoints.mp c.property)

@[simp]
theorem cuspDatumInfty_cuspOrbit : cuspDatumInfty.cuspOrbit = cuspOrbitInfty :=
  Subsingleton.elim _ _

/-- The level-one modular orbit space becomes compact after its unique cusp orbit is adjoined.
The compact sets used here are Mathlib's truncated closed modular fundamental domains. -/
@[instance]
theorem compactSpace_compactifiedQuotient :
    CompactSpace psl2zToPSL2R.range.CompactifiedQuotient := by
  let Γ := psl2zToPSL2R.range
  have : Finite Γ.CuspOrbit := inferInstance
  obtain ⟨D, -, hDs⟩ :=
    isCuspPoint_infty.exists_cuspDatum (σ := (1 : PSL(2, ℝ))) (by simp)
  have hD (C : Γ.CuspOrbit) : D.cuspOrbit = C := by
    exact Subsingleton.elim _ _
  apply Subgroup.CompactifiedQuotient.compactSpace_of_compact_truncations
    (D := fun _ ↦ D) (fun C ↦ hD C)
  intro A
  refine ⟨_root_.ModularGroup.truncatedFundamentalDomain (A D.cuspOrbit),
    _root_.ModularGroup.isCompact_truncatedFundamentalDomain _, ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | h z =>
    obtain ⟨g, hg⟩ := _root_.ModularGroup.exists_smul_mem_fd z
    have hq : (Quotient.mk (orbitRel Γ ℍ) (g • z)) =
        Quotient.mk (orbitRel Γ ℍ) z := by
      have h := orbitRel.Quotient.quotient_smul_eq
        (g := (⟨psl2zToPSL2R (g : PSL(2, ℤ)), ⟨(g : PSL(2, ℤ)), rfl⟩⟩ : Γ)) (a := z)
      simpa only [MulAction.subgroup_smul_def, UpperHalfPlane.psl2zToPSL2R_smul,
        UpperHalfPlane.pslMk_smul] using h
    by_cases hy : (g • z).im ≤ A D.cuspOrbit
    · left
      exact ⟨g • z, ⟨hg, hy⟩, hq⟩
    · right
      refine ⟨D.cuspOrbit, g • z, ?_, hq⟩
      rw [mem_horodisc, hDs, one_smul]
      exact lt_of_not_ge hy

end TauCeti.ModularGroup
