/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Basic

/-!
# Comparison between Fuchsian and Mathlib modular cusps

For any subgroup `H ≤ SL(2, ℤ)`, the Fuchsian cusp points and cusp orbits of
`H.map sl2zToPSL2R ≤ PSL(2, ℝ)` agree with Mathlib's `IsCusp` and `CuspOrbits` for
`H.map (SpecialLinearGroup.mapGL ℝ) ≤ GL(2, ℝ)`.

## Main statements

* `Subgroup.isCuspPoint_map_sl2zToPSL2R_iff_isCusp`: Fuchsian cusp points of `H.map sl2zToPSL2R`
  coincide with Mathlib's cusps of `H.map (SpecialLinearGroup.mapGL ℝ)`.
* `Subgroup.isCuspPoint_map_psl2zToPSL2R_iff_isCusp`: specialization to `Γ'.map psl2zToPSL2R`
  and `Γ'.liftSL` for `Γ' ≤ PSL(2, ℤ)`.
* `Subgroup.mem_orbit_map_sl2zToPSL2R_iff`: orbits on `OnePoint ℝ` under `H.map sl2zToPSL2R`
  coincide with orbits under `H.map (SpecialLinearGroup.mapGL ℝ)`.
* `Subgroup.cuspOrbitsEquivCuspOrbit`: bijection between
  `CuspOrbits (H.map (SpecialLinearGroup.mapGL ℝ))` and `(H.map sl2zToPSL2R).CuspOrbit`.
-/

public noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint
open scoped MatrixGroups

namespace Subgroup

/-- For any `H ≤ SL(2, ℤ)`, the Fuchsian cusp points of `H.map sl2zToPSL2R` are exactly
Mathlib's cusps of `H.map (SpecialLinearGroup.mapGL ℝ) ≤ GL(2, ℝ)`. -/
theorem isCuspPoint_map_sl2zToPSL2R_iff_isCusp (H : Subgroup SL(2, ℤ)) (c : OnePoint ℝ) :
    (H.map sl2zToPSL2R).IsCuspPoint c ↔
      IsCusp c (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
  constructor
  · intro hc
    obtain ⟨⟨_, g, hg, rfl⟩, hfix, hpar⟩ :=
      Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic.mp hc
    refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, Subgroup.mem_map_of_mem _ hg, ?_, ?_⟩
    · change (sl2zToPSL2R g).IsParabolic at hpar
      rw [← psl2zToPSL2R_mk] at hpar
      exact (TauCeti.isParabolic_psl2zToPSL2R_iff g).mp hpar
    · have hsmul : (sl2zToPSL2R g) • c = c := mem_stabilizer_iff.mp hfix
      rwa [← psl2zToPSL2R_mk, TauCeti.psl2zToPSL2R_smul_boundary] at hsmul
  · rintro ⟨p, hp, hpar, hfix⟩
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hp
    refine Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic.mpr
      ⟨⟨sl2zToPSL2R a, Subgroup.mem_map_of_mem _ ha⟩,
        mem_stabilizer_iff.mpr (by
          simpa only [MulAction.subgroup_smul_def, ← psl2zToPSL2R_mk,
            TauCeti.psl2zToPSL2R_smul_boundary] using hfix),
        by simpa [psl2zToPSL2R_mk] using (TauCeti.isParabolic_psl2zToPSL2R_iff a).mpr hpar⟩

/-- For any `Γ' ≤ PSL(2, ℤ)`, the Fuchsian cusp points of `Γ'.map psl2zToPSL2R` are exactly
Mathlib's cusps of `Γ'.liftSL ≤ SL(2, ℤ)`. -/
theorem isCuspPoint_map_psl2zToPSL2R_iff_isCusp (Γ' : Subgroup PSL(2, ℤ)) (c : OnePoint ℝ) :
    (Γ'.map psl2zToPSL2R).IsCuspPoint c ↔ IsCusp c (Γ'.liftSL : Subgroup (GL (Fin 2) ℝ)) := by
  rw [← Γ'.map_liftSL_sl2zToPSL2R]
  exact Γ'.liftSL.isCuspPoint_map_sl2zToPSL2R_iff_isCusp c

/-- For any `H ≤ SL(2, ℤ)`, orbits on `OnePoint ℝ` under `H.map sl2zToPSL2R` coincide with
orbits under `H.map (SpecialLinearGroup.mapGL ℝ) ≤ GL(2, ℝ)`. -/
theorem mem_orbit_map_sl2zToPSL2R_iff (H : Subgroup SL(2, ℤ)) (c₁ c₂ : OnePoint ℝ) :
    c₁ ∈ orbit (H.map sl2zToPSL2R) c₂ ↔
      c₁ ∈ orbit (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) c₂ := by
  simp only [mem_orbit_iff, Subtype.exists, Subgroup.smul_def]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, hsmul⟩
    exact ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, Subgroup.mem_map_of_mem _ hγ,
      by rwa [← TauCeti.psl2zToPSL2R_smul_boundary, psl2zToPSL2R_mk]⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, hsmul⟩
    exact ⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ,
      by rwa [← psl2zToPSL2R_mk, TauCeti.psl2zToPSL2R_smul_boundary]⟩

/-- **Mathlib's cusp orbits are the Fuchsian cusp orbits.** For any `H ≤ SL(2, ℤ)`, Mathlib's
`CuspOrbits` for `H.map (SpecialLinearGroup.mapGL ℝ)` biject onto the Fuchsian cusp orbits
`(H.map sl2zToPSL2R).CuspOrbit`. -/
def cuspOrbitsEquivCuspOrbit (H : Subgroup SL(2, ℤ)) :
    CuspOrbits (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) ≃ (H.map sl2zToPSL2R).CuspOrbit :=
  Equiv.ofBijective
    (Quotient.lift
      (fun c ↦ (H.map sl2zToPSL2R).cuspOrbitMk ⟨c.val, Subgroup.mem_cuspPoints.mpr
        ((isCuspPoint_map_sl2zToPSL2R_iff_isCusp H c.val).mpr
          (mem_cuspsSubMulAction.mp c.property))⟩)
      fun _ _ h ↦ by
        rw [Subgroup.cuspOrbitMk_eq_iff, mem_orbit_map_sl2zToPSL2R_iff]
        obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
        exact mem_orbit_iff.mpr ⟨g, congrArg Subtype.val hg⟩)
    ⟨fun a b hab ↦ by
      induction a using Quotient.inductionOn with | h c₁ =>
      induction b using Quotient.inductionOn with | h c₂ =>
      rw [Quotient.lift_mk, Quotient.lift_mk, Subgroup.cuspOrbitMk_eq_iff,
        mem_orbit_map_sl2zToPSL2R_iff] at hab
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp hab
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩)),
    fun C ↦ by
      obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
      exact ⟨Quotient.mk'' ⟨c.val, mem_cuspsSubMulAction.mpr
        ((isCuspPoint_map_sl2zToPSL2R_iff_isCusp H c.val).mp
          (Subgroup.mem_cuspPoints.mp c.property))⟩, rfl⟩⟩

/-- `Subgroup.cuspOrbitsEquivCuspOrbit` sends Mathlib's cusp orbit of `c` to the Fuchsian cusp
orbit of `c`. -/
@[simp] theorem cuspOrbitsEquivCuspOrbit_apply_mk (H : Subgroup SL(2, ℤ))
    (c : cuspsSubMulAction (H.map (Matrix.SpecialLinearGroup.mapGL ℝ))) :
    H.cuspOrbitsEquivCuspOrbit (Quotient.mk'' c) =
      (H.map sl2zToPSL2R).cuspOrbitMk ⟨c.val, Subgroup.mem_cuspPoints.mpr
        ((isCuspPoint_map_sl2zToPSL2R_iff_isCusp H c.val).mpr
          (mem_cuspsSubMulAction.mp c.property))⟩ := (rfl)

/-- `Subgroup.cuspOrbitsEquivCuspOrbit.symm` sends the Fuchsian cusp orbit of `c` to Mathlib's
cusp orbit of `c`. -/
@[simp] theorem cuspOrbitsEquivCuspOrbit_symm_cuspOrbitMk (H : Subgroup SL(2, ℤ))
    (c : (H.map sl2zToPSL2R).cuspPoints) :
    H.cuspOrbitsEquivCuspOrbit.symm ((H.map sl2zToPSL2R).cuspOrbitMk c) =
      Quotient.mk'' ⟨c.val, mem_cuspsSubMulAction.mpr
        ((isCuspPoint_map_sl2zToPSL2R_iff_isCusp H c.val).mp
          (Subgroup.mem_cuspPoints.mp c.property))⟩ :=
  (Equiv.symm_apply_eq _).mpr rfl

end Subgroup
