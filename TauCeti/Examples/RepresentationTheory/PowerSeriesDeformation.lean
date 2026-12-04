/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Power-series deformations that are not conjugate to constant ones

Checks for the constancy criterion of TauCetiRoadmap's MappingClassGroupsAndCanonicalRepresentations
§1.3 "Artinian deformations and the constancy criterion", over a nontrivial commutative ring `K`
(the roadmap's case is `K = ℂ`). A representation `ρ : G →* GL_r(K⟦t⟧)` is *constant* when it
takes values in the constant matrices `GL_r(K) ⊆ GL_r(K⟦t⟧)`, the image of
`Matrix.GeneralLinearGroup.map PowerSeries.C`.

* The hypothesis of the criterion cannot be dropped. For `G = N = ℤ`, the representation
  `ρ_∞ : n ↦ [[1, t], [0, 1]] ^ n` (`TauCeti.Examples.PowerSeriesDeformation.ρ`) reduces to the
  trivial representation modulo `t` (`map_constantCoeff_comp_ρ`) and has constant determinant `1`
  (`det_comp_ρ`), but it is not conjugate over `K⟦t⟧` to a constant representation
  (`not_exists_conj_mem_range_map_C`): a constant conjugate would reduce to the trivial
  representation modulo `t`, so it would be trivial, while `[[1, t], [0, 1]] ≠ 1`.
* In rank one the conclusion holds outright: a representation `G →* GL₁(K⟦t⟧)` with constant
  determinant is constant (`mem_range_map_C_of_det`), since a `1 × 1` matrix is its determinant.
-/

public section

namespace TauCeti.Examples.PowerSeriesDeformation

open Matrix PowerSeries

variable {K : Type*} [CommRing K]

/-- The unipotent matrix `[[1, t], [0, 1]]` in `GL₂(K⟦t⟧)`. -/
noncomputable def u : GL (Fin 2) K⟦X⟧ where
  val := !![1, X; 0, 1]
  inv := !![1, -X; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem coe_u : ((u : GL (Fin 2) K⟦X⟧) : Matrix (Fin 2) (Fin 2) K⟦X⟧) = !![1, X; 0, 1] :=
  (rfl)

/-- The representation `ρ_∞ : ℤ →* GL₂(K⟦t⟧)`, `n ↦ [[1, t], [0, 1]] ^ n`. -/
noncomputable def ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧ :=
  zpowersHom _ u

theorem ρ_ofAdd_one : ρ (Multiplicative.ofAdd (1 : ℤ)) = (u : GL (Fin 2) K⟦X⟧) := by
  simp [ρ]

/-- `[[1, t], [0, 1]]` reduces to the identity modulo `t`. -/
theorem map_constantCoeff_u : GeneralLinearGroup.map constantCoeff (u : GL (Fin 2) K⟦X⟧) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map]

/-- `ρ_∞` reduces to the trivial representation modulo `t`. -/
theorem map_constantCoeff_comp_ρ :
    (GeneralLinearGroup.map constantCoeff).comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  ext1
  simp [ρ, map_constantCoeff_u]

/-- `ρ_∞` has constant determinant `1`. -/
theorem det_comp_ρ :
    GeneralLinearGroup.det.comp (ρ : Multiplicative ℤ →* GL (Fin 2) K⟦X⟧) = 1 := by
  have hu : GeneralLinearGroup.det (u : GL (Fin 2) K⟦X⟧) = 1 := Units.ext (by simp [det_fin_two])
  ext1
  simp [ρ, hu]

/-- **`ρ_∞` is not conjugate over `K⟦t⟧` to a constant representation.** -/
theorem not_exists_conj_mem_range_map_C [Nontrivial K] :
    ¬ ∃ P : GL (Fin 2) K⟦X⟧, ∀ n,
      P * ρ n * P⁻¹ ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range := by
  rintro ⟨P, hP⟩
  obtain ⟨A, hA⟩ := hP (Multiplicative.ofAdd 1)
  rw [ρ_ofAdd_one] at hA
  -- Reducing modulo `t`, the constant matrix `A` is the identity.
  have hA1 : A = 1 := by
    have h := congrArg (GeneralLinearGroup.map (constantCoeff : K⟦X⟧ →+* K)) hA
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp] at h
    simp only [map_mul, map_inv, map_constantCoeff_u, mul_one, mul_inv_cancel] at h
    rwa [show (constantCoeff : K⟦X⟧ →+* K).comp C = RingHom.id K from
      RingHom.ext constantCoeff_C, GeneralLinearGroup.map_id, MonoidHom.id_apply] at h
  rw [hA1, map_one, eq_comm, mul_inv_eq_one, mul_eq_left] at hA
  have h01 := congrArg (fun M : GL (Fin 2) K⟦X⟧ => (M : Matrix (Fin 2) (Fin 2) K⟦X⟧) 0 1) hA
  simp only [coe_u, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
    cons_val_fin_one, Units.val_one, one_apply_ne (Fin.zero_ne_one)] at h01
  exact X_ne_zero h01

/-- **In rank one, constant determinant forces a constant representation.** -/
theorem mem_range_map_C_of_det {G : Type*} [Monoid G] (ρ₁ : G →* GL (Fin 1) K⟦X⟧) (g : G)
    (h : GeneralLinearGroup.det (ρ₁ g) ∈ (Units.map (C : K →+* K⟦X⟧).toMonoidHom).range) :
    ρ₁ g ∈ (GeneralLinearGroup.map (C : K →+* K⟦X⟧)).range := by
  obtain ⟨a, ha⟩ := h
  refine ⟨GeneralLinearGroup.scalar (Fin 1) a, ?_⟩
  have ha' := congrArg Units.val ha
  ext i j
  fin_cases i
  fin_cases j
  simp only [MonoidHom.coe_ofClass, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    GeneralLinearGroup.val_det_apply, det_fin_one] at ha'
  simp [GeneralLinearGroup.map, ha']

end TauCeti.Examples.PowerSeriesDeformation
