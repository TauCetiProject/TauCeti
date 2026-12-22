/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Galois stability of old cusp forms

At level Γ₁(N), every complex coefficient automorphism carries the expansion of an old cusp
form to the expansion of another old cusp form. Level raising commutes with this action because
it substitutes a power of the variable in the expansion.

The level-raising argument follows David Kurniadi Angdinata's Apache-2.0
[LeanBridge](https://github.com/CBirkbeck/LeanBridge) formalization, commit `ac7c63720660`,
`Newform/GaloisConjugateExists.lean`, adapted to the native old subspace by Xiangmiao Yin.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

namespace TauCeti

/-- Conjugating the expansion of an old cusp form gives the expansion of an old cusp form. -/
theorem exists_mem_cuspFormsOld_qExpansion_eq_map {N : ℕ} [NeZero N] {k : ℤ}
    (σ : ℂ ≃+* ℂ) {x : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hx : x ∈ cuspFormsOld N k) :
    ∃ x' ∈ cuspFormsOld N k, qExpansion 1 x' = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 x) := by
  let Q := (ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map N) k).comp
    CuspForm.toModularFormₗ
  let T : PowerSeries ℂ →ₛₗ[(σ : ℂ →+* ℂ)] PowerSeries ℂ :=
    { (PowerSeries.map (σ : ℂ →+* ℂ)).toAddMonoidHom with
      map_smul' := PowerSeries.map_smul_eq_smul_map _ }
  let V := ((cuspFormsOld N k).map Q).comap (T.comp Q)
  have hQ (y : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) : Q y = qExpansion 1 y := by
    simp only [Q, LinearMap.comp_apply, ModularForm.qExpansionLinearMap_apply]
    exact congrArg (qExpansion 1) (funext (CuspForm.toModularFormₗ_apply y))
  have hV (y) : y ∈ V ↔ ∃ z ∈ cuspFormsOld N k,
      qExpansion 1 z = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 y) := by
    simp only [V, Submodule.mem_comap, Submodule.mem_map, LinearMap.comp_apply, hQ, T]
    rfl
  rw [← hV]
  refine cuspFormsOld_le (V := V) (fun M d h hM g ↦ ?_) hx
  have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  obtain ⟨g', hd⟩ := g.exists_qExpansion_diamondOpCusp_eq_map σ
  rw [hV]
  refine ⟨CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g',
    levelRaise_mem_cuspFormsOld h hM k g', ?_⟩
  rw [CuspForm.qExpansion_levelRaise (one_mem_strictPeriods_Gamma1_map M),
    CuspForm.qExpansion_levelRaise (one_mem_strictPeriods_Gamma1_map M),
    qExpansion_eq_map_of_diamondOpCusp_eq_map hd, PowerSeries.map_expand]

end TauCeti
