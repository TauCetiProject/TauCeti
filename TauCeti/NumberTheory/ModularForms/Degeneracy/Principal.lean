/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy

/-!
# Level raising for principal congruence subgroups

The substitution `z ↦ d z` carries forms on `Γ(M)` to forms on `Γ(N)` for `d M ∣ N`.
The inclusion below supplies the group argument to `ModularForm.levelRaise`.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups Pointwise

namespace TauCeti

/-- Conjugation by `diag(d, 1)` carries `Γ(N)` into `Γ(M)` whenever `d M ∣ N`. -/
theorem Gamma_map_le_conjAct_scaleGL_of_dvd {M d N : ℕ} [NeZero d] (h : d * M ∣ N) :
    (Gamma N).map (mapGL ℝ) ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • (Gamma M).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_scaleGL_iff]
  obtain ⟨a, b, -, e⟩ := Gamma_mem.mp (Gamma_le_Gamma_of_dvd (dvd_of_mul_left_dvd h) hγ)
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (Gamma_mem.mp (Gamma_le_Gamma_of_dvd h hγ)).2.2.1
  have hc' : γ 1 0 = d * (M * c) := by rw [hc, Nat.cast_mul, mul_assoc]
  refine ⟨conjScale d γ (M * c) hc', Gamma_mem.mpr ?_, (mapGL_conjScale γ _ hc').symm⟩
  simp [a, b, e]

end TauCeti
