/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Landau–Page uniqueness with a common conductor bound

The two-real-zero inequality gives a common window for all conductors bounded by `Q`.
Characters presented at different levels can both have a real zero in this window only
if they have the same primitive inducing character. Deleted Euler factors do not affect the
comparison, since the window is bounded away from the imaginary axis.
-/

public section

open DirichletCharacter

namespace TauCeti.LFunctions

/-- Two Dirichlet characters of conductor at most `Q`, the second quadratic, that have real zeros
in the same Landau–Page window have the same primitive inducing character. The levels at which
the original characters are presented need not be bounded by `Q`. -/
theorem exists_primitive_eq_of_near_one_real_zeros :
    ∃ c : ℝ, 0 < c ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N]
      {χ : DirichletCharacter ℂ M} {ψ : DirichletCharacter ℂ N} {Q β γ : ℝ},
      (χ.conductor : ℝ) ≤ Q → (ψ.conductor : ℝ) ≤ Q → ψ.IsQuadratic →
      1 - c / Real.log Q ≤ β → 1 - c / Real.log Q ≤ γ →
      0 < meromorphicOrderAt χ.LFunction (β : ℂ) →
      0 < meromorphicOrderAt ψ.LFunction (γ : ℂ) →
      PrimitiveDirichletCharacter.of χ = PrimitiveDirichletCharacter.of ψ := by
  obtain ⟨d, hd, hpage⟩ := exists_min_lt_one_sub_div_log_of_real_zeros
  let c := min (Real.log 2 / 2) (d / 2)
  refine ⟨c, lt_min (by positivity) (by positivity), fun {M N} _ _ {χ ψ Q β γ}
      hχ hψ hquad hβ hγ hzχ hzψ ↦ ?_⟩
  by_contra hne
  have hχ₀ := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hψ₀ := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have htwo : 2 ≤ χ.conductor ∨ 2 ≤ ψ.conductor := by
    by_contra! h
    have h₁ : χ = 1 := eq_one_iff_conductor_eq_one.mpr (by omega)
    have h₂ : ψ = 1 := eq_one_iff_conductor_eq_one.mpr (by omega)
    exact hne (by simp [h₁, h₂])
  have hQ : 2 ≤ Q := htwo.elim (fun h ↦ (by exact_mod_cast h : (2 : ℝ) ≤ χ.conductor).trans hχ)
    (fun h ↦ (by exact_mod_cast h : (2 : ℝ) ≤ ψ.conductor).trans hψ)
  have hone : 1 < χ.conductor * ψ.conductor := htwo.elim
    (fun h ↦ Nat.lt_of_lt_of_le (by decide : 1 < 2) (h.trans (Nat.le_mul_of_pos_right _ hψ₀)))
    (fun h ↦ Nat.lt_of_lt_of_le (by decide : 1 < 2) (h.trans (Nat.le_mul_of_pos_left _ hχ₀)))
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hwindow : c / Real.log Q ≤ 1 / 2 := (div_le_iff₀ hlogQ).mpr <|
    (min_le_left ..).trans (by linarith [Real.log_le_log (by norm_num) hQ])
  have moveZero {K : ℕ} [NeZero K] (ξ : DirichletCharacter ℂ K) {b : ℝ} (hb : 0 < b)
      (hz : 0 < meromorphicOrderAt ξ.LFunction (b : ℂ)) :
      0 < meromorphicOrderAt (PrimitiveDirichletCharacter.of ξ).character.LFunction (b : ℂ) := by
    rwa [← meromorphicOrderAt_LFunction_changeLevel _ (PrimitiveDirichletCharacter.level_of_dvd ξ)
      (by simpa using hb.ne'), PrimitiveDirichletCharacter.changeLevel_character_of]
  have hprim : (PrimitiveDirichletCharacter.of ψ).character.IsQuadratic := by
    apply (isQuadratic_changeLevel_iff (PrimitiveDirichletCharacter.level_of_dvd ψ)).mp
    simpa only [PrimitiveDirichletCharacter.changeLevel_character_of] using hquad
  have hclose := hpage hne hprim (moveZero χ (by linarith) hzχ) (moveZero ψ (by linarith) hzψ)
  simp only [PrimitiveDirichletCharacter.level_of] at hclose
  have hden : 0 < Real.log ((χ.conductor : ℝ) * (ψ.conductor : ℝ)) :=
    Real.log_pos (by exact_mod_cast hone)
  have hlog : Real.log ((χ.conductor : ℝ) * (ψ.conductor : ℝ)) ≤ 2 * Real.log Q := calc
    _ ≤ Real.log (Q ^ (2 : ℕ)) := Real.log_le_log (by positivity)
      (by rw [sq]; gcongr)
    _ = _ := by simp [Real.log_pow]
  have hratio : c / Real.log Q ≤ d / Real.log ((χ.conductor : ℝ) * (ψ.conductor : ℝ)) := by
    calc
      c / Real.log Q ≤ (d / 2) / Real.log Q := div_le_div_of_nonneg_right (min_le_right ..) hlogQ.le
      _ = d / (2 * Real.log Q) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left hd.le hden hlog
  exact hclose.not_ge (le_min (by linarith) (by linarith))

end TauCeti.LFunctions
