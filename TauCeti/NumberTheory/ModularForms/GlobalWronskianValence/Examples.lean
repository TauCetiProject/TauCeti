/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.GlobalWronskianValence.Divisor

/-!
# Controls for the actual modular Wronskian divisor

The rank-zero convention and the classical rank-one forms exercise the genuine determinant and
cusp-germ definitions.  In rank one the determinant is the original function, so the native
level-one valence formula gives interior masses `1/3` for `E₄` and `1/2` for `E₆`.  The weak form
`Δ⁻¹` checks negative weight and a genuine cusp pole.

These rank-one endpoints require no separate component-growth hypothesis. -/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm Topology

namespace TauCeti.GlobalWronskianValence

example (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    modularWronskian k F = 1 ∧ modularWronskianWeight 0 k = 0 := by
  exact ⟨modularWronskian_fin_zero k F, by simp [modularWronskianWeight_def]⟩

example :
    modularWronskian 4 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) = ModularForm.E₄ := by
  simp

example :
    modularWronskian 6 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) = ModularForm.E₆ := by
  simp

/-- Every even Eisenstein series of weight at least three supplies a covariance witness
and interior mass `k/12` for its rank-one Wronskian family. -/
theorem rankOne_E_wronskianInteriorMass {k : ℕ} (hk : 3 ≤ k) (hkEven : Even k) :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E hk : ℍ → ℂ)) i) ∣[(k : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E hk τ,
      wronskianInteriorMass (k : ℤ) 1 (fun _ : Fin 1 => (ModularForm.E hk : ℍ → ℂ))
        (fun _ => (ModularForm.E hk).holo') hρ = (k : ℚ) / 12 := by
  have hfne : (ModularForm.E hk : ℍ → ℂ) ≠ 0 := by
    simpa only [ne_eq, FunLike.coe_zero_iff] using EisensteinSeries.E_ne_zero hk hkEven
  simpa only [ModularForm.qExpansionOrderAtCusp_E hk, Int.cast_zero, sub_zero,
    Int.cast_natCast] using
    _root_.ModularForm.rankOne_wronskianInteriorMass (ModularForm.E hk) hfne

/-- The rank-one `E₄` family has covariance and interior mass `1/3`. -/
theorem rankOne_E₄_wronskianInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) i) ∣[(4 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₄ τ,
      wronskianInteriorMass 4 1 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ))
        (fun _ => ModularForm.E₄.holo') hρ = 1 / 3 := by
  obtain ⟨hρ, hmass⟩ :=
    rankOne_E_wronskianInteriorMass (k := 4) (by norm_num) (by norm_num)
  refine ⟨hρ, ?_⟩
  norm_num only [Nat.cast_ofNat] at hmass ⊢
  exact hmass

/-- The rank-one `E₆` family has covariance and interior mass `1/2`. -/
theorem rankOne_E₆_wronskianInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) i) ∣[(6 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₆ τ,
      wronskianInteriorMass 6 1 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ))
        (fun _ => ModularForm.E₆.holo') hρ = 1 / 2 := by
  obtain ⟨hρ, hmass⟩ :=
    rankOne_E_wronskianInteriorMass (k := 6) (by norm_num) (by norm_num)
  refine ⟨hρ, ?_⟩
  norm_num only [Nat.cast_ofNat] at hmass ⊢
  exact hmass

/-- The rank-one Wronskian of `Δ⁻¹` has normalized cusp mass `-1`. -/
theorem rankOne_invDiscriminant_cuspMass :
    wronskianCuspMass (-12)
      (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) = -1 := by
  have hΔ : MeromorphicAt (cuspFunction 1 ModularForm.discriminant) 0 :=
    by simpa only [Nat.cast_one] using
      (ModularForm.analyticAt_cuspFunction_discriminant (N := 1)).meromorphicAt
  rw [rankOne_cuspMass_of_meromorphicAt _ _
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hΔ)]
  have hinv : (fun z : ℍ ↦ ModularForm.discriminant z ^ (-1 : ℤ)) =
      (ModularForm.discriminant⁻¹ : ℍ → ℂ) := by
    funext z
    rw [_root_.zpow_neg_one, Pi.inv_apply]
  rw [← hinv, ModularForm.meromorphicOrderAt_cuspFunction_discriminant_zpow (-1)]
  norm_num

/-- The negative-weight rank-one `Δ⁻¹` Wronskian has no interior zeros. -/
theorem rankOne_invDiscriminant_zeroFree (z : ℍ) :
    modularWronskian (-12) (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) z ≠ 0 := by
  rw [congrFun (modularWronskian_fin_one (-12)
    (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ))) z]
  simpa only [Pi.inv_apply] using inv_ne_zero (ModularForm.discriminant_ne_zero z)

end TauCeti.GlobalWronskianValence
