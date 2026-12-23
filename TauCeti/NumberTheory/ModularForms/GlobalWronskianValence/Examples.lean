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

The component-growth premise is uniform over all real parts at `atImInfty`, not merely on a
fundamental strip. For covariant linearly independent families this restricts the result to families
with semisimple translation and unit-circle eigenvalues; arbitrary logarithmic and nonunitary
translation families are not claimed. -/

public noncomputable section

open Asymptotics Filter Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Modular ModularForm Topology

namespace TauCeti.GlobalWronskianValence

example (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    modularWronskian k F = 1 ∧ totalWeight 0 k = 0 := by
  exact ⟨modularWronskian_fin_zero k F, by simp [totalWeight_def]⟩

example :
    modularWronskian 4 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) = ModularForm.E₄ := by
  simp

example :
    modularWronskian 6 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) = ModularForm.E₆ := by
  simp

/-- Every even Eisenstein series of weight at least three supplies a covariance witness
and weighted interior mass `k/12` for its rank-one Wronskian family. -/
theorem rankOne_E_weightedInteriorMass {k : ℕ} (hk : 3 ≤ k) (hkEven : Even k) :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E hk : ℍ → ℂ)) i) ∣[(k : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E hk τ,
      wronskianInteriorMass (k : ℤ) 1 (fun _ : Fin 1 => (ModularForm.E hk : ℍ → ℂ))
        (fun _ => (ModularForm.E hk).holo') hρ = (k : ℚ) / 12 := by
  have hfne : (ModularForm.E hk : ℍ → ℂ) ≠ 0 := by
    intro h
    apply EisensteinSeries.E_ne_zero hk hkEven
    ext z
    exact congrFun h z
  exact rankOne_modularForm_weightedInteriorMass (ModularForm.E hk) hfne
    (ModularForm.qExpansionOrderAtCusp_E hk hkEven)

/-- The rank-one `E₄` family has covariance and weighted interior mass `1/3`. -/
theorem rankOne_E₄_weightedInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) i) ∣[(4 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₄ τ,
      wronskianInteriorMass 4 1 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ))
        (fun _ => ModularForm.E₄.holo') hρ = 1 / 3 := by
  obtain ⟨hρ, hmass⟩ :=
    rankOne_E_weightedInteriorMass (k := 4) (by norm_num) (by norm_num)
  refine ⟨hρ, ?_⟩
  convert hmass using 1
  norm_num

/-- The rank-one `E₆` family has covariance and weighted interior mass `1/2`. -/
theorem rankOne_E₆_weightedInteriorMass :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) i) ∣[(6 : ℤ)] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * ModularForm.E₆ τ,
      wronskianInteriorMass 6 1 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ))
        (fun _ => ModularForm.E₆.holo') hρ = 1 / 2 := by
  obtain ⟨hρ, hmass⟩ :=
    rankOne_E_weightedInteriorMass (k := 6) (by norm_num) (by norm_num)
  refine ⟨hρ, ?_⟩
  convert hmass using 1
  norm_num

/-- The rank-one Wronskian of `Δ⁻¹` has normalized cusp mass `-1`. -/
theorem rankOne_invDiscriminant_cuspMass :
    wronskianCuspMass (-12)
      (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) = -1 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [modularWronskian_fin_one]
  -- Expanding the stated normalized cusp mass leaves exactly the scalar order divided by twelve.
  change (((meromorphicOrderAt
    (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹ ^ 12) 0).untop₀ : ℤ) : ℚ) /
      12 = -1
  have heq : (fun z => (ModularForm.discriminant z)⁻¹ ^ (12 : ℕ)) =
      (fun z => ModularForm.discriminant z ^ (-12 : ℤ)) := by
    funext z
    norm_num [_root_.zpow_neg, _root_.zpow_ofNat, _root_.inv_pow]
  rw [heq, ModularForm.meromorphicOrderAt_cuspFunction_discriminant_zpow (-12)]
  norm_num

/-- The negative-weight rank-one `Δ⁻¹` Wronskian has no interior zeros. -/
theorem rankOne_invDiscriminant_zeroFree (z : ℍ) :
    modularWronskian (-12) (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) z ≠ 0 := by
  rw [congrFun (modularWronskian_fin_one (-12)
    (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ))) z]
  exact inv_ne_zero (ModularForm.discriminant_ne_zero z)

end TauCeti.GlobalWronskianValence
