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

/-- Under the explicit totalized-order convention, the empty determinant has zero cusp mass. -/
theorem rankZero_cuspMass (k : ℤ) (F : Fin 0 → ℍ → ℂ) :
    wronskianCuspMass k F = 0 := by
  rw [wronskianCuspMass_eq]
  rw [wronskianCuspOrder_eq]
  rw [modularWronskian_fin_zero]
  simp [meromorphicOrderAt_const]


example :
    modularWronskian 4 (fun _ : Fin 1 => (ModularForm.E₄ : ℍ → ℂ)) = ModularForm.E₄ := by
  simp


example :
    modularWronskian 6 (fun _ : Fin 1 => (ModularForm.E₆ : ℍ → ℂ)) = ModularForm.E₆ := by
  simp

private theorem rankOne_cuspMass_eq_zero (k : ℤ) (f : ℍ → ℂ)
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (horder : qExpansionOrderAtCusp 1 f = 0) :
    wronskianCuspMass k (fun _ : Fin 1 => f) = 0 := by
  have hpow : AnalyticAt ℂ (cuspFunction 1 (f ^ 12)) 0 := by
    rw [UpperHalfPlane.cuspFunction_pow hf.continuousAt]
    exact hf.pow 12
  rw [wronskianCuspMass_eq, wronskianCuspOrder_eq, modularWronskian_fin_one]
  rw [← Pi.pow_def f 12]
  rw [← qExpansionOrderAtCusp_eq_meromorphicOrderAt_untop₀ hpow,
    qExpansionOrderAtCusp_pow 12 hf, horder]
  norm_num

private theorem rankOne_modularForm_weightedInteriorMass {k : ℤ}
    (f : ModularForm
      (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range k)
    (hfne : (f : ℍ → ℂ) ≠ 0)
    (horder : qExpansionOrderAtCusp 1 (f : ℍ → ℂ) = 0) :
    ∃ hρ : ∀ γ i, ((fun _ : Fin 1 => (f : ℍ → ℂ)) i) ∣[k] γ =
        fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
          Matrix (Fin 1) (Fin 1) ℂ) i j * f τ,
      wronskianInteriorMass k 1 (fun _ : Fin 1 => (f : ℍ → ℂ))
        (fun _ => (f).holo') hρ = (k : ℚ) / 12 := by
  let F : Fin 1 → ℍ → ℂ := fun _ => f
  have hF : ∀ i, MDiff (F i) := fun _ => (f).holo'
  have hli : LinearIndependent ℂ F := by
    rw [linearIndependent_unique_iff]
    exact hfne
  have hρ : ∀ γ i, F i ∣[k] γ =
      fun τ => ∑ j, ((1 : SL(2, ℤ) →* GL (Fin 1) ℂ) γ :
        Matrix (Fin 1) (Fin 1) ℂ) i j * F j τ := by
    intro γ i
    fin_cases i
    have hs := SlashInvariantForm.slash_action_eqn (f)
      (Matrix.SpecialLinearGroup.mapGL ℝ γ) (by simp)
    simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL, F,
      one_apply, Matrix.GeneralLinearGroup.coe_one] using hs
  have hgrowth : ∀ i, F i =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp ((0 : ℝ) * z.im) := by
    intro i
    simpa only [IsBoundedAtImInfty, BoundedAtFilter, F, zero_mul, Real.exp_zero, Pi.one_def] using
      ModularFormClass.bdd_at_infty (f)
  have han := ModularFormClass.analyticAt_cuspFunction_zero (f)
    one_pos one_mem_strictPeriods_SL
  have hmass : wronskianCuspMass k F = 0 :=
    rankOne_cuspMass_eq_zero k (f : ℍ → ℂ) han
      horder
  refine ⟨hρ, ?_⟩
  have hval := wronskianInteriorMass_eq (k := k) (ρ := 1)
    hF hli hρ (fun _ => 0) hgrowth
  rw [hmass] at hval
  simpa [totalWeight_def] using hval

/-- Every even Eisenstein series of weight at least three supplies the full rank-one global
Wronskian divisor identity, including its covariance and uniform growth premises. -/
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

/-- The actual global-divisor endpoint for the rank-one `E₄` family. -/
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

/-- The actual global-divisor endpoint for the rank-one `E₆` family. -/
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

private theorem meromorphicOrderAt_cuspFunction_invDiscriminant :
    meromorphicOrderAt (cuspFunction 1 (ModularForm.discriminant⁻¹)) 0 = -1 := by
  calc
    _ = ((-1 : ℤ) : WithTop ℤ) := by
      simpa only [_root_.zpow_neg_one, Pi.inv_def] using
        ModularForm.meromorphicOrderAt_cuspFunction_discriminant_zpow (-1)
    _ = -1 := by norm_num

private theorem meromorphicOrderAt_cuspFunction_invDiscriminant_pow_twelve :
    meromorphicOrderAt
      (cuspFunction 1 fun z => (ModularForm.discriminant z)⁻¹ ^ 12) 0 = -12 := by
  have hΔ : MeromorphicAt (cuspFunction 1 ModularForm.discriminant) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL).meromorphicAt
  have hinv := UpperHalfPlane.meromorphicAt_cuspFunction_inv hΔ
  have heq : cuspFunction 1 (fun z => (ModularForm.discriminant z)⁻¹ ^ 12) =ᶠ[𝓝[≠] 0]
      (cuspFunction 1 (ModularForm.discriminant⁻¹)) ^ 12 := by
    simpa only [Pi.inv_apply, Pi.pow_def] using
      UpperHalfPlane.cuspFunction_map_eventuallyEq (h := 1) (· ^ 12)
        (ModularForm.discriminant⁻¹)
  rw [meromorphicOrderAt_congr heq]
  -- The preceding equality already puts both sides in the same function-power representation.
  change meromorphicOrderAt ((cuspFunction 1 (ModularForm.discriminant⁻¹)) ^ 12) 0 = -12
  rw [meromorphicOrderAt_pow hinv, meromorphicOrderAt_cuspFunction_invDiscriminant]
  -- Normalize the numeral casts in WithTop explicitly before using its multiplicative coercion.
  change ((12 : ℤ) : WithTop ℤ) * ((-1 : ℤ) : WithTop ℤ) =
    ((-12 : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_mul]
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
  rw [meromorphicOrderAt_cuspFunction_invDiscriminant_pow_twelve]
  norm_num

/-- The negative-weight rank-one `Δ⁻¹` Wronskian has no interior zeros. -/
theorem rankOne_invDiscriminant_zeroFree (z : ℍ) :
    modularWronskian (-12) (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ)) z ≠ 0 := by
  rw [congrFun (modularWronskian_fin_one (-12)
    (fun _ : Fin 1 => (ModularForm.discriminant⁻¹ : ℍ → ℂ))) z]
  exact inv_ne_zero (ModularForm.discriminant_ne_zero z)

end TauCeti.GlobalWronskianValence
