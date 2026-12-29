/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.Adelization.Growth
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic

/-!
# Check: the adelization of an Eisenstein series

Let `E_k` be the Eisenstein series of level one and even weight `k ≥ 3`, normalized to have constant
Fourier coefficient `1`. Its adelic lift of level `GL₂(Ô)` has moderate growth, but it is not
bounded: `φ(toSL2R z) = y^{k/2} E_k(z)` tends to infinity as `y → ∞`. So the growth condition on
adelic lifts cannot be replaced by boundedness of `y^{k/2} |f(z)|`.
-/

public section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.SpecialLinearGroup
  ModularForm NumberField TauCeti.AdelicGL2 UpperHalfPlane
open scoped MatrixGroups ModularForm Topology

namespace TauCeti.Examples.Adelization

variable {k : ℕ} (hk : 3 ≤ k) {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

include hk

/-- An adelic lift of `E_k` of level `GL₂(Ô)` has moderate growth. -/
theorem hasModerateGrowth_eisenstein
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 k (E hk) φ) :
    HasModerateGrowth height φ := by
  have hc := isCompact_principalLevel ℚ (Fin 2) (⊤ : Ideal ℤ)
  rw [principalLevel_top] at hc
  refine h.hasModerateGrowth hc (isOpenEmbedding_integralGL ℚ (Fin 2)).isOpen_range
    (map_det_range_integralGL ℚ (Fin 2)).ge (by simp [MonoidHom.ker_one])
    (ModularFormClass.continuous (E hk)) fun δ ↦ ?_
  rw [SlashInvariantForm.slash_action_eqn (E hk) _ (by simp)]
  exact ModularFormClass.bdd_at_infty (E hk)

/-- An adelic lift of `E_k` of level `GL₂(Ô)`, for even `k`, is not bounded. -/
theorem not_exists_forall_norm_le_eisenstein (hk2 : Even k)
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 k (E hk) φ) :
    ¬ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hval (z : ℍ) : ‖φ (ofReal (mapGL ℝ z.toSL2R))‖ = √z.im ^ k * ‖E hk z‖ := by
    rw [h.apply_ofReal_eq_unitarySlash (by simp), unitarySlash_toSL2R_apply_I, norm_mul,
      zpow_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have him : Tendsto (fun z : ℍ ↦ √z.im ^ k) atImInfty atTop :=
    (tendsto_pow_atTop (by omega)).comp (Real.tendsto_sqrt_atTop.comp tendsto_comap)
  have hE : Tendsto (fun z : ℍ ↦ ‖E hk z‖) atImInfty (𝓝 1) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty hk hk2).norm
  obtain ⟨z, hz⟩ := ((him.atTop_mul_pos one_pos hE).eventually_gt_atTop C).exists
  exact absurd (hC _) (not_le.mpr ((hval z).symm ▸ hz))

/-- The constant Fourier coefficient of `E_k` is `1`, for even `k`. -/
theorem qExpansion_coeff_zero_eisenstein (hk2 : Even k) :
    (qExpansion 1 (E hk)).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero hk hk2

end TauCeti.Examples.Adelization
