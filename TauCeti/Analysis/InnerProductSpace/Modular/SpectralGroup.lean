/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.BorelPhase
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

/-!
# The spectral group of the modular ratio

Push the spectral measure forward by the logarithm of the absolute ratio.
The resulting exponential group acts as the identity at eigenvalues zero
and one. The regularized equation determines its values on the range of
`P * (1 - P)`, which need not be dense for a general normal operator.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
-/

open TauCeti TauCeti.Modular TauCeti.BoundedBorelFunction
namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) [IsStarNormal P]

private theorem borelCalculus_borelPhase_apply_eq_expGroup (t : ℝ) (x : H) :
    P.borelCalculus (borelPhase P t) x =
      (P.spectralPVM.map (fun z => Real.log ‖(1 - (z : ℂ)) / (z : ℂ)‖)
        (by fun_prop)).expGroup t x := by
  rw [ProjValMeasure.expGroup_apply, ProjValMeasure.integral_map, P.integral_spectralPVM]
  congr 2
  refine BoundedBorelFunction.ext fun z => ?_
  rw [borelPhase_apply, compStarAlgHom'_apply, expSymbol_apply, Complex.ofReal_mul, mul_comm]

/-- A normal operator has a strongly continuous unitary group realizing the
regularized multiplier. Its action is given by the Borel phase. -/
public theorem exists_unitaryGroup_regularized (P : H →L[ℂ] H) [IsStarNormal P] :
    let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
    ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
      (∀ x, U 0 x = x) ∧
      (∀ s t x, U (s + t) x = U s (U t x)) ∧
      (∀ x, Continuous (fun t => U t x)) ∧
      (∀ t x, U t (P (x - P x)) = cfc (regularizedMultiplier t) P x) ∧
      (∀ t x, U t x = P.borelCalculus (P.borelPhase t) x) := by
  intro inst
  let Q := P.spectralPVM.map (fun z => Real.log ‖(1 - (z : ℂ)) / (z : ℂ)‖) (by fun_prop)
  have hu (t : ℝ) : Q.integral (expSymbol t) ∈ unitary (H →L[ℂ] H) := by
    constructor
    · rw [← map_star, ← map_mul, star_expSymbol, expSymbol_neg_mul_self, map_one]
    · rw [← map_star, ← map_mul, star_expSymbol, mul_comm, expSymbol_neg_mul_self, map_one]
  let U (t : ℝ) := Unitary.linearIsometryEquiv ⟨Q.integral (expSymbol t), hu t⟩
  have hU (t : ℝ) (x : H) : U t x = Q.expGroup t x := by
    rw [ProjValMeasure.expGroup_apply]
    exact DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply ⟨_, hu t⟩) x
  refine ⟨U, fun x => (hU 0 x).trans (Q.expGroup.map_zero_apply x), ?_,
    ?_, ?_, ?_⟩
  · intro s t x
    rw [hU, hU, hU, Q.expGroup.map_add_apply]
  · intro x
    simp_rw [hU]
    exact Q.expGroup.continuous_orbit x
  · intro t x
    have hreg := P.borelCalculus_mul_regularizer t (P.borelPhase t) (fun _ _ _ => rfl)
    rw [hU, ← hreg, mul_apply_eq_comp, mul_apply_eq_comp, sub_apply, one_apply_eq_self]
    exact (borelCalculus_borelPhase_apply_eq_expGroup P t _).symm
  intro t x
  exact (hU t x).trans (borelCalculus_borelPhase_apply_eq_expGroup P t x).symm

end ContinuousLinearMap
