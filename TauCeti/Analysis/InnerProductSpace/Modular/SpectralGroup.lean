/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

import TauCeti.Algebra.Group.Semiconj
public import TauCeti.Analysis.InnerProductSpace.Modular.BorelPhase

/-!
# The spectral group of the modular ratio

Push the spectral measure forward by the logarithm of the absolute ratio.
The resulting exponential group acts as the identity at eigenvalues zero
and one. The regularized equation determines its values on the range of
`P * (1 - P)`, which need not be dense for a general normal operator. The predicate
`ContinuousLinearMap.HasBorelPhase` characterizes the group by its spectral
formula, independently of the construction.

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
  have hu (t : ℝ) : Q.integral (expSymbol t) ∈ unitary (H →L[ℂ] H) :=
    Unitary.map_mem Q.integral (Unitary.mem_iff_star_mul_self.mpr (by simp))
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

/-- The unitary family `U` acts by the Borel phase of `P` at every time. -/
public structure HasBorelPhase (P : H →L[ℂ] H) [IsStarNormal P] (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop where
  /-- Evaluation on a vector by the Borel functional calculus. -/
  apply_eq_borelCalculus : ∀ t x, U t x = P.borelCalculus (P.borelPhase t) x

namespace HasBorelPhase

variable {P} {U : ℝ → H ≃ₗᵢ[ℂ] H} (h : P.HasBorelPhase U)
include h

/-- The Borel phase determines the unitary family uniquely. -/
public theorem unique {V : ℝ → H ≃ₗᵢ[ℂ] H} (h' : P.HasBorelPhase V) : U = V := by
  funext t
  exact LinearIsometryEquiv.ext fun x =>
    (h.apply_eq_borelCalculus t x).trans (h'.apply_eq_borelCalculus t x).symm

/-- The unitary at time zero is the identity. -/
public theorem map_zero_apply (x : H) : U 0 x = x := by
  rw [h.apply_eq_borelCalculus, borelPhase_zero, map_one, one_apply_eq_self]

/-- Addition of times corresponds to composition. -/
public theorem map_add_apply (s t : ℝ) (x : H) : U (s + t) x = U s (U t x) := by
  simp only [h.apply_eq_borelCalculus, borelPhase_add, map_mul, mul_apply_eq_comp]

/-- The inverse unitary is given by time reversal. -/
public theorem symm_eq (t : ℝ) : (U t).symm = U (-t) := by
  ext x
  rw [LinearIsometryEquiv.symm_apply_eq, ← h.map_add_apply, add_neg_cancel, h.map_zero_apply]

/-- The spectral phase acts continuously on each vector. -/
public theorem continuous_apply (x : H) : Continuous fun t => U t x := by
  obtain ⟨V, _, _, cont, _, phase⟩ := P.exists_unitaryGroup_regularized
  rw [h.unique (V := V) ⟨phase⟩]
  exact cont x

/-- The unitary family commutes with every operator commuting with `P`. -/
public theorem apply_of_commute {T : H →L[ℂ] H} (hc : Commute T P) (t : ℝ) (x : H) :
    U t (T x) = T (U t x) := by
  rw [h.apply_eq_borelCalculus, h.apply_eq_borelCalculus]
  exact ((P.forall_commute_borelCalculus_iff T).mpr hc _).symm.apply_apply x

/-- The unitary family commutes with `P`. -/
public theorem apply_self (t : ℝ) (x : H) : U t (P x) = P (U t x) :=
  h.apply_of_commute (Commute.refl P) t x

/-- The half-eigenspace of `P` is fixed pointwise. -/
public theorem apply_eq_self_of_eq_sub {x : H} (hx : P x = x - P x) (t : ℝ) : U t x = x :=
  (h.apply_eq_borelCalculus t x).trans (P.borelCalculus_borelPhase_apply_of_eq_sub hx t)

/-- On the range of `P (1 - P)`, the phase is given by a continuous multiplier. -/
public theorem regularized (t : ℝ) (x : H) :
    let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
    U t (P (x - P x)) = cfc (regularizedMultiplier t) P x := by
  intro inst
  rw [h.apply_eq_borelCalculus,
    ← P.borelCalculus_mul_regularizer t (P.borelPhase t) (fun _ _ _ => rfl),
    mul_apply_eq_comp, mul_apply_eq_comp, sub_apply, one_apply_eq_self]

/-- Changing the phase at zero and one leaves the unitaries unchanged if `P (1 - P)`
has dense range. -/
public theorem eq_borelCalculus_of_denseRange (hd : DenseRange ⇑(P * (1 - P))) (t : ℝ)
    (f : BoundedBorelFunction (spectrum ℂ P))
    (hf : ∀ z : spectrum ℂ P, (z : ℂ) ≠ 0 → (z : ℂ) ≠ 1 → f z = P.borelPhase t z) :
    (U t).toContinuousLinearEquiv.toContinuousLinearMap = P.borelCalculus f :=
  P.eq_borelCalculus_of_regularized hd _ t (h.regularized t) f hf

end HasBorelPhase

/-- A normal operator determines a unique unitary family with its Borel phase. -/
public theorem existsUnique_hasBorelPhase : ∃! U, P.HasBorelPhase U := by
  obtain ⟨U, _, _, _, _, phase⟩ := P.exists_unitaryGroup_regularized
  exact ⟨U, ⟨phase⟩, fun _ h => h.unique ⟨phase⟩⟩

end ContinuousLinearMap
