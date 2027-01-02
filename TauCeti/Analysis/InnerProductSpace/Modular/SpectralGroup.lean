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
  simp_rw [h.apply_eq_borelCalculus, borelCalculus_borelPhase_apply_eq_expGroup]
  exact Semigroups.StronglyContinuousGroup.continuous_orbit _ x

/-- The unitary family commutes with every operator commuting with `P`. -/
public theorem apply_comm_of_commute {T : H →L[ℂ] H} (hc : Commute T P) (t : ℝ) (x : H) :
    U t (T x) = T (U t x) := by
  rw [h.apply_eq_borelCalculus, h.apply_eq_borelCalculus]
  exact ((P.forall_commute_borelCalculus_iff T).mpr hc _).symm.apply_apply x

/-- The action of a phase unitary on a `z`-eigenvector of `P`. -/
public theorem apply_of_apply_eq_smul {x : H} {z : ℂ} (hx : P x = z • x) (t : ℝ) :
    U t x = Complex.exp (((t * Real.log ‖(1 - z) / z‖ : ℝ) : ℂ) * Complex.I) • x :=
  (h.apply_eq_borelCalculus t x).trans (P.borelCalculus_borelPhase_apply_of_apply_eq_smul hx t)

/-- The half-eigenspace of `P` is fixed pointwise. -/
public theorem apply_eq_self_of_eq_sub {x : H} (hx : P x = x - P x) (t : ℝ) : U t x = x :=
  (h.apply_eq_borelCalculus t x).trans (P.borelCalculus_borelPhase_apply_eq_self_of_eq_sub hx t)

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
    (U t).toContinuousLinearEquiv.toContinuousLinearMap = P.borelCalculus f := by
  refine P.eq_borelCalculus_of_regularized ?_ _ t (h.regularized t) f hf
  simpa only [FunLike.coe_mul_eq_comp, Function.comp_def, sub_apply, one_apply_eq_self] using hd

/-- The phase group fixes the kernel of the regularizer pointwise. -/
public theorem apply_eq_self_of_regularizer_eq_zero {x : H} (hx : P (x - P x) = 0) (t : ℝ) :
    U t x = x := by
  -- Split `x` into eigenvectors for the eigenvalues one and zero.
  have h1 : P (P x) = (1 : ℂ) • P x := by
    rw [one_smul]
    exact (sub_eq_zero.mp ((map_sub P x (P x)).symm.trans hx)).symm
  have h0 : P (x - P x) = (0 : ℂ) • (x - P x) := by rw [hx, zero_smul]
  have e1 : U t (P x) = P x := by simpa using h.apply_of_apply_eq_smul h1 t
  have e0 : U t (x - P x) = x - P x := by simpa using h.apply_of_apply_eq_smul h0 t
  rw [← add_sub_cancel (P x) x, map_add, e1, e0]

/-- An operator satisfying the regularized identity and fixing the kernel of the regularizer
pointwise is the phase unitary. Unlike `eq_borelCalculus_of_denseRange`, this needs no
dense-range assumption. -/
public theorem apply_eq_of_regularized (V : H →L[ℂ] H) (t : ℝ)
    (hr : let : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
      ∀ v, V (P (v - P v)) = cfc (regularizedMultiplier t) P v)
    (hk : ∀ v, P (v - P v) = 0 → V v = v) (x : H) : V x = U t x := by
  let _ : CStarAlgebra (H →L[ℂ] H) := CStarAlgebra.mk
  let A : H →L[ℂ] H := P * (1 - P)
  have hA (v : H) : A v = P (v - P v) := by
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self]
  have hn : IsStarNormal A := by
    have e : A = cfc (fun z : ℂ => z * (1 - z)) P := by
      rw [cfc_mul (fun z : ℂ => z) (fun z => 1 - z) P, cfc_sub (fun _ => (1 : ℂ)) (fun z => z) P,
        cfc_const_one ℂ P, cfc_id' ℂ P]
    rw [e]
    infer_instance
  let W : H →L[ℂ] H := U t
  -- The two operators agree on the range and on the kernel of `A`.
  have hR : A.range ≤ (V - W).ker := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, sub_apply,
      sub_eq_zero, hA, hr, ← h.regularized t v, LinearIsometryEquiv.coe_coe'']
  have hK : A.rangeᗮ ≤ (V - W).ker := by
    rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hn]
    intro v hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hA] at hv
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero, hk v hv,
      LinearIsometryEquiv.coe_coe'', h.apply_eq_self_of_regularizer_eq_zero hv t]
  have hT : (V - W).ker = ⊤ := by
    have hc := A.range.topologicalClosure_minimal hR (V - W).isClosed_ker
    rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection
      (K := A.range.topologicalClosure), Submodule.orthogonal_closure]
    exact sup_le hc hK
  have hx : x ∈ (V - W).ker := hT ▸ Submodule.mem_top
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero,
    LinearIsometryEquiv.coe_coe''] at hx

end HasBorelPhase

/-- A normal operator determines a unique unitary family with its Borel phase. -/
public theorem existsUnique_hasBorelPhase : ∃! U, P.HasBorelPhase U := by
  have hu (t : ℝ) : P.borelCalculus (P.borelPhase t) ∈ unitary (H →L[ℂ] H) := by
    apply Unitary.map_mem P.borelCalculus
    rw [Unitary.mem_iff_star_mul_self, star_borelPhase, ← borelPhase_add, neg_add_cancel,
      borelPhase_zero]
  let U (t : ℝ) := Unitary.linearIsometryEquiv ⟨_, hu t⟩
  have h : P.HasBorelPhase U :=
    ⟨fun t x => DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply ⟨_, hu t⟩) x⟩
  exact ⟨U, h, fun _ h' => h'.unique h⟩

end ContinuousLinearMap
