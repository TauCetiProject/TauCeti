/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modular.SpectralGroup
public import TauCeti.Analysis.InnerProductSpace.ConjOperator.ContinuousFunctionalCalculus

/-!
# Antiunitary symmetry of the modular phase

An antiunitary taking a normal operator to the complement of another intertwines
their phases. The regularized multiplier gives the intertwining relation on the
closure of the regularized range. The orthogonal complement splits into the zero
and one eigenspaces, where the Borel phase acts as the identity.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§3–4.
-/

open scoped ComplexConjugate ContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TauCeti.Modular

private theorem conj_regularizedMultiplier_one_sub (t : ℝ) (z : ℂ) :
    conj (regularizedMultiplier t (conj (1 - z))) = regularizedMultiplier t z := by
  have hz : 1 - conj (1 - z) = conj z := by rw [map_sub, map_one, sub_sub_cancel]
  rw [regularizedMultiplier_apply, regularizedMultiplier_apply, hz, ← map_div₀,
    Complex.norm_conj, ← inv_div, norm_inv, Real.log_inv,
    map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg t, Complex.ofReal_neg,
    neg_mul_neg, mul_comm (1 - z)]

end TauCeti.Modular

namespace ContinuousLinearMap.HasBorelPhase

open TauCeti.Modular

variable {P : H →L[ℂ] H} [IsStarNormal P] {U : ℝ → H ≃ₗᵢ[ℂ] H}

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : K →L[ℂ] K} [IsStarNormal Q] {V : ℝ → K ≃ₗᵢ[ℂ] K} {J : H ≃ₗᵢ⋆[ℂ] K}

omit [IsStarNormal P] [IsStarNormal Q] in
private theorem conjOperator_cfc_regularizedMultiplier
    (hJ : J.conjOperator P = 1 - Q) (t : ℝ) :
    J.conjOperator (cfc (regularizedMultiplier t) P) = cfc (regularizedMultiplier t) Q := by
  rw [J.conjOperator_cfc, hJ]
  by_cases hQ : IsStarNormal Q
  case neg =>
    have hn : ¬ IsStarNormal (star (1 - Q)) := by
      intro h
      have h' : IsStarNormal (1 - star (star (1 - Q))) := inferInstance
      rw [star_star, sub_sub_cancel] at h'
      exact hQ h'
    rw [cfc_apply_of_not_predicate _ hn, cfc_apply_of_not_predicate _ hQ, star_zero]
  have hc : Continuous (regularizedMultiplier t) :=
    continuous_regularizedMultiplier.comp (Continuous.prodMk_right t)
  have he : cfc (fun z : ℂ => star (1 - z)) Q = star (1 - Q) := by
    rw [cfc_star (fun z : ℂ => 1 - z), cfc_sub (fun _ => 1) (fun z => z),
      cfc_const (1 : ℂ) Q, map_one, cfc_id' ℂ Q]
  rw [← he, ← cfc_comp _ _ _ hQ hc.continuousOn, ← cfc_star]
  exact cfc_congr fun z _ => conj_regularizedMultiplier_one_sub t z

/-- An antiunitary taking a normal operator to the complement of another
intertwines their modular phases, including on the endpoint eigenspaces. -/
public theorem intertwine_of_conjOperator_eq_one_sub (hu : P.HasBorelPhase U)
    (hv : Q.HasBorelPhase V) (hJ : J.conjOperator P = 1 - Q) (t : ℝ) (x : H) :
    V t (J x) = J (U t x) := by
  have hj (v : H) : J (P v) = J v - Q (J v) := by
    simpa only [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.symm_apply_apply,
      sub_apply, one_apply_eq_self] using DFunLike.congr_fun hJ (J v)
  have hw (v : H) : J (P (v - P v)) = Q (J v - Q (J v)) := by
    rw [hj, map_sub, hj, sub_sub_cancel, map_sub]
  let R := P * (1 - P)
  have hR : IsStarNormal R := by
    have h := IsStarNormal.cfc_map (fun z : ℂ => z * (1 - z)) P
    rw [cfc_mul (fun z => z) (fun z => 1 - z), cfc_sub (fun _ => 1) (fun z => z),
      cfc_const (1 : ℂ) P, map_one, cfc_id' ℂ P] at h
    exact h
  have he : Set.EqOn (V t ∘ J) (J ∘ U t) R.range := by
    rintro _ ⟨v, rfl⟩
    have h := DFunLike.congr_fun (conjOperator_cfc_regularizedMultiplier hJ t) (J v)
    simp only [LinearIsometryEquiv.conjOperator_apply, LinearIsometryEquiv.symm_apply_apply] at h
    change V t (J (P (v - P v))) = J (U t (P (v - P v)))
    rw [hw, hu.regularized, hv.regularized, h]
  obtain ⟨y, hy, z, hz, rfl⟩ := R.range.topologicalClosure.exists_add_mem_mem_orthogonal x
  rw [Submodule.orthogonal_closure, IsStarNormal.orthogonal_range hR] at hz
  change P (z - P z) = 0 at hz
  have hy' : V t (J y) = J (U t y) := he.closure ((V t).continuous.comp J.continuous)
    (J.continuous.comp (U t).continuous) hy
  rw [map_add, map_add, map_add, map_add, hy']
  congr 1
  -- On the kernel, J swaps the zero and one eigenvectors.
  have h₀ : P (z - P z) = (0 : ℂ) • (z - P z) := by rw [hz, zero_smul]
  have h₁ : P (P z) = (1 : ℂ) • P z := by
    rw [map_sub, sub_eq_zero] at hz
    rw [one_smul, ← hz]
  have k₁ : Q (J (z - P z)) = (1 : ℂ) • J (z - P z) := by
    rw [one_smul, eq_comm, ← sub_eq_zero, ← hj, hz, map_zero]
  have k₀ : Q (J (P z)) = (0 : ℂ) • J (P z) := by
    have h := hj (P z)
    rw [h₁, one_smul] at h
    rw [zero_smul]
    exact sub_eq_self.mp h.symm
  rw [← sub_add_cancel z (P z), map_add, map_add, map_add, map_add]
  rw [hu.apply_of_apply_eq_smul h₀, hu.apply_of_apply_eq_smul h₁,
    hv.apply_of_apply_eq_smul k₀, hv.apply_of_apply_eq_smul k₁]
  simp

end ContinuousLinearMap.HasBorelPhase
