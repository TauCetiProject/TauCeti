/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.BetaGamma.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Algebra.Vertex.Borcherds.Basic

/-!
# Polynomial vector fields in the beta-gamma system

The lift of a coordinate vector field `p ∂ₐ` is the state `p(γ₀) βₐ,₋₁`. Its action on
functions recovers the ordinary derivation. On another lifted vector field the simple pole
contains a correction involving translation and the double pole is the negative product of
cross derivatives. These are the anomaly terms in the free-field realization of loop actions
on the big cell (E. Frenkel, *Langlands Correspondence for Loop Groups*, §5.5.2).

Coordinate formulas allow arbitrary index sets. For finitely many coordinates,
`derivationState` lifts polynomial derivations and `lie_ncoeff_field_derivationState`
computes the commutator at every pair of integral modes. We use the normal ordering
and physical gamma indexing of `TauCeti.Algebra.Vertex.BetaGamma.Basic`.
-/

public section

noncomputable section

open scoped VertexOperator
open MvPolynomial VertexOperator

namespace TauCeti.BetaGamma

variable {ι R : Type*} [CommRing R]

local notation "F" => MvPolynomial (ι × (ℕ ⊕ ℕ)) R
local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
local notation "Y" => FormalVertexAxioms.field (formalVertexAxioms (ι := ι) (R := R))

/-- The state lifting the polynomial vector field `p ∂ₐ`, with all gamma factors on the left. -/
def vectorFieldState (a : ι) (p : MvPolynomial ι R) : F :=
  γ p * X (a, Sum.inl 0)

/-- The lift in polynomial creation coordinates. -/
theorem vectorFieldState_eq (a : ι) (p : MvPolynomial ι R) :
    vectorFieldState a p = γ p * X (a, Sum.inl 0) := (rfl)

@[simp]
theorem vectorFieldState_zero (a : ι) : vectorFieldState a (0 : MvPolynomial ι R) = 0 := by
  simp [vectorFieldState_eq]

@[simp]
theorem vectorFieldState_add (a : ι) (p q : MvPolynomial ι R) :
    vectorFieldState a (p + q) = vectorFieldState a p + vectorFieldState a q := by
  simp [vectorFieldState_eq, add_mul]

@[simp]
theorem vectorFieldState_smul (a : ι) (r : R) (p : MvPolynomial ι R) :
    vectorFieldState a (r • p) = r • vectorFieldState a p := by
  simp [vectorFieldState_eq]

variable [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]

private theorem gamma_step (i : ι) (u v : F) (m : ℤ)
    (hv : ∀ j : ℕ, 1 ≤ j → pderiv (i, Sum.inl j) v = 0)
    (hu : ∀ j : ℕ, 2 ≤ j → ((Y u)[[m + j]]) v = 0) :
    ((Y (X (i, Sum.inr 0) * u))[[m]]) v =
      X (i, Sum.inr 0) * ((Y u)[[m]]) v + X (i, Sum.inr 1) * ((Y u)[[m + 1]]) v -
        ((Y u)[[m - 1]]) (pderiv (i, Sum.inl 0) v) := by
  rw [formalVertexAxioms_field_X_inr_zero_mul,
    ncoeff_normalOrder_gammaField_apply i _ _ _ hu hv]
  simp [Finset.sum_range_succ]

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
private theorem gamma_pderiv (a : ι) (q : MvPolynomial ι R) (n : ℕ) :
    pderiv (a, Sum.inr n) (γ q) = if n = 0 then γ (pderiv a q) else 0 := by
  split_ifs with h
  · subst n
    exact pderiv_rename (f := fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
      (fun _ _ h ↦ (Prod.mk.inj h).1) _ _
  · exact pderiv_rename_eq_zero_of_notMem_range (by simp [Ne.symm h]) _

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
private theorem beta_pderiv (a : ι) (q : MvPolynomial ι R) (n : ℕ) :
    pderiv (a, Sum.inl n) (γ q) = 0 :=
  pderiv_rename_eq_zero_of_notMem_range (by simp) _

private theorem field_mul_X (a i : ι) (p : MvPolynomial ι R) :
    Y (vectorFieldState a (p * X i)) = Y (X (i, Sum.inr 0) * vectorFieldState a p) := by
  simp only [vectorFieldState_eq, map_mul, rename_X]
  congr 1
  ring

private theorem field_C (a : ι) (r : R) :
    Y (vectorFieldState a (C r)) = r • betaField a := by
  rw [vectorFieldState_eq, rename_C, ← smul_eq_C_mul, map_smul,
    formalVertexAxioms_field_X_inl_zero]

private theorem modes_on_functions (a : ι) (p q : MvPolynomial ι R) :
    (∀ m : ℤ, 1 ≤ m → ((Y (vectorFieldState a p))[[m]]) (γ q) = 0) ∧
    ((Y (vectorFieldState a p))[[0]]) (γ q) = γ (p * pderiv a q) ∧
    ((Y (vectorFieldState a p))[[-1]]) (γ q) =
      vectorFieldState a (p * q) + translation (γ p) * γ (pderiv a q) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [field_C]
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · lift m to ℕ using by omega
      simp [gamma_pderiv, show m ≠ 0 by omega]
    · simp [smul_eq_C_mul, gamma_pderiv]
    · simp [vectorFieldState_eq, ncoeff_betaField,
        betaMode_apply_of_neg a (by decide : (-1 : ℤ) < 0),
        smul_eq_C_mul, ← MvPolynomial.algebraMap_eq]
      ring
  | add p s hp hs =>
    rw [vectorFieldState_add, map_add]
    refine ⟨fun m hm ↦ by simp [hp.1 m hm, hs.1 m hm], ?_, ?_⟩
    · simp [hp.2.1, hs.2.1, add_mul]
    · simp [hp.2.2, hs.2.2, vectorFieldState_eq a (_ * q)]
      ring
  | mul_X p i hp =>
    rw [field_mul_X]
    have step (m : ℤ) (hm : -1 ≤ m) := gamma_step i (vectorFieldState a p) (γ q) m
      (fun j _ ↦ beta_pderiv i q j) (fun j hj ↦ hp.1 _ (by omega))
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · rw [step m (by omega), hp.1 m hm, hp.1 _ (by omega)]
      simp [beta_pderiv]
    · rw [step 0 (by decide), hp.2.1, hp.1 _ (by decide)]
      simp [beta_pderiv]
      ring
    · rw [step (-1) (by decide), neg_add_cancel, hp.2.1, hp.2.2]
      simp [beta_pderiv, vectorFieldState_eq, Derivation.leibniz, translation_X]
      ring

/-- A lifted vector field differentiates a function by its zero mode. -/
@[simp]
theorem ncoeff_zero_field_vectorFieldState_rename (a : ι) (p q : MvPolynomial ι R) :
    ((Y (vectorFieldState a p))[[0]]) (γ q) = γ (p * pderiv a q) :=
  (modes_on_functions a p q).2.1

/-- The OPE with a function has at most a simple pole. -/
theorem ncoeff_field_vectorFieldState_rename_of_pos (a : ι) (p q : MvPolynomial ι R)
    {m : ℤ} (hm : 0 < m) : ((Y (vectorFieldState a p))[[m]]) (γ q) = 0 :=
  (modes_on_functions a p q).1 _ hm

/-- The regular product with a function includes the translate of the vector coefficient. -/
@[simp]
theorem ncoeff_neg_one_field_vectorFieldState_rename (a : ι) (p q : MvPolynomial ι R) :
    ((Y (vectorFieldState a p))[[-1]]) (γ q) =
      vectorFieldState a (p * q) + translation (γ p) * γ (pderiv a q) :=
  (modes_on_functions a p q).2.2

private theorem current_step [DecidableEq ι] (a b i : ι) (p q : MvPolynomial ι R)
    (m : ℤ) (hm : 0 ≤ m)
    (h : ∀ n : ℤ, 2 ≤ n → ((Y (vectorFieldState a p))[[n]]) (vectorFieldState b q) = 0) :
    ((Y (vectorFieldState a (p * X i)))[[m]]) (vectorFieldState b q) =
      X (i, Sum.inr 0) * ((Y (vectorFieldState a p))[[m]]) (vectorFieldState b q) +
      X (i, Sum.inr 1) * ((Y (vectorFieldState a p))[[m + 1]]) (vectorFieldState b q) -
      if i = b then ((Y (vectorFieldState a p))[[m - 1]]) (γ q) else 0 := by
  rw [field_mul_X, gamma_step i _ _ m _ (fun j hj ↦ h _ (by omega))]
  · congr 1
    by_cases hi : i = b <;> simp [vectorFieldState_eq, pderiv_X,
      beta_pderiv, hi, Ne.symm]
  · intro j hj
    simp [vectorFieldState_eq, pderiv_X, beta_pderiv,
      show 0 ≠ j by omega]

/-- Lifted polynomial vector fields have no poles beyond the double pole. -/
theorem ncoeff_field_vectorFieldState_vectorFieldState_of_two_le (a b : ι)
    (p q : MvPolynomial ι R) {m : ℤ} (hm : 2 ≤ m) :
    ((Y (vectorFieldState a p))[[m]]) (vectorFieldState b q) = 0 := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C r =>
    lift m to ℕ using by omega
    rw [field_C]
    simp [vectorFieldState_eq, gamma_pderiv, pderiv_X, show m ≠ 0 by omega]
  | add p s hp hs =>
    rw [vectorFieldState_add]
    simp [hp hm, hs hm]
  | mul_X p i hp =>
    rw [current_step a b i p q m (by omega) (fun _ hn ↦ hp hn),
      hp hm, hp (by omega : 2 ≤ m + 1)]
    simp [ncoeff_field_vectorFieldState_rename_of_pos a p q (by omega : 0 < m - 1)]

/-- The double pole is the negative product of the cross derivatives. -/
@[simp]
theorem ncoeff_one_field_vectorFieldState_vectorFieldState (a b : ι) (p q : MvPolynomial ι R) :
    ((Y (vectorFieldState a p))[[1]]) (vectorFieldState b q) =
      -γ (pderiv b p * pderiv a q) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [field_C]
    simp [vectorFieldState_eq, ncoeff_betaField,
      betaMode_apply_of_nonneg a (by decide : (0 : ℤ) ≤ 1),
      gamma_pderiv, pderiv_X]
  | add p s hp hs =>
    rw [vectorFieldState_add]
    simp [hp, hs, add_mul]
    ring
  | mul_X p i hp =>
    rw [current_step a b i p q 1 (by decide)
      (fun _ hn ↦ ncoeff_field_vectorFieldState_vectorFieldState_of_two_le a b p q hn),
      hp, ncoeff_field_vectorFieldState_vectorFieldState_of_two_le a b p q
        (by decide : (2 : ℤ) ≤ 1 + 1)]
    by_cases hi : i = b <;> simp [pderiv_X, hi] <;> ring

/-- The simple pole is the lift of the Lie bracket minus the translated cross derivative
times the other cross derivative. -/
@[simp]
theorem ncoeff_zero_field_vectorFieldState_vectorFieldState (a b : ι) (p q : MvPolynomial ι R) :
    ((Y (vectorFieldState a p))[[0]]) (vectorFieldState b q) =
      vectorFieldState b (p * pderiv a q) - vectorFieldState a (q * pderiv b p) -
        translation (γ (pderiv b p)) * γ (pderiv a q) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [field_C]
    simp [vectorFieldState_eq, ncoeff_betaField, betaMode_apply_of_nonneg a le_rfl,
      gamma_pderiv, pderiv_X, smul_eq_C_mul]
    ring
  | add p s hp hs =>
    rw [vectorFieldState_add]
    simp [hp, hs, add_mul, mul_add]
    ring
  | mul_X p i hp =>
    rw [current_step a b i p q 0 le_rfl
      (fun _ hn ↦ ncoeff_field_vectorFieldState_vectorFieldState_of_two_le a b p q hn), hp,
      zero_add, ncoeff_one_field_vectorFieldState_vectorFieldState, zero_sub,
      ncoeff_neg_one_field_vectorFieldState_rename]
    by_cases hi : i = b <;>
      simp [vectorFieldState_eq, pderiv_X, hi, Derivation.leibniz, translation_X] <;> ring

section Finite

variable [Fintype ι]

local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)

/-- The uncorrected beta-gamma lift of a polynomial derivation, linear in the derivation. -/
def derivationState : 𝒟 →ₗ[R] F where
  toFun D := ∑ i, vectorFieldState i (D (X i))
  map_add' D E := by simp [Finset.sum_add_distrib]
  map_smul' r D := by simp [Finset.smul_sum]

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
/-- The lifted state is the sum of the lifts of the coordinate vector fields. -/
theorem derivationState_apply (D : 𝒟) :
    derivationState D = ∑ i, vectorFieldState i (D (X i)) := (rfl)

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
/-- Lifting a multiple of a partial derivative recovers the corresponding coordinate state. -/
@[simp]
theorem derivationState_smul_pderiv (a : ι) (p : MvPolynomial ι R) :
    derivationState (p • pderiv a) = vectorFieldState a p := by
  classical
  simp [derivationState_apply, vectorFieldState_eq, pderiv_X, Pi.single_apply, apply_ite]

/-- On functions, the zero mode of the lift realizes the original derivation. -/
@[simp]
theorem ncoeff_zero_field_derivationState_rename (D : 𝒟) (q : MvPolynomial ι R) :
    ((Y (derivationState D))[[0]]) (γ q) = γ (D q) := by
  rw [derivationState_apply, derivation_apply_eq_sum D q]
  simp [map_sum, Finset.sum_apply, LinearMap.sum_apply, mul_comm]

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
/-- Differentiating in a beta creation variable reads off a coordinate of the derivation. -/
@[simp]
theorem pderiv_derivationState (D : 𝒟) (i : ι) :
    pderiv (i, Sum.inl 0) (derivationState D) = γ (D (X i)) := by
  classical
  simp [derivationState_apply, vectorFieldState_eq, map_sum, beta_pderiv, pderiv_X,
    Pi.single_apply, apply_ite]

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
/-- Lifting polynomial derivations to beta-gamma states is faithful. -/
theorem derivationState_injective :
    Function.Injective (derivationState (R := R) (ι := ι)) := by
  intro D E h
  ext i : 1
  apply rename_injective _ (show Function.Injective
    (fun j : ι ↦ ((j, Sum.inr 0) : ι × (ℕ ⊕ ℕ))) from fun _ _ e ↦ (Prod.mk.inj e).1)
  rw [← pderiv_derivationState, h, pderiv_derivationState]

private theorem product_sum (D E : 𝒟) (m : ℤ) :
    ((Y (derivationState D))[[m]]) (derivationState E) =
      ∑ a, ∑ b, ((Y (vectorFieldState a (D (X a))))[[m]]) (vectorFieldState b (E (X b))) := by
  simp only [derivationState_apply, map_sum, Finset.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- The order of the pole between two lifted derivations is at most two. -/
theorem ncoeff_field_derivationState_derivationState_of_two_le (D E : 𝒟)
    {m : ℤ} (hm : 2 ≤ m) : ((Y (derivationState D))[[m]]) (derivationState E) = 0 := by
  rw [product_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    ncoeff_field_vectorFieldState_vectorFieldState_of_two_le _ _ _ _ hm

/-- The double pole is minus the trace of the product of the two Jacobians. -/
@[simp]
theorem ncoeff_one_field_derivationState_derivationState (D E : 𝒟) :
    ((Y (derivationState D))[[1]]) (derivationState E) =
      -γ (∑ a, ∑ b, pderiv b (D (X a)) * pderiv a (E (X b))) := by
  simp only [product_sum, ncoeff_one_field_vectorFieldState_vectorFieldState, map_sum,
    Finset.sum_neg_distrib]

omit [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] in
private theorem bracket_sum (D E : 𝒟) :
    ∑ a, ∑ b, vectorFieldState b (D (X a) * pderiv a (E (X b))) =
      ∑ b, vectorFieldState b (D (E (X b))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [derivation_apply_eq_sum D (E (X b))]
  simp [vectorFieldState_eq, map_sum, Finset.mul_sum, mul_comm]

/-- The simple pole differs from the lifted bracket by a one-form term. -/
@[simp]
theorem ncoeff_zero_field_derivationState_derivationState (D E : 𝒟) :
    ((Y (derivationState D))[[0]]) (derivationState E) =
      derivationState ⁅D, E⁆ -
        ∑ a, ∑ b, translation (γ (pderiv b (D (X a)))) * γ (pderiv a (E (X b))) := by
  rw [product_sum]
  simp only [ncoeff_zero_field_vectorFieldState_vectorFieldState,
    Finset.sum_sub_distrib, bracket_sum D E, derivationState_apply, Derivation.commutator_apply]
  rw [Finset.sum_comm (f := fun a b ↦
    vectorFieldState a (E (X b) * pderiv b (D (X a)))), bracket_sum E D]
  simp [vectorFieldState_eq, sub_mul, Finset.sum_sub_distrib]

/-- The commutator of arbitrary loop modes of polynomial vector fields.
The two anomaly terms are the translated Jacobian contraction and the double pole
weighted by the first mode index. -/
theorem lie_ncoeff_field_derivationState (D E : 𝒟) (m n : ℤ) :
    ⁅(Y (derivationState D))[[m]], (Y (derivationState E))[[n]]⁆ =
      (Y (derivationState ⁅D, E⁆))[[m + n]] -
      (Y (∑ a, ∑ b, translation (γ (pderiv b (D (X a)))) * γ (pderiv a (E (X b)))))[[m + n]] -
      m • (Y (γ (∑ a, ∑ b, pderiv b (D (X a)) * pderiv a (E (X b)))))[[m + n - 1]] := by
  rw [FormalVertexAxioms.lie_ncoeff_field_eq_sum _ _ _ _ _ (N := 2)
    (fun j hj ↦ ncoeff_field_derivationState_derivationState_of_two_le D E (by omega))]
  simp [Finset.sum_range_succ, sub_eq_add_neg, -zsmul_eq_mul]

end Finite

end TauCeti.BetaGamma
