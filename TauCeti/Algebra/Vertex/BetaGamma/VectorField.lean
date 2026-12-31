/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.BetaGamma.OneForm
public import TauCeti.RingTheory.Derivation.DoubleContraction
import TauCeti.Algebra.Vertex.Borcherds.Basic
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.RingTheory.Kaehler.Basic

/-!
# Polynomial vector fields in the beta-gamma system

The lift of a coordinate vector field `p ∂ₐ` is the state `p(γ₀) βₐ,₋₁`
(`TauCeti.BetaGamma.vectorFieldState`), and for finitely many coordinates
`TauCeti.BetaGamma.derivationState` lifts every polynomial derivation. The zero mode of the lift
of `D` acts on functions as `D`, and on one-forms (`TauCeti.BetaGamma.oneFormState`) as the Lie
derivative. The lift does not respect brackets: with `J_D` the Jacobian matrix of `D`,

`D₍₀₎ E = [D, E] - tr (dJ_D · J_E)` and `D₍₁₎ E = - tr (J_D J_E)`.

The two corrections are `Derivation.doubleContractionForm` and `Derivation.doubleContraction`.
They are the anomaly in the free-field realization of loop actions on the big cell. Adding to the
lift of `D` a one-form `ω` changes them by a coboundary:

`(D + ω)₍₀₎ (E + η) = [D, E] + (L_D η - L_E ω + d (ι_E ω) - tr (dJ_D · J_E))`,
`(D + ω)₍₁₎ (E + η) = ι_D η + ι_E ω - tr (J_D J_E)`.

Coordinate formulas allow arbitrary index sets. We use the normal ordering and physical gamma
indexing of `TauCeti.Algebra.Vertex.BetaGamma.Basic`.

## Main definitions

* `TauCeti.BetaGamma.vectorFieldState`: the state of a coordinate vector field `p ∂ₐ`.
* `TauCeti.BetaGamma.derivationState`: the state of a polynomial derivation.

## Main results

* `Derivation.ncoeff_zero_field_derivationState_derivationState`,
  `Derivation.ncoeff_one_field_derivationState_derivationState`: the anomaly of the lift.
* `Derivation.lie_ncoeff_field_derivationState`: the commutator of two lifted derivations at every
  pair of integral modes.
* `Derivation.ncoeff_zero_field_derivationState_oneFormState`,
  `Derivation.ncoeff_one_field_derivationState_oneFormState` and their companions in the other
  order: the products of lifted derivations with one-forms.
* `Derivation.ncoeff_zero_field_derivationState_add_oneFormState`,
  `Derivation.ncoeff_one_field_derivationState_add_oneFormState`: the products of vector fields
  corrected by one-forms.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.5.2, for the anomaly and the two-cocycle it defines.
-/

public section

noncomputable section

open scoped VertexOperator
open MvPolynomial VertexOperator

namespace TauCeti.BetaGamma

variable {ι R : Type*}

local notation "F" => MvPolynomial (ι × (ℕ ⊕ ℕ)) R
local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
local notation "Y" => FormalVertexAxioms.field (formalVertexAxioms (ι := ι) (R := R))
local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)

section States

variable [CommSemiring R]

/-- The state lifting the polynomial vector field `p ∂ₐ`, with all gamma factors on the left. -/
def vectorFieldState (a : ι) : MvPolynomial ι R →ₗ[R] F :=
  LinearMap.mulRight R (X (a, Sum.inl 0)) ∘ₗ (γ).toLinearMap

/-- The lift in polynomial creation coordinates. -/
theorem vectorFieldState_apply (a : ι) (p : MvPolynomial ι R) :
    vectorFieldState a p = γ p * X (a, Sum.inl 0) := (rfl)

variable [Fintype ι]

/-- The uncorrected beta-gamma lift of a polynomial derivation, linear in the derivation. -/
def derivationState : 𝒟 →ₗ[R] F := by
  classical
  exact LinearMap.lsum R (fun _ : ι ↦ MvPolynomial ι R) R vectorFieldState ∘ₗ
    (mkDerivationEquiv R).symm.toLinearMap

/-- The lifted state is the sum of the lifts of the coordinate vector fields. -/
theorem _root_.Derivation.derivationState_apply (D : 𝒟) :
    derivationState D = ∑ i, vectorFieldState i (D (X i)) := by
  simp only [derivationState, LinearMap.comp_apply, LinearMap.lsum_apply, LinearMap.sum_apply,
    LinearMap.proj_apply]
  -- The inverse of mkDerivationEquiv evaluates the derivation on each generator.
  rfl

/-- Lifting a multiple of a partial derivative recovers the corresponding coordinate state. -/
@[simp]
theorem derivationState_smul_pderiv (a : ι) (p : MvPolynomial ι R) :
    derivationState (p • pderiv a) = vectorFieldState a p := by
  classical
  simp [Derivation.derivationState_apply, vectorFieldState_apply, pderiv_X, Pi.single_apply,
    apply_ite]

/-- Differentiating in a beta creation variable reads off a coordinate of the derivation. -/
@[simp]
theorem _root_.Derivation.pderiv_derivationState (D : 𝒟) (i : ι) :
    pderiv (i, Sum.inl 0) (derivationState D) = γ (D (X i)) := by
  classical
  simp [D.derivationState_apply, vectorFieldState_apply, map_sum, pderiv_inl_rename_inr_zero,
    pderiv_X, Pi.single_apply, apply_ite]

/-- Lifting polynomial derivations to beta-gamma states is faithful. -/
theorem derivationState_injective :
    Function.Injective (derivationState (R := R) (ι := ι)) := by
  intro D E h
  ext i : 1
  apply rename_injective _ (show Function.Injective
    (fun j : ι ↦ ((j, Sum.inr 0) : ι × (ℕ ⊕ ℕ))) from fun _ _ e ↦ (Prod.mk.inj e).1)
  rw [← D.pderiv_derivationState, h, E.pderiv_derivationState]

private theorem bracket_sum (D E : 𝒟) :
    ∑ a, ∑ b, vectorFieldState b (D (X a) * pderiv a (E (X b))) =
      ∑ b, vectorFieldState b (D (E (X b))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [derivation_apply_eq_sum D (E (X b))]
  simp [map_sum, mul_comm]

end States

variable [CommRing R] [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]

private theorem gamma_step (i : ι) (u v : F) (m : ℤ)
    (hv : ∀ j : ℕ, 1 ≤ j → pderiv (i, Sum.inl j) v = 0)
    (hu : ∀ j : ℕ, 2 ≤ j → ((Y u)[[m + j]]) v = 0) :
    ((Y (X (i, Sum.inr 0) * u))[[m]]) v =
      X (i, Sum.inr 0) * ((Y u)[[m]]) v + X (i, Sum.inr 1) * ((Y u)[[m + 1]]) v -
        ((Y u)[[m - 1]]) (pderiv (i, Sum.inl 0) v) := by
  rw [formalVertexAxioms_field_X_inr_zero_mul,
    ncoeff_normalOrder_gammaField_apply i _ _ _ hu hv]
  simp [Finset.sum_range_succ]

private theorem field_mul_X (a i : ι) (p : MvPolynomial ι R) :
    Y (vectorFieldState a (p * X i)) = Y (X (i, Sum.inr 0) * vectorFieldState a p) := by
  simp only [vectorFieldState_apply, map_mul, rename_X]
  congr 1
  ring

private theorem field_C (a : ι) (r : R) :
    Y (vectorFieldState a (C r)) = r • betaField a := by
  rw [vectorFieldState_apply, rename_C, ← smul_eq_C_mul, map_smul,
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
      simp [pderiv_inr_rename_inr_zero, show m ≠ 0 by omega]
    · simp [smul_eq_C_mul, pderiv_inr_rename_inr_zero]
    · simp [vectorFieldState_apply, ncoeff_betaField,
        betaMode_apply_of_neg a (by decide : (-1 : ℤ) < 0),
        smul_eq_C_mul, ← MvPolynomial.algebraMap_eq]
      ring
  | add p s hp hs =>
    rw [map_add, map_add]
    refine ⟨fun m hm ↦ by simp [hp.1 m hm, hs.1 m hm], ?_, ?_⟩
    · simp [hp.2.1, hs.2.1, add_mul]
    · simp [hp.2.2, hs.2.2, vectorFieldState_apply a (_ * q)]
      ring
  | mul_X p i hp =>
    rw [field_mul_X]
    have step (m : ℤ) (hm : -1 ≤ m) := gamma_step i (vectorFieldState a p) (γ q) m
      (fun j _ ↦ pderiv_inl_rename_inr_zero i q j) (fun j hj ↦ hp.1 _ (by omega))
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · rw [step m (by omega), hp.1 m hm, hp.1 _ (by omega)]
      simp [pderiv_inl_rename_inr_zero]
    · rw [step 0 (by decide), hp.2.1, hp.1 _ (by decide)]
      simp [pderiv_inl_rename_inr_zero]
      ring
    · rw [step (-1) (by decide), neg_add_cancel, hp.2.1, hp.2.2]
      simp [pderiv_inl_rename_inr_zero, vectorFieldState_apply, Derivation.leibniz, translation_X]
      ring

/-- A lifted vector field differentiates a function by its zero mode. -/
@[simp]
theorem ncoeff_zero_field_vectorFieldState_rename (a : ι) (p q : MvPolynomial ι R) :
    ((Y (vectorFieldState a p))[[0]]) (γ q) = γ (p * pderiv a q) :=
  (modes_on_functions a p q).2.1

/-- The OPE with a function has at most a simple pole. -/
@[simp]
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
    by_cases hi : i = b <;> simp [vectorFieldState_apply, pderiv_X,
      pderiv_inl_rename_inr_zero, hi, Ne.symm]
  · intro j hj
    simp [vectorFieldState_apply, pderiv_X, pderiv_inl_rename_inr_zero,
      show 0 ≠ j by omega]

/-- Lifted polynomial vector fields have no poles beyond the double pole. -/
@[simp]
theorem ncoeff_field_vectorFieldState_vectorFieldState_of_two_le (a b : ι)
    (p q : MvPolynomial ι R) {m : ℤ} (hm : 2 ≤ m) :
    ((Y (vectorFieldState a p))[[m]]) (vectorFieldState b q) = 0 := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C r =>
    lift m to ℕ using by omega
    rw [field_C]
    simp [vectorFieldState_apply, pderiv_inr_rename_inr_zero, pderiv_X, show m ≠ 0 by omega]
  | add p s hp hs =>
    rw [map_add]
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
    simp [vectorFieldState_apply, ncoeff_betaField,
      betaMode_apply_of_nonneg a (by decide : (0 : ℤ) ≤ 1),
      pderiv_inr_rename_inr_zero, pderiv_X]
  | add p s hp hs =>
    rw [map_add]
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
    simp [vectorFieldState_apply, ncoeff_betaField, betaMode_apply_of_nonneg a le_rfl,
      pderiv_inr_rename_inr_zero, pderiv_X, smul_eq_C_mul]
    ring
  | add p s hp hs =>
    rw [map_add]
    simp [hp, hs, add_mul, mul_add]
    ring
  | mul_X p i hp =>
    rw [current_step a b i p q 0 le_rfl
      (fun _ hn ↦ ncoeff_field_vectorFieldState_vectorFieldState_of_two_le a b p q hn), hp,
      zero_add, ncoeff_one_field_vectorFieldState_vectorFieldState, zero_sub,
      ncoeff_neg_one_field_vectorFieldState_rename]
    by_cases hi : i = b <;>
      simp [vectorFieldState_apply, pderiv_X, hi, Derivation.leibniz, translation_X] <;> ring

section Finite

variable [Fintype ι]

/-- On functions, the zero mode of the lift realizes the original derivation. -/
@[simp]
theorem _root_.Derivation.ncoeff_zero_field_derivationState_rename (D : 𝒟) (q : MvPolynomial ι R) :
    ((Y (derivationState D))[[0]]) (γ q) = γ (D q) := by
  rw [D.derivationState_apply, derivation_apply_eq_sum D q]
  simp [map_sum, Finset.sum_apply, LinearMap.sum_apply, mul_comm]

/-- The lift of a derivation has at most a simple pole with a function. -/
@[simp]
theorem _root_.Derivation.ncoeff_field_derivationState_rename_of_pos (D : 𝒟) (q : MvPolynomial ι R)
    {m : ℤ} (hm : 0 < m) : ((Y (derivationState D))[[m]]) (γ q) = 0 := by
  simp only [D.derivationState_apply, map_sum, Finset.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ ncoeff_field_vectorFieldState_rename_of_pos _ _ _ hm

private theorem product_sum (D E : 𝒟) (m : ℤ) :
    ((Y (derivationState D))[[m]]) (derivationState E) =
      ∑ a, ∑ b, ((Y (vectorFieldState a (D (X a))))[[m]]) (vectorFieldState b (E (X b))) := by
  simp only [Derivation.derivationState_apply, map_sum, Finset.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- The order of the pole between two lifted derivations is at most two. -/
@[simp]
theorem _root_.Derivation.ncoeff_field_derivationState_derivationState_of_two_le (D E : 𝒟)
    {m : ℤ} (hm : 2 ≤ m) : ((Y (derivationState D))[[m]]) (derivationState E) = 0 := by
  rw [product_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    ncoeff_field_vectorFieldState_vectorFieldState_of_two_le _ _ _ _ hm

/-- The double pole is minus the double contraction of the two derivations, the trace of the product
of their Jacobian matrices. -/
@[simp]
theorem _root_.Derivation.ncoeff_one_field_derivationState_derivationState (D E : 𝒟) :
    ((Y (derivationState D))[[1]]) (derivationState E) = -γ (D.doubleContraction E) := by
  simp only [product_sum, ncoeff_one_field_vectorFieldState_vectorFieldState,
    Derivation.doubleContraction_eq_sum, map_sum, Finset.sum_neg_distrib]

/-- The simple pole differs from the lifted bracket by the one-form of the double contraction. -/
@[simp]
theorem _root_.Derivation.ncoeff_zero_field_derivationState_derivationState (D E : 𝒟) :
    ((Y (derivationState D))[[0]]) (derivationState E) =
      derivationState ⁅D, E⁆ - oneFormState (D.doubleContractionForm E) := by
  rw [product_sum]
  simp only [ncoeff_zero_field_vectorFieldState_vectorFieldState,
    Finset.sum_sub_distrib, bracket_sum D E, Derivation.derivationState_apply,
    Derivation.commutator_apply, Derivation.doubleContractionForm_eq_sum, map_sum,
    oneFormState_smul, oneFormState_D]
  rw [Finset.sum_comm (f := fun a b ↦
    vectorFieldState a (E (X b) * pderiv b (D (X a)))), bracket_sum E D]
  simp [Finset.sum_sub_distrib, mul_comm]

/-- The commutator of arbitrary loop modes of polynomial vector fields.
The two anomaly terms are the one-form of the double contraction and the double pole
weighted by the first mode index. -/
theorem _root_.Derivation.lie_ncoeff_field_derivationState (D E : 𝒟) (m n : ℤ) :
    ⁅(Y (derivationState D))[[m]], (Y (derivationState E))[[n]]⁆ =
      (Y (derivationState ⁅D, E⁆))[[m + n]] -
      (Y (oneFormState (D.doubleContractionForm E)))[[m + n]] -
      m • (Y (γ (D.doubleContraction E)))[[m + n - 1]] := by
  rw [FormalVertexAxioms.lie_ncoeff_field_eq_sum _ _ _ _ _ (N := 2)
    (fun j hj ↦ D.ncoeff_field_derivationState_derivationState_of_two_le E (by omega))]
  simp [Finset.sum_range_succ, sub_eq_add_neg, -zsmul_eq_mul]

/-! ### Products with one-forms -/

local notation "𝓛[" D "]" =>
  Derivation.kaehlerLieDeriv D (Derivation.D_apply_algebraMap_eq_zero D)

private theorem ncoeff_field_derivationState_mul (D : 𝒟) (p : MvPolynomial ι R) {v w : F} {m : ℤ}
    (hv : ∀ (i : ι) (n : ℕ), pderiv (i, Sum.inl n) v = 0)
    (hw : ∀ (i : ι) (n : ℕ), pderiv (i, Sum.inl n) w = 0)
    (h : ((Y (derivationState D))[[m]]) v = w) :
    ((Y (derivationState D))[[m]]) (γ p * v) = γ p * w + ((Y (γ (D p)))[[m - 1]]) v := by
  have hc := LinearMap.congr_fun (FormalVertexAxioms.lie_ncoeff_field_eq_sum
    (formalVertexAxioms (ι := ι) (R := R)) (derivationState D) (γ p) m (-1) (N := 1)
    (fun j hj ↦ D.ncoeff_field_derivationState_rename_of_pos p (by omega))) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h,
    ncoeff_neg_one_field_rename_inr_zero p hv, ncoeff_neg_one_field_rename_inr_zero p hw,
    sub_eq_iff_eq_add] at hc
  simpa [add_comm, sub_eq_add_neg] using hc

private theorem modes_on_oneForms (D : 𝒟) (ω : Ω[MvPolynomial ι R⁄R]) :
    (∀ m : ℤ, 2 ≤ m → ((Y (derivationState D))[[m]]) (oneFormState ω) = 0) ∧
    ((Y (derivationState D))[[0]]) (oneFormState ω) = oneFormState (𝓛[D] ω) ∧
    ((Y (derivationState D))[[1]]) (oneFormState ω) = γ (D.liftKaehlerDifferential ω) := by
  induction ω using KaehlerDifferential.inductionOn with
  | D p =>
    have h (m : ℤ) := (formalVertexAxioms (R := R) (ι := ι)).ncoeff_field_apply_translation
      (derivationState D) (γ p) m
    simp only [formalVertexAxioms_translation, Derivation.coeFn_coe, ← oneFormState_D] at h
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · rw [h, D.ncoeff_field_derivationState_rename_of_pos p (by omega),
        D.ncoeff_field_derivationState_rename_of_pos p (by omega), map_zero, smul_zero, add_zero]
    · rw [h, D.ncoeff_zero_field_derivationState_rename, zero_smul, add_zero,
        Derivation.kaehlerLieDeriv_D, oneFormState_D]
    · rw [h, D.ncoeff_field_derivationState_rename_of_pos p one_pos, map_zero, zero_add, one_smul,
        sub_self, D.ncoeff_zero_field_derivationState_rename,
        Derivation.liftKaehlerDifferential_comp_D]
  | smul p ω ih =>
    obtain ⟨h2, h0, h1⟩ := ih
    refine ⟨fun m hm ↦ ?_, ?_, ?_⟩
    · rw [oneFormState_smul, ncoeff_field_derivationState_mul D p (pderiv_inl_oneFormState ω)
        (fun _ _ ↦ map_zero _) (h2 m hm), mul_zero, zero_add,
        ncoeff_field_rename_inr_zero_of_nonneg _ (pderiv_inl_oneFormState ω) (by omega)]
    · rw [oneFormState_smul, ncoeff_field_derivationState_mul D p (pderiv_inl_oneFormState ω)
        (pderiv_inl_oneFormState _) h0, zero_sub,
        ncoeff_neg_one_field_rename_inr_zero _ (pderiv_inl_oneFormState ω),
        Derivation.kaehlerLieDeriv_smul, map_add, oneFormState_smul, oneFormState_smul, add_comm]
    · rw [oneFormState_smul, ncoeff_field_derivationState_mul D p (pderiv_inl_oneFormState ω)
        (pderiv_inl_rename_inr_zero · _) h1, sub_self,
        ncoeff_field_rename_inr_zero_of_nonneg _ (pderiv_inl_oneFormState ω) le_rfl]
      simp
  | add ω η hω hη =>
    simp only [map_add, hω.2.1, hω.2.2, hη.2.1, hη.2.2, and_self, and_true]
    exact fun m hm ↦ by rw [hω.1 m hm, hη.1 m hm, add_zero]

/-- The zero mode of a lifted derivation acts on one-forms by the Lie derivative. -/
@[simp]
theorem _root_.Derivation.ncoeff_zero_field_derivationState_oneFormState (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) :
    ((Y (derivationState D))[[0]]) (oneFormState ω) = oneFormState (𝓛[D] ω) :=
  (modes_on_oneForms D ω).2.1

/-- The double pole of a lifted derivation with a one-form is their contraction. -/
@[simp]
theorem _root_.Derivation.ncoeff_one_field_derivationState_oneFormState (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) :
    ((Y (derivationState D))[[1]]) (oneFormState ω) = γ (D.liftKaehlerDifferential ω) :=
  (modes_on_oneForms D ω).2.2

/-- The order of the pole between a lifted derivation and a one-form is at most two. -/
@[simp]
theorem _root_.Derivation.ncoeff_field_derivationState_oneFormState_of_two_le (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) {m : ℤ} (hm : 2 ≤ m) :
    ((Y (derivationState D))[[m]]) (oneFormState ω) = 0 :=
  (modes_on_oneForms D ω).1 m hm

/-- Skew symmetry for a one-form and a lifted derivation, whose products of order at least two
vanish. -/
private theorem ncoeff_oneFormState_derivationState (D : 𝒟) (ω : Ω[MvPolynomial ι R⁄R])
    (n : ℤ) (M : ℕ) (hM : 2 ≤ n + M) :
    ((Y (oneFormState ω))[[n]]) (derivationState D) = ∑ s ∈ Finset.range M,
      (n + s + 1).negOnePow •
        ((Y (((Y (derivationState D))[[n + s]]) (oneFormState ω)))[[-s - 1]]) 1 := by
  rw [← formalVertexAxioms_vacuum]
  exact FormalVertexAxioms.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum _ _ _ _ _
    fun k hk ↦ D.ncoeff_field_derivationState_oneFormState_of_two_le ω (by omega)

/-- The simple pole of a one-form with a lifted derivation. -/
@[simp]
theorem _root_.Derivation.ncoeff_zero_field_oneFormState_derivationState (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) :
    ((Y (oneFormState ω))[[0]]) (derivationState D) =
      oneFormState (KaehlerDifferential.D R _ (D.liftKaehlerDifferential ω) - 𝓛[D] ω) := by
  have hT := (formalVertexAxioms (R := R) (ι := ι)).translation_apply
    (γ (D.liftKaehlerDifferential ω))
  have h1 := (formalVertexAxioms (R := R) (ι := ι)).ncoeff_neg_one_field_apply_vacuum
    (oneFormState (𝓛[D] ω))
  rw [formalVertexAxioms_translation, Derivation.coeFn_coe, ← oneFormState_D] at hT
  rw [formalVertexAxioms_vacuum] at hT h1
  rw [ncoeff_oneFormState_derivationState D ω 0 2 le_rfl]
  simp [Finset.sum_range_succ, ← hT, h1, Int.negOnePow_even 2 even_two, sub_eq_neg_add]

/-- The double pole of a one-form with a lifted derivation is their contraction. -/
@[simp]
theorem _root_.Derivation.ncoeff_one_field_oneFormState_derivationState (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) :
    ((Y (oneFormState ω))[[1]]) (derivationState D) = γ (D.liftKaehlerDifferential ω) := by
  have h1 := (formalVertexAxioms (R := R) (ι := ι)).ncoeff_neg_one_field_apply_vacuum
    (γ (D.liftKaehlerDifferential ω))
  rw [formalVertexAxioms_vacuum] at h1
  rw [ncoeff_oneFormState_derivationState D ω 1 1 (by norm_num)]
  simp [h1, Int.negOnePow_even 2 even_two]

/-- The order of the pole between a one-form and a lifted derivation is at most two. -/
@[simp]
theorem _root_.Derivation.ncoeff_field_oneFormState_derivationState_of_two_le (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) {m : ℤ} (hm : 2 ≤ m) :
    ((Y (oneFormState ω))[[m]]) (derivationState D) = 0 := by
  rw [ncoeff_oneFormState_derivationState D ω m 0 (by simpa using hm), Finset.sum_range_zero]

/-! ### Vector fields corrected by one-forms -/

/-- The simple pole of two polynomial vector fields corrected by one-forms: the lift of their
bracket, corrected by the one-form `L_D η - L_E ω + d (ι_E ω)`, minus the one-form of the double
contraction. -/
theorem _root_.Derivation.ncoeff_zero_field_derivationState_add_oneFormState (D E : 𝒟)
    (ω η : Ω[MvPolynomial ι R⁄R]) :
    ((Y (derivationState D + oneFormState ω))[[0]]) (derivationState E + oneFormState η) =
      derivationState ⁅D, E⁆ + oneFormState (𝓛[D] η - 𝓛[E] ω +
        KaehlerDifferential.D R _ (E.liftKaehlerDifferential ω) - D.doubleContractionForm E) := by
  simp only [map_add, map_sub, Pi.add_apply, LinearMap.add_apply,
    D.ncoeff_zero_field_derivationState_derivationState,
    D.ncoeff_zero_field_derivationState_oneFormState,
    E.ncoeff_zero_field_oneFormState_derivationState,
    ncoeff_field_oneFormState_of_nonneg ω (pderiv_inl_oneFormState η) le_rfl]
  abel

/-- The double pole of two polynomial vector fields corrected by one-forms. -/
theorem _root_.Derivation.ncoeff_one_field_derivationState_add_oneFormState (D E : 𝒟)
    (ω η : Ω[MvPolynomial ι R⁄R]) :
    ((Y (derivationState D + oneFormState ω))[[1]]) (derivationState E + oneFormState η) =
      γ (D.liftKaehlerDifferential η + E.liftKaehlerDifferential ω - D.doubleContraction E) := by
  simp only [map_add, map_sub, Pi.add_apply, LinearMap.add_apply,
    D.ncoeff_one_field_derivationState_derivationState,
    D.ncoeff_one_field_derivationState_oneFormState,
    E.ncoeff_one_field_oneFormState_derivationState,
    ncoeff_field_oneFormState_of_nonneg ω (pderiv_inl_oneFormState η) zero_le_one]
  abel

/-- The order of the pole between two corrected vector fields is at most two. -/
theorem _root_.Derivation.ncoeff_field_derivationState_add_oneFormState_of_two_le (D E : 𝒟)
    (ω η : Ω[MvPolynomial ι R⁄R]) {m : ℤ} (hm : 2 ≤ m) :
    ((Y (derivationState D + oneFormState ω))[[m]]) (derivationState E + oneFormState η) = 0 := by
  simp only [map_add, Pi.add_apply, LinearMap.add_apply,
    D.ncoeff_field_derivationState_derivationState_of_two_le E hm,
    D.ncoeff_field_derivationState_oneFormState_of_two_le η hm,
    E.ncoeff_field_oneFormState_derivationState_of_two_le ω hm,
    ncoeff_field_oneFormState_of_nonneg ω (pderiv_inl_oneFormState η) (by omega : 0 ≤ m),
    add_zero]

/-- The zero mode of a corrected vector field acts on functions by the derivation, whatever the
correction is. -/
theorem _root_.Derivation.ncoeff_zero_field_derivationState_add_oneFormState_rename (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) (p : MvPolynomial ι R) :
    ((Y (derivationState D + oneFormState ω))[[0]]) (γ p) = γ (D p) := by
  simp [ncoeff_field_oneFormState_of_nonneg ω (pderiv_inl_rename_inr_zero · p) le_rfl]

/-- A corrected vector field has at most a simple pole with a function. -/
theorem _root_.Derivation.ncoeff_field_derivationState_add_oneFormState_rename_of_pos (D : 𝒟)
    (ω : Ω[MvPolynomial ι R⁄R]) (p : MvPolynomial ι R) {n : ℤ} (hn : 0 < n) :
    ((Y (derivationState D + oneFormState ω))[[n]]) (γ p) = 0 := by
  simp [ncoeff_field_oneFormState_of_nonneg ω (pderiv_inl_rename_inr_zero · p) hn.le,
    D.ncoeff_field_derivationState_rename_of_pos p hn]

end Finite

end TauCeti.BetaGamma
