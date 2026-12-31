/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.BetaGamma.Basic
public import TauCeti.RingTheory.Kaehler.MvPolynomial
import TauCeti.Algebra.Vertex.Borcherds.Basic
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.RingTheory.Kaehler.Basic

/-!
# One-forms in the beta-gamma system

In the beta-gamma system, a polynomial `p` in the coordinates `x_i` is the state `p(γ₀)`. A one-form
`ω = ∑ p_i dx_i` on the affine space is the state `∑ p_i(γ₀) γ_{i,-1}`
(`TauCeti.BetaGamma.oneFormState`), so that `d p` is the translation of `p`
(`TauCeti.BetaGamma.oneFormState_D`). One-forms have no singular products with functions and with
one another, or with any state not involving the beta variables, and a function `p` and a function
`q` have the product `p₍₋₂₎ q = q dp`.

## Main definitions

* `TauCeti.BetaGamma.oneFormState`: the state of a one-form.

## Main results

* `TauCeti.BetaGamma.oneFormState_injective`: a one-form is determined by its state.
* `TauCeti.BetaGamma.ncoeff_field_oneFormState_of_nonneg`: the nonnegative products of a one-form
  with states not involving the beta variables vanish.
* `TauCeti.BetaGamma.ncoeff_neg_two_field_rename_inr_zero`: the product `p₍₋₂₎ q = q dp`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.4.1, for the Fock module of the Weyl algebra, and §5.5.2, for the products of vector fields in
  which these one-forms appear.
-/

public section

noncomputable section

open scoped VertexOperator
open MvPolynomial VertexOperator

namespace TauCeti.BetaGamma

variable {ι R : Type*}

local notation "O" => MvPolynomial ι R
local notation "F" => MvPolynomial (ι × (ℕ ⊕ ℕ)) R
local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
local notation "Y" => FormalVertexAxioms.field (formalVertexAxioms (ι := ι) (R := R))
local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)
local notation "d" => KaehlerDifferential.D R (MvPolynomial ι R)

variable [CommRing R]

section States

/-- The state `∑ p_i(γ₀) γ_{i,-1}` of the one-form `∑ p_i dx_i`. -/
def oneFormState : Ω[O⁄R] →ₗ[R] F :=
  Finsupp.lsum R (fun i : ι ↦ LinearMap.mulRight R (X (i, Sum.inr 1)) ∘ₗ (γ).toLinearMap) ∘ₗ
    (KaehlerDifferential.mvPolynomialBasis R ι).repr.toLinearMap.restrictScalars R

/-- Multiplying a one-form by a function multiplies the states. -/
@[simp]
theorem oneFormState_smul (p : O) (ω : Ω[O⁄R]) :
    oneFormState (p • ω) = γ p * oneFormState ω := by
  simp only [oneFormState, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, map_smul]
  induction (KaehlerDifferential.mvPolynomialBasis R ι).repr ω using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, mul_add]
  | single i q => simp [Finsupp.smul_single, mul_assoc]

/-- The state of an exact one-form `d p` is the translation of the state of `p`. -/
@[simp]
theorem oneFormState_D (p : O) : oneFormState (d p) = translation (γ p) := by
  have h : ((oneFormState (R := R) (ι := ι)) ∘ₗ (d).toLinearMap) =
      translation.toLinearMap ∘ₗ (γ).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    induction p using MvPolynomial.induction_on with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe, AlgHom.toLinearMap_apply] at hp ⊢
      have hX : oneFormState (d (X i)) = X (i, Sum.inr 1) := by
        rw [← KaehlerDifferential.mvPolynomialBasis_apply]
        simp [oneFormState]
      rw [Derivation.leibniz, map_add, oneFormState_smul, oneFormState_smul, hp, hX, map_mul,
        Derivation.leibniz]
      simp [translation_X]
  exact LinearMap.congr_fun h p

/-- The coordinates of a one-form are the derivatives of its state in the gamma variables of level
one. -/
theorem pderiv_inr_one_oneFormState (ω : Ω[O⁄R]) (i : ι) :
    pderiv (i, Sum.inr 1) (oneFormState ω) =
      γ ((KaehlerDifferential.mvPolynomialBasis R ι).repr ω i) := by
  classical
  simp only [oneFormState, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  induction (KaehlerDifferential.mvPolynomialBasis R ι).repr ω using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_apply, map_add]
  | single j q =>
    by_cases h : i = j <;> simp [pderiv_X, h, Ne.symm]

/-- The state of a one-form does not involve the beta variables. -/
@[simp]
theorem pderiv_inl_oneFormState (ω : Ω[O⁄R]) (i : ι) (n : ℕ) :
    pderiv (i, Sum.inl n) (oneFormState ω) = 0 := by
  simp only [oneFormState, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap]
  induction (KaehlerDifferential.mvPolynomialBasis R ι).repr ω using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single j q => simp

/-- A one-form is determined by its state. -/
theorem oneFormState_injective : Function.Injective (oneFormState (R := R) (ι := ι)) := by
  intro ω η h
  apply (KaehlerDifferential.mvPolynomialBasis R ι).repr.injective
  ext1 i
  apply rename_injective _ (show Function.Injective
    (fun j : ι ↦ ((j, Sum.inr 0) : ι × (ℕ ⊕ ℕ))) from fun _ _ e ↦ (Prod.mk.inj e).1)
  rw [← pderiv_inr_one_oneFormState, h, pderiv_inr_one_oneFormState]

end States

variable [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]

/-- One-forms have no singular products with states which do not involve the beta variables. -/
theorem ncoeff_field_oneFormState_of_nonneg (ω : Ω[O⁄R]) {v : F}
    (hv : ∀ (i : ι) (n : ℕ), pderiv (i, Sum.inl n) v = 0) {m : ℤ} (hm : 0 ≤ m) :
    ((Y (oneFormState ω))[[m]]) v = 0 := by
  induction ω using KaehlerDifferential.inductionOn generalizing m with
  | D p =>
    have h := (formalVertexAxioms (R := R) (ι := ι)).ncoeff_field_translation (γ p) m
    rw [formalVertexAxioms_translation, Derivation.coeFn_coe] at h
    rw [oneFormState_D, h, LinearMap.smul_apply]
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · rw [ncoeff_field_rename_inr_zero_of_nonneg p hv (by omega), smul_zero]
  | smul p ω ih =>
    rw [oneFormState_smul, ← ncoeff_neg_one_field_rename_inr_zero p (pderiv_inl_oneFormState ω),
      FormalVertexAxioms.ncoeff_field_ncoeff_apply_apply_eq_sum _ _ _ _ _ _ (K := 0)
        (fun j _ ↦ ncoeff_field_rename_inr_zero_of_nonneg p hv (by omega))
        (fun j _ ↦ ih (by omega))]
    simp
  | add ω η hω hη => simp [hω hm, hη hm]

/-- The `(-2)`-nd product of two functions `p` and `q` is the one-form `q dp`. -/
theorem ncoeff_neg_two_field_rename_inr_zero (p q : O) :
    ((Y (γ p))[[-2]]) (γ q) = oneFormState (q • d p) := by
  have h := FormalVertexAxioms.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum
    (formalVertexAxioms (R := R) (ι := ι)) (oneFormState (d p)) (γ q) (-1) 1
    (fun k hk ↦ ncoeff_field_rename_inr_zero_of_nonneg q (pderiv_inl_oneFormState _)
      (by simpa using hk))
  have h' := (formalVertexAxioms (R := R) (ι := ι)).ncoeff_field_translation (γ p) (-1)
  rw [formalVertexAxioms_translation, Derivation.coeFn_coe, ← oneFormState_D] at h'
  rw [h'] at h
  have h₀ := ncoeff_neg_one_field_rename_inr_zero q (pderiv_inl_oneFormState (d p))
  rw [← oneFormState_smul] at h₀
  rw [Finset.sum_range_one, Nat.cast_zero, add_zero, h₀, neg_zero, zero_sub,
    FormalVertexAxioms.ncoeff_neg_one_field_apply_vacuum] at h
  simpa using h

end TauCeti.BetaGamma
