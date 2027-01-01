/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.Algebra.HopfAlgebra.Milnor.OddPrime.Coalgebra
public import TauCeti.Algebra.HopfAlgebra.Milnor.ReducedPower

/-!
# Milnor's primitives in the dual of the odd-primary Milnor Hopf algebra

Let `C = Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]` be the odd-primary Milnor Hopf algebra over a commutative ring
`R` of exponential characteristic `p`. The linear dual of `C` is an algebra under convolution. It
contains

* the functionals `Qₖ` dual to `τₖ` with respect to the monomial basis;
* the dual of `R[ξ₁, ξ₂, …]`, and in particular the reduced powers `P^i`, which are dual to
  `ξ₁ ^ i`.

This file proves Milnor's relations `Qₖ² = 0`, `Qₖ Qₗ + Qₗ Qₖ = 0` and
`P^i Qₖ = Qₖ P^i + Qₖ₊₁ P^(i - p^k)`, where the last term is absent for `i < p ^ k`. In particular
`Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`.

The proofs compute the operators on `C` by which the `Qₖ` multiply functionals. Left multiplication
by `Qₖ` is dual to the contraction `∂/∂τₖ`, which is an antiderivation, so the relations between the
`Qₖ` are those between contractions of an exterior algebra. For the right multiplication,
`(φ Qₖ)(τₙ x) = φ(ξₙ₋ₖ ^ p ^ k x)` if `φ` comes from the dual of `R[ξ₁, ξ₂, …]`.

## Main definitions

* `TauCeti.OddPrimeMilnorHopfAlgebra.contraction`: the contraction `∂/∂τₖ`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.primitive`: the functionals `Qₖ`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.ofMilnorDual`: the homomorphism from the dual of
  `R[ξ₁, ξ₂, …]`.

## Main results

* `TauCeti.OddPrimeMilnorHopfAlgebra.primitive_basis`: `Qₖ` is dual to `τₖ`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.primitive_mul_self`,
  `TauCeti.OddPrimeMilnorHopfAlgebra.primitive_add_mul_swap`: the `Qₖ` square to zero and
  anticommute.
* `TauCeti.OddPrimeMilnorHopfAlgebra.ofMilnorDual_reducedPower_mul_primitive`: the relation
  `P^i Qₖ = Qₖ P^i + Qₖ₊₁ P^(i - p^k)`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.primitive_succ`: `Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §6.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

namespace OddPrimeMilnorHopfAlgebra

open MilnorHopfAlgebra (xi)

universe u
variable {R : Type u} [CommRing R] {p : ℕ}

variable (R p) in
/-- The contraction `∂/∂τₖ`: the antiderivation which annihilates `R[ξ₁, ξ₂, …]` and all `τₙ` except
`τₖ`, which it sends to `1`. -/
noncomputable def contraction (k : ℕ) :
    OddPrimeMilnorHopfAlgebra R p →ₗ[R] OddPrimeMilnorHopfAlgebra R p :=
  (tensorEquiv R p).symm.toLinearMap ∘ₗ
    (CliffordAlgebra.contractLeft (Finsupp.basisSingleOne.coord k)).rTensor _ ∘ₗ
      (tensorEquiv R p).toLinearMap

/-- The contraction `∂/∂τₖ` is the contraction of the exterior factor. -/
theorem contraction_ofExterior_mul_ofMilnor (k : ℕ) (y : ExteriorAlgebra R (ℕ →₀ R))
    (s : MilnorHopfAlgebra R p) :
    contraction R p k (ofExterior R p y * ofMilnor R p s) =
      ofExterior R p (CliffordAlgebra.contractLeft (Finsupp.basisSingleOne.coord k) y) *
        ofMilnor R p s := by
  simp only [contraction, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    ← tensorEquiv_symm_tmul, AlgEquiv.apply_symm_apply, LinearMap.rTensor_tmul]

@[simp]
theorem contraction_ofMilnor (k : ℕ) (s : MilnorHopfAlgebra R p) :
    contraction R p k (ofMilnor R p s) = 0 := by
  simpa using contraction_ofExterior_mul_ofMilnor k 1 s

@[simp]
theorem contraction_one (k : ℕ) : contraction R p k 1 = 0 := by
  rw [← map_one (ofMilnor R p), contraction_ofMilnor]

/-- The antiderivation rule for `∂/∂τₖ` on a product `τₙ x`: its value is `x - τₙ ∂x/∂τₖ` if
`n = k`, and `-τₙ ∂x/∂τₖ` otherwise. -/
theorem contraction_tau_mul (k n : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    contraction R p k (tau n * x) = (if n = k then x else 0) - tau n * contraction R p k x := by
  induction x using inductionOn_tmul with
  | add x y hx hy =>
    simp only [map_add, mul_add, hx, hy]
    split_ifs <;> abel
  | tmul y s =>
    rw [← mul_assoc, ← ofExterior_ι_single, ← map_mul, contraction_ofExterior_mul_ofMilnor,
      contraction_ofExterior_mul_ofMilnor, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul]
    obtain rfl | h := eq_or_ne n k <;> simp [*, sub_mul, mul_assoc]

@[simp]
theorem contraction_tau (k n : ℕ) :
    contraction R p k (tau n) = if n = k then 1 else 0 := by
  rw [← mul_one (tau n), contraction_tau_mul, contraction_one, mul_zero, sub_zero]

/-- The contraction `∂/∂τₖ` is linear over `R[ξ₁, ξ₂, …]`. -/
theorem contraction_ofMilnor_mul (k : ℕ) (s : MilnorHopfAlgebra R p)
    (x : OddPrimeMilnorHopfAlgebra R p) :
    contraction R p k (ofMilnor R p s * x) = ofMilnor R p s * contraction R p k x := by
  induction x using inductionOn_tmul with
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul y t =>
    rw [(commute_ofMilnor s _).left_comm, ← map_mul, contraction_ofExterior_mul_ofMilnor,
      contraction_ofExterior_mul_ofMilnor, (commute_ofMilnor s _).left_comm, ← map_mul]

/-- The contraction `∂/∂τₖ` squares to zero. -/
theorem contraction_contraction (k : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    contraction R p k (contraction R p k x) = 0 := by
  induction x using inductionOn_tmul with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul y s =>
    rw [contraction_ofExterior_mul_ofMilnor, contraction_ofExterior_mul_ofMilnor,
      CliffordAlgebra.contractLeft_contractLeft, map_zero, zero_mul]

/-- The contractions `∂/∂τₖ` anticommute. -/
theorem contraction_add_swap (k l : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    contraction R p k (contraction R p l x) + contraction R p l (contraction R p k x) = 0 := by
  induction x using inductionOn_tmul with
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy, add_zero]
  | tmul y s =>
    simp only [contraction_ofExterior_mul_ofMilnor]
    rw [CliffordAlgebra.contractLeft_comm, map_neg, neg_mul, neg_add_cancel]

variable [ExpChar R p]

variable (R p) in
/-- **Milnor's primitive element `Qₖ`** in the dual of the Milnor Hopf algebra: the functional dual
to `τₖ` with respect to the monomial basis
(`TauCeti.OddPrimeMilnorHopfAlgebra.primitive_basis`). -/
noncomputable def primitive (k : ℕ) : ConvolutionDual R (OddPrimeMilnorHopfAlgebra R p) :=
  .toConv (Coalgebra.counit ∘ₗ contraction R p k)

/-- The functional `Qₖ` is the contraction `∂/∂τₖ` followed by the counit. -/
theorem primitive_apply (k : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    (primitive R p k).ofConv x = Coalgebra.counit (R := R) (contraction R p k x) := (rfl)

@[simp]
theorem primitive_ofMilnor (k : ℕ) (s : MilnorHopfAlgebra R p) :
    (primitive R p k).ofConv (ofMilnor R p s) = 0 := by
  simp [primitive_apply]

@[simp]
theorem primitive_one (k : ℕ) : (primitive R p k).ofConv 1 = 0 := by
  rw [primitive_apply, contraction_one, map_zero]

@[simp]
theorem primitive_tau_mul (k n : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    (primitive R p k).ofConv (tau n * x) = if n = k then Coalgebra.counit (R := R) x else 0 := by
  rw [primitive_apply, contraction_tau_mul, map_sub, counit_mul, counit_tau, zero_mul, sub_zero,
    apply_ite (Coalgebra.counit (R := R)), map_zero]

@[simp]
theorem primitive_tau (k n : ℕ) :
    (primitive R p k).ofConv (tau n) = if n = k then 1 else 0 := by
  simpa using primitive_tau_mul (R := R) (p := p) k n 1

/-- The functional `Qₖ` is odd. -/
private theorem primitive_koszulTwistAlgEquiv (k : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    (primitive R p k).ofConv (InternalGrading.koszulTwistAlgEquiv (grading R p) 1 x) =
      -(primitive R p k).ofConv x := by
  induction x using induction with
  | ofMilnor t => simp
  | tau_mul n x _ =>
    rw [map_mul, InternalGrading.koszulTwistAlgEquiv_apply, koszulTwist_tau, Int.negOnePow_one,
      Units.neg_smul, one_smul, neg_mul, map_neg, primitive_tau_mul, primitive_tau_mul,
      counit_eq_counit_toMilnor, InternalGrading.koszulTwistAlgEquiv_apply, toMilnor_koszulTwist,
      ← counit_eq_counit_toMilnor]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

/-- The functional `x ↦ Qₖ(τₙ x)` is the unit of the convolution product for `n = k`, and zero
otherwise. -/
private theorem toConv_primitive_comp_mulLeft_tau (k n : ℕ) : WithConv.toConv
    ((primitive R p k).ofConv ∘ₗ LinearMap.mulLeft R (tau n)) = if n = k then 1 else 0 := by
  refine WithConv.ext (LinearMap.ext fun y ↦ ?_)
  split_ifs with h <;> simp [h, LinearMap.ofConv_one_eq_counit]

/-- Left multiplication by `Qₖ` is dual to the contraction `∂/∂τₖ`. -/
theorem primitive_mul_apply (k : ℕ) (φ : ConvolutionDual R (OddPrimeMilnorHopfAlgebra R p))
    (x : OddPrimeMilnorHopfAlgebra R p) :
    (primitive R p k * φ).ofConv x = φ.ofConv (contraction R p k x) := by
  induction x using induction generalizing φ with
  | ofMilnor s =>
    have h : (primitive R p k).ofConv ∘ₗ (ofMilnor R p).toLinearMap = 0 := by ext; simp
    rw [convMul_ofMilnor, h, WithConv.toConv_zero, zero_mul, contraction_ofMilnor, map_zero,
      WithConv.ofConv_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tau_mul n x hx =>
    have h (q : ℕ × ℕ) : WithConv.toConv ((primitive R p k).ofConv ∘ₗ
        LinearMap.mulLeft R (ofMilnor R p (xi q.1 ^ p ^ q.2)) ∘ₗ
          (InternalGrading.koszulTwistAlgEquiv (grading R p) 1).toLinearMap) =
        if q.1 = 0 then (-1 : R) • primitive R p k else 0 := by
      refine WithConv.ext (LinearMap.ext fun y ↦ ?_)
      rw [WithConv.ofConv_toConv, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply, primitive_apply,
        contraction_ofMilnor_mul, counit_mul, counit_ofMilnor, ← primitive_apply,
        primitive_koszulTwistAlgEquiv, MilnorHopfAlgebra.counit_xi_pow]
      split_ifs <;> simp
    rw [convMul_tau_mul, toConv_primitive_comp_mulLeft_tau, sum_congr rfl fun q _ ↦ by rw [h q],
      sum_eq_single_of_mem (0, n) (by simp) fun q hq hne ↦ ?_, ite_eq_left rfl, smul_mul_assoc,
      WithConv.ofConv_smul, LinearMap.smul_apply, hx, contraction_tau_mul, map_sub,
      sub_eq_add_neg, neg_one_smul]
    · split_ifs <;> simp
    · rw [ite_eq_right fun h ↦ hne (Prod.ext h (by simpa [h] using mem_antidiagonal.mp hq)),
        zero_mul, WithConv.ofConv_zero, LinearMap.zero_apply]

/-- The elements `Qₖ` square to zero. -/
@[simp]
theorem primitive_mul_self (k : ℕ) : primitive R p k * primitive R p k = 0 := by
  refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
  rw [primitive_mul_apply, primitive_apply, contraction_contraction, map_zero,
    WithConv.ofConv_zero, LinearMap.zero_apply]

/-- The elements `Qₖ` anticommute. -/
theorem primitive_add_mul_swap (k l : ℕ) :
    primitive R p k * primitive R p l + primitive R p l * primitive R p k = 0 := by
  refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
  simp only [WithConv.ofConv_add, LinearMap.add_apply]
  rw [primitive_mul_apply, primitive_mul_apply, primitive_apply, primitive_apply, ← map_add,
    contraction_add_swap, map_zero, WithConv.ofConv_zero, LinearMap.zero_apply]

variable (R p) in
/-- The homomorphism from the dual of `R[ξ₁, ξ₂, …]` to the dual of the odd-primary Milnor Hopf
algebra, given by the projection which annihilates the `τₙ`. -/
noncomputable def ofMilnorDual : ConvolutionDual R (MilnorHopfAlgebra R p) →ₐ[R]
    ConvolutionDual R (OddPrimeMilnorHopfAlgebra R p) :=
  (toMilnorCoalgHom R p).convPrecomp

@[simp]
theorem ofMilnorDual_apply (φ : ConvolutionDual R (MilnorHopfAlgebra R p))
    (x : OddPrimeMilnorHopfAlgebra R p) :
    (ofMilnorDual R p φ).ofConv x = φ.ofConv (toMilnor R p x) := by
  simp [ofMilnorDual]

/-- The products `φ Qₖ`, for `φ` in the dual of `R[ξ₁, ξ₂, …]`, vanish on `R[ξ₁, ξ₂, …]`. -/
theorem ofMilnorDual_mul_primitive_ofMilnor (φ : ConvolutionDual R (MilnorHopfAlgebra R p)) (k : ℕ)
    (s : MilnorHopfAlgebra R p) :
    (ofMilnorDual R p φ * primitive R p k).ofConv (ofMilnor R p s) = 0 := by
  have h : (primitive R p k).ofConv ∘ₗ (ofMilnor R p).toLinearMap = 0 := by ext; simp
  rw [convMul_ofMilnor, h, WithConv.toConv_zero, mul_zero, WithConv.ofConv_zero,
    LinearMap.zero_apply]

/-- The products `φ Qₖ`, for `φ` in the dual of `R[ξ₁, ξ₂, …]`, take the value `φ(ξₙ₋ₖ ^ p ^ k x)`
at `τₙ x`, or zero if `n < k`. -/
theorem ofMilnorDual_mul_primitive_tau_mul (φ : ConvolutionDual R (MilnorHopfAlgebra R p))
    (k n : ℕ) (x : OddPrimeMilnorHopfAlgebra R p) :
    (ofMilnorDual R p φ * primitive R p k).ofConv (tau n * x) =
      if k ≤ n then φ.ofConv (xi (n - k) ^ p ^ k * toMilnor R p x) else 0 := by
  have h : (ofMilnorDual R p φ).ofConv ∘ₗ LinearMap.mulLeft R (tau n) = 0 := by ext; simp
  rw [convMul_tau_mul, h, WithConv.toConv_zero, zero_mul, WithConv.ofConv_zero,
    LinearMap.zero_apply, zero_add,
    sum_congr rfl fun q _ ↦ by rw [toConv_primitive_comp_mulLeft_tau]]
  split_ifs with hk
  · rw [sum_eq_single_of_mem (n - k, k) (by simp [hk]) fun q hq hne ↦ ?_]
    · simp
    · rw [ite_eq_right fun h ↦ hne (Prod.ext (by have := mem_antidiagonal.1 hq; simp; lia) h),
        mul_zero, WithConv.ofConv_zero, LinearMap.zero_apply]
  · refine sum_eq_zero fun q hq ↦ ?_
    rw [ite_eq_right (by have := mem_antidiagonal.1 hq; lia), mul_zero, WithConv.ofConv_zero,
      LinearMap.zero_apply]

/-- **Milnor's relation** `P^i Qₖ = Qₖ P^i + Qₖ₊₁ P^(i - p^k)`, where the last term is absent for
`i < p ^ k`. -/
theorem ofMilnorDual_reducedPower_mul_primitive (i k : ℕ) :
    ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p i) * primitive R p k =
      primitive R p k * ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p i) +
        if p ^ k ≤ i then primitive R p (k + 1) *
          ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p (i - p ^ k)) else 0 := by
  have hadd (x : OddPrimeMilnorHopfAlgebra R p) :
      (if p ^ k ≤ i then primitive R p (k + 1) *
          ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p (i - p ^ k)) else 0).ofConv x =
      if p ^ k ≤ i then (MilnorHopfAlgebra.reducedPower R p (i - p ^ k)).ofConv
        (toMilnor R p (contraction R p (k + 1) x)) else 0 := by
    split_ifs
    · rw [primitive_mul_apply, ofMilnorDual_apply]
    · rw [WithConv.ofConv_zero, LinearMap.zero_apply]
  refine WithConv.ext (LinearMap.ext fun x ↦ ?_)
  rw [WithConv.ofConv_add, LinearMap.add_apply, hadd, primitive_mul_apply, ofMilnorDual_apply]
  induction x using induction with
  | ofMilnor s => rw [ofMilnorDual_mul_primitive_ofMilnor]; simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    split_ifs <;> abel
  | tau_mul n x _ =>
    rw [ofMilnorDual_mul_primitive_tau_mul, contraction_tau_mul, contraction_tau_mul]
    obtain hn | rfl | rfl | hn : n < k ∨ n = k ∨ n = k + 1 ∨ k + 1 < n := by lia
    · simp [hn.not_ge, hn.ne, (hn.trans k.lt_succ_self).ne]
    · simp
    · simp [MilnorHopfAlgebra.ofConv_reducedPower_xi_one_pow_mul]
    · have hp : p ^ k ≠ 0 := (pow_pos (expChar_pos R p) k).ne'
      rw [← Nat.succ_pred_eq_of_ne_zero hp, pow_succ', mul_assoc,
        MilnorHopfAlgebra.ofConv_reducedPower_xi_mul (by lia)]
      simp [hn.ne', show n ≠ k by lia]

/-- **Milnor's recursion** `Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`. -/
theorem primitive_succ (k : ℕ) : primitive R p (k + 1) =
    ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p (p ^ k)) * primitive R p k -
      primitive R p k * ofMilnorDual R p (MilnorHopfAlgebra.reducedPower R p (p ^ k)) := by
  simp [ofMilnorDual_reducedPower_mul_primitive, MilnorHopfAlgebra.reducedPower_zero]

/-- The functional `Qₖ` is dual to `τₖ` with respect to the monomial basis. -/
theorem primitive_basis (k : ℕ) (a : Finset ℕ × (ℕ →₀ ℕ)) :
    (primitive R p k).ofConv (basis R p a) = if a = ({k}, 0) then 1 else 0 := by
  obtain ⟨t, c⟩ := a
  have ht : t.sort.toFinset = t := sort_toFinset t _
  rw [basis_apply]
  cases hl : t.sort with
  | nil =>
    rw [hl, List.toFinset_nil] at ht
    simp [← ht, eq_comm (a := (∅ : Finset ℕ))]
  | cons m l =>
    rw [List.map_cons, List.prod_cons, mul_assoc, primitive_tau_mul]
    rw [hl] at ht
    cases l with
    | nil =>
      obtain rfl : {m} = t := by simpa using ht
      have h := counit_basis (R := R) (p := p) (∅, c)
      simp only [basis_apply, sort_empty, List.map_nil, List.prod_nil] at h
      simp only [List.map_nil, List.prod_nil, h]
      split_ifs <;> simp_all
    | cons m' l =>
      rw [List.map_cons, List.prod_cons, mul_assoc, counit_mul, counit_tau, zero_mul, ite_self,
        ite_eq_right]
      rintro ⟨rfl, -⟩
      simp at hl

end OddPrimeMilnorHopfAlgebra

end TauCeti
