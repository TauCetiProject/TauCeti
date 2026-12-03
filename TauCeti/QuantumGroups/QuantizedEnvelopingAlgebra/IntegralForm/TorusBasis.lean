/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finsupp.WellFounded

/-!
# The `A`-basis of the toral part of Lusztig's integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective `A`-algebra structure, and let `b` be a
`ℤ`-basis of `Y`. This file proves that the elements
`K_(Σ_{j ∈ S} b_j) ∏_j [K_(b_j); 0 choose n_j]`, for finite `S` and `n : κ →₀ ℕ`, form an `A`-basis
of the toral part `U_A⁰` of Lusztig's integral form, and that their preimages form an `A`-basis of
`integralToralSubalgebra K Y ⊆ K[Y]`. The spanning half is
`TauCeti.QuantizedEnvelopingAlgebra.integralFormTorus_toSubmodule`.

Linear independence over `K` is proved with the characters `e_(b_j) ↦ ±v^(k_j)` of `K[Y]`: on
`[e_(b_j); 0 choose n]` such a character takes the value `(±1)^n [k_j choose n]_v`, which vanishes
for `n > k_j` and is `±1` for `n = k_j`. Taking `k` minimal among the `n` of a relation leaves
a relation among the `e_(Σ_{j ∈ S} b_j)` with the same `n = k`, which the signs separate
(`eq_zero_of_sum_powerset_neg_one_pow_card_inter`). Over `A` the independence follows because
`A → K` is injective, and in `U` because `K[Y] → U`, `e_y ↦ K_y`, is injective
(`TauCeti.QuantizedEnvelopingAlgebra.torusAlgHom_injective`).

## Main definitions

* `TauCeti.integralToralBasis K b`: the `A`-basis of `integralToralSubalgebra K Y`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormTorusBasis D K b`: the `A`-basis of `U_A⁰`.

## Main results

* `TauCeti.linearIndependent_integralToralFamily`: the family is linearly independent over `K`
  when `v` is not a root of unity and `2 ≠ 0` in `K`.
* `TauCeti.QuantizedEnvelopingAlgebra.coe_integralFormTorusBasis`: the basis elements are the
  `K_(Σ_{j ∈ S} b_j) ∏_j [K_(b_j); 0 choose n_j]`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §2.3.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), Theorem 3.8.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

section Fourier

variable {K κ : Type*} [Field K] [DecidableEq κ]

/-- Sign characters separate subsets: if `Σ_{S ⊆ J} c_S (-1)^{|S ∩ Q|} = 0` for every `Q ⊆ J`
and `2 ≠ 0`, then every `c_S`, `S ⊆ J`, vanishes. -/
theorem eq_zero_of_sum_powerset_neg_one_pow_card_inter (h2 : (2 : K) ≠ 0) (J : Finset κ)
    (c : Finset κ → K)
    (h : ∀ Q ⊆ J, ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) = 0) : ∀ S ⊆ J, c S = 0 := by
  induction J using Finset.induction_on generalizing c with
  | empty =>
    intro S hS
    have := h ∅ (empty_subset _)
    rw [subset_empty.mp hS]
    simpa using this
  | insert a J ha ih =>
    have hnot {S : Finset κ} (hS : S ∈ J.powerset) : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    -- The sums over `Q` and over `insert a Q` are `E₀ + E₁` and `E₀ - E₁`.
    have hQ (Q : Finset κ) (hQ : Q ⊆ J) :
        ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) +
          ∑ S ∈ J.powerset, c (insert a S) * (-1) ^ #(S ∩ Q) = 0 := by
      have haQ : a ∉ Q := fun h => ha (hQ h)
      rw [← h Q (hQ.trans (subset_insert a J)), sum_powerset_insert ha]
      congr 1
      exact sum_congr rfl fun S _ => by rw [insert_inter_of_notMem haQ]
    have hQ' (Q : Finset κ) (hQ : Q ⊆ J) :
        ∑ S ∈ J.powerset, c S * (-1) ^ #(S ∩ Q) -
          ∑ S ∈ J.powerset, c (insert a S) * (-1) ^ #(S ∩ Q) = 0 := by
      have haQ : a ∉ Q := fun h => ha (hQ h)
      rw [← h (insert a Q) (insert_subset_insert a hQ), sum_powerset_insert ha, sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl fun S hS => by rw [inter_insert_of_notMem (hnot hS)]
      · refine sum_congr rfl fun S _ => ?_
        rw [← insert_inter_distrib, card_insert_of_notMem fun h => haQ (mem_inter.mp h).2,
          pow_succ]
        ring
    have h₀ : ∀ S ⊆ J, c S = 0 := ih c fun Q hQs => by
      have := congrArg₂ (· + ·) (hQ Q hQs) (hQ' Q hQs)
      simp only [add_add_sub_cancel, ← two_mul] at this
      rw [mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    have h₁ : ∀ S ⊆ J, c (insert a S) = 0 := ih (fun S => c (insert a S)) fun Q hQs => by
      have := congrArg₂ (· - ·) (hQ Q hQs) (hQ' Q hQs)
      simp only [add_sub_sub_cancel, ← two_mul] at this
      rw [sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_left h2
    intro S hS
    by_cases haS : a ∈ S
    · rw [← insert_erase haS]
      exact h₁ _ fun x hx => by
        have := hS (mem_of_mem_erase hx)
        exact (mem_insert.mp this).resolve_left (ne_of_mem_erase hx)
    · exact h₀ S fun x hx => (mem_insert.mp (hS hx)).resolve_left fun h => haS (h ▸ hx)

end Fourier

section Character

variable {K : Type*} [Field K] {Y : Type*} [AddCommGroup Y] {κ : Type*}

/-- The character `K[Y] → K` sending `e_(b_j)` to `t_j`, for a `ℤ`-basis `b` of `Y`. -/
noncomputable def basisCharacter (b : Module.Basis κ ℤ Y) (t : κ → Kˣ) :
    AddMonoidAlgebra K Y →ₐ[K] K :=
  AddMonoidAlgebra.lift K K Y <| (Units.coeHom K).comp
    { toFun := fun y => (b.repr (Multiplicative.toAdd y)).prod fun j c => t j ^ c
      map_one' := by simp
      map_mul' := fun y z => by
        simp only [toAdd_mul, map_add]
        exact Finsupp.prod_add_index' (by simp) fun _ _ _ => zpow_add _ _ _ }

theorem basisCharacter_single_basis (b : Module.Basis κ ℤ Y) (t : κ → Kˣ) (j : κ) :
    basisCharacter b t (AddMonoidAlgebra.single (b j) 1) = t j := by
  simp [basisCharacter]

theorem basisCharacter_groupAlgebraEval (b : Module.Basis κ ℤ Y) (t : κ → Kˣ) (j : κ)
    (p : K[T;T⁻¹]) : basisCharacter b t (groupAlgebraEval K (b j) p) = laurentEval (t j) p := by
  rw [← AlgHom.comp_apply, comp_laurentEval]
  congr 2
  exact Units.ext (by simp [basisCharacter_single_basis])

variable [Algebra ℤ[T;T⁻¹] K]

theorem basisCharacter_integralToralFamily (b : Module.Basis κ ℤ Y) (t : κ → Kˣ)
    (p : Finset κ × (κ →₀ ℕ)) :
    basisCharacter b t (integralToralFamily b p) = (∏ j ∈ p.1, (t j : K)) *
      p.2.prod fun j m => laurentEval (t j) (toralBinomialPolynomial (laurentParameter K) 0 m) := by
  have hS : AddMonoidAlgebra.single (∑ j ∈ p.1, b j) (1 : K) =
      ∏ j ∈ p.1, AddMonoidAlgebra.single (b j) 1 := by
    rw [AddMonoidAlgebra.prod_single, prod_const_one]
  rw [integralToralFamily_apply, map_mul, hS, map_prod, map_finsuppProd]
  simp only [basisCharacter_single_basis, basisCharacter_groupAlgebraEval]

end Character

section Values

variable {K : Type*} [Field K]

theorem laurentEval_neg_toralBinomialPolynomial (w : Kˣ) (u : K) (c : ℤ) (n : ℕ) :
    laurentEval (-w) (toralBinomialPolynomial u c n) =
      (-1) ^ n * laurentEval w (toralBinomialPolynomial u c n) := by
  have hn : (-1 : K) ^ n = (-1) ^ #(range n) := by rw [card_range]
  rw [laurentEval_toralBinomialPolynomial, laurentEval_toralBinomialPolynomial, hn, ← prod_neg]
  refine prod_congr rfl fun s _ => ?_
  simp only [Units.val_neg, inv_neg]
  ring

variable [Algebra ℤ[T;T⁻¹] K]

theorem laurentEval_pow_toralBinomialPolynomial_zero
    (hv : IsGenericQuantumParameter (laurentParameter K)) (k m : ℕ) :
    laurentEval (Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K) ^ k)
        (toralBinomialPolynomial (laurentParameter K) 0 m) =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumBinomial k m) := by
  have h := laurentEval_zpow_toralBinomialPolynomial (k : ℤ) 0 (quantumFactorial_ne_zero hv m)
  rwa [zpow_natCast, add_zero, signedLaurentQuantumBinomial_natCast] at h

end Values

section Independence

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {Y : Type*} [AddCommGroup Y] {κ : Type*}
  [DecidableEq κ]

/-- The units `±v^(k_j)`, with the sign `-` exactly for `j ∈ Q`. -/
private noncomputable def signedPowerUnit (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]
    (Q : Finset κ) (k : κ →₀ ℕ) (j : κ) : Kˣ :=
  (if j ∈ Q then -1 else 1) * Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K) ^ k j

private theorem laurentEval_signedPowerUnit (hv : IsGenericQuantumParameter (laurentParameter K))
    (Q : Finset κ) (k : κ →₀ ℕ) (j : κ) (m : ℕ) :
    laurentEval (signedPowerUnit K Q k j) (toralBinomialPolynomial (laurentParameter K) 0 m) =
      (if j ∈ Q then (-1 : K) ^ m else 1) *
        algebraMap ℤ[T;T⁻¹] K (laurentQuantumBinomial (k j) m) := by
  unfold signedPowerUnit
  split_ifs
  · rw [neg_one_mul, laurentEval_neg_toralBinomialPolynomial,
      laurentEval_pow_toralBinomialPolynomial_zero hv]
  · rw [one_mul, one_mul, laurentEval_pow_toralBinomialPolynomial_zero hv]

/-- The character `e_(b_j) ↦ ±v^(k_j)` kills every family element with some `n_j > k_j`. -/
private theorem basisCharacter_signedPowerUnit_eq_zero
    (hv : IsGenericQuantumParameter (laurentParameter K)) (b : Module.Basis κ ℤ Y)
    (Q : Finset κ) (k : κ →₀ ℕ) {p : Finset κ × (κ →₀ ℕ)} (h : ¬ p.2 ≤ k) :
    basisCharacter b (signedPowerUnit K Q k) (integralToralFamily b p) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k j < p.2 j := by simpa [Finsupp.le_def] using h
  rw [basisCharacter_integralToralFamily]
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega)) ?_)
  dsimp only
  rw [laurentEval_signedPowerUnit hv, laurentQuantumBinomial_eq_zero_of_lt hj, map_zero, mul_zero]

/-- The value of the character `e_(b_j) ↦ ±v^(k_j)` on the family element `(S, k)`. -/
private theorem basisCharacter_signedPowerUnit_self
    (hv : IsGenericQuantumParameter (laurentParameter K)) (b : Module.Basis κ ℤ Y)
    (Q : Finset κ) (k : κ →₀ ℕ) (S : Finset κ) :
    basisCharacter b (signedPowerUnit K Q k) (integralToralFamily b (S, k)) =
      (-1) ^ #(S ∩ Q) * (∏ j ∈ S, laurentParameter K ^ k j) *
        k.prod fun j m => if j ∈ Q then (-1 : K) ^ m else 1 := by
  rw [basisCharacter_integralToralFamily]
  congr 1
  · simp only [signedPowerUnit, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0,
      prod_mul_distrib]
    congr 1
    rw [← filter_mem_eq_inter]
    simp only [apply_ite (fun u : Kˣ => (u : K)), Units.val_neg, Units.val_one]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  · refine Finsupp.prod_congr fun j _ => ?_
    rw [laurentEval_signedPowerUnit hv, laurentQuantumBinomial_self, map_one, mul_one]

omit [DecidableEq κ] in
/-- The family `e_(Σ_{j ∈ S} b_j) ∏_j [e_(b_j); 0 choose n_j]` is linearly independent over `K`,
when `v` is not a root of unity and `2 ≠ 0` in `K`. -/
theorem linearIndependent_integralToralFamily
    (hv : IsGenericQuantumParameter (laurentParameter K)) (h2 : (2 : K) ≠ 0)
    (b : Module.Basis κ ℤ Y) : LinearIndependent K (integralToralFamily (K := K) b) := by
  classical
  rw [linearIndependent_iff']
  intro s g hrel i₀ hi₀
  by_contra hne
  obtain ⟨i, ⟨his, hgi⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun i : Finset κ × (κ →₀ ℕ) => i ∈ s ∧ g i ≠ 0) (fun i => i.2) ⟨i₀, hi₀, hne⟩
  set J := s.biUnion Prod.fst
  set F : Finset κ → K := fun S =>
    if (S, i.2) ∈ s then g (S, i.2) * ∏ j ∈ S, laurentParameter K ^ i.2 j else 0 with hF
  have hn (p : Finset κ × (κ →₀ ℕ)) (hp : p ∈ s) (hg : g p ≠ 0) (Q : Finset κ)
      (h : basisCharacter b (signedPowerUnit K Q i.2) (integralToralFamily b p) ≠ 0) :
      p = (p.1, i.2) :=
    Prod.ext rfl (by_contra fun h' => h (basisCharacter_signedPowerUnit_eq_zero hv b Q i.2
      fun hle => h' (le_antisymm hle (hmin ⟨hp, hg⟩ hle))))
  have key (Q : Finset κ) (_ : Q ⊆ J) : ∑ S ∈ J.powerset, F S * (-1) ^ #(S ∩ Q) = 0 := by
    set C := i.2.prod fun j m => if j ∈ Q then (-1 : K) ^ m else 1
    have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by dsimp only; split_ifs <;> simp
    have h := congrArg (basisCharacter b (signedPowerUnit K Q i.2)) hrel
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    rw [sum_bij_ne_zero (t := J.powerset) (g := fun S => C * (F S * (-1) ^ #(S ∩ Q)))
      (fun p _ _ => p.1) (fun p hp _ => mem_powerset.mpr (subset_biUnion_of_mem _ hp))
      (fun p hp hp' p' hq hq' he => ?_) (fun S _ hS => ?_) (fun p hp hp' => ?_), ← mul_sum] at h
    · exact (mul_eq_zero.mp h).resolve_left hC
    · rw [hn p hp (left_ne_zero_of_mul hp') Q (right_ne_zero_of_mul hp'),
        hn p' hq (left_ne_zero_of_mul hq') Q (right_ne_zero_of_mul hq'), he]
    · have hs : (S, i.2) ∈ s := by by_contra h'; simp [hF, h'] at hS
      refine ⟨(S, i.2), hs, ?_, rfl⟩
      have hg : g (S, i.2) ≠ 0 := fun h0 => hS (by simp [hF, h0])
      rw [basisCharacter_signedPowerUnit_self hv]
      exact mul_ne_zero hg (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (laurentParameter_ne_zero K))) hC)
    · have hp₂ := hn p hp (left_ne_zero_of_mul hp') Q (right_ne_zero_of_mul hp')
      rw [hp₂] at hp ⊢
      simp only [hF, hp, ↓reduceIte, basisCharacter_signedPowerUnit_self hv]
      ring
  have h0 := eq_zero_of_sum_powerset_neg_one_pow_card_inter h2 J F key i.1
    (subset_biUnion_of_mem _ his)
  simp only [hF, Prod.mk.eta, his, ↓reduceIte] at h0
  exact hgi ((mul_eq_zero.mp h0).resolve_right
    (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (laurentParameter_ne_zero K)))

end Independence

section Basis

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {Y : Type*} [AddCommGroup Y] {κ : Type*}

/-- When `ℤ[v, v⁻¹] → K` is injective, the family `e_(Σ_{j ∈ S} b_j) ∏_j [e_(b_j); 0 choose n_j]`
is linearly independent over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_integralToralFamily_laurent [FaithfulSMul ℤ[T;T⁻¹] K]
    (b : Module.Basis κ ℤ Y) :
    LinearIndependent ℤ[T;T⁻¹] (integralToralFamily (K := K) b) := by
  classical
  have h2A : (2 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    have := congrArg (laurentEval (R := ℤ) (1 : ℤˣ)) h
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℤ[T;T⁻¹] K) 2]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr h2A
  exact (linearIndependent_integralToralFamily
    (isGenericQuantumParameter_laurentParameter K) h2 b).restrict_scalars' ℤ[T;T⁻¹]

variable (K) in
/-- The `ℤ[v, v⁻¹]`-basis `e_(Σ_{j ∈ S} b_j) ∏_j [e_(b_j); 0 choose n_j]` of
`integralToralSubalgebra K Y`, for a `ℤ`-basis `b` of `Y`. -/
noncomputable def integralToralBasis [FaithfulSMul ℤ[T;T⁻¹] K] (b : Module.Basis κ ℤ Y) :
    Module.Basis (Finset κ × (κ →₀ ℕ)) ℤ[T;T⁻¹] (integralToralSubalgebra K Y) :=
  ((Module.Basis.span (linearIndependent_integralToralFamily_laurent b)).map
    (LinearEquiv.ofEq _ _ (integralToralSubalgebra_toSubmodule
      (isGenericQuantumParameter_laurentParameter K) b).symm)).map
    (Subalgebra.toSubmoduleEquiv _)

@[simp] theorem coe_integralToralBasis [FaithfulSMul ℤ[T;T⁻¹] K] (b : Module.Basis κ ℤ Y)
    (p : Finset κ × (κ →₀ ℕ)) :
    (integralToralBasis K b p : AddMonoidAlgebra K Y) = integralToralFamily b p := by
  simp [integralToralBasis, Module.Basis.span_apply]
  rfl

end Basis

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {κ : Type*}

theorem torusAlgHom_laurentParameter_injective [FaithfulSMul ℤ[T;T⁻¹] K] :
    Function.Injective (torusAlgHom D (laurentParameter K)) :=
  torusAlgHom_injective D _ fun _ i _ _ => quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) _

/-- When `ℤ[v, v⁻¹] → K` is injective, the elements `K_(Σ_{j ∈ S} b_j) ∏_j [K_(b_j); 0 choose n_j]`
are linearly independent over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_torusAlgHom_integralToralFamily [FaithfulSMul ℤ[T;T⁻¹] K]
    (b : Module.Basis κ ℤ Y) : LinearIndependent ℤ[T;T⁻¹]
      (torusAlgHom D (laurentParameter K) ∘ integralToralFamily b) :=
  (linearIndependent_integralToralFamily_laurent b).map'
    ((torusAlgHom D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).toLinearMap
    (LinearMap.ker_eq_bot.mpr (torusAlgHom_laurentParameter_injective D))

variable (K) in
/-- **The toral basis of `U_A⁰`.** When `ℤ[v, v⁻¹] → K` is injective, for every `ℤ`-basis `b` of
`Y` the elements `K_(Σ_{j ∈ S} b_j) ∏_j [K_(b_j); 0 choose n_j]`, for finite `S` and
`n : κ →₀ ℕ`, form a `ℤ[v, v⁻¹]`-basis of the toral part `U_A⁰`. -/
noncomputable def integralFormTorusBasis [FaithfulSMul ℤ[T;T⁻¹] K] (b : Module.Basis κ ℤ Y) :
    Module.Basis (Finset κ × (κ →₀ ℕ)) ℤ[T;T⁻¹] (integralFormTorus D K) :=
  ((Module.Basis.span (linearIndependent_torusAlgHom_integralToralFamily D b)).map
    (LinearEquiv.ofEq _ _ (integralFormTorus_toSubmodule D
      (isGenericQuantumParameter_laurentParameter K) b).symm)).map
    (Subalgebra.toSubmoduleEquiv _)

@[simp] theorem coe_integralFormTorusBasis [FaithfulSMul ℤ[T;T⁻¹] K] (b : Module.Basis κ ℤ Y)
    (p : Finset κ × (κ →₀ ℕ)) :
    (integralFormTorusBasis D K b p : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      torusAlgHom D (laurentParameter K) (integralToralFamily b p) := by
  simp [integralFormTorusBasis, Module.Basis.span_apply]
  rfl

end QuantizedEnvelopingAlgebra

end TauCeti
