/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Matrix.Composition
import TauCeti.Data.Matrix.ListProd
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PolynomialIdentity.Minimality

/-!
# Sharpness of the Amitsur–Levitzki theorem

The standard polynomial `S_{2n}` is an identity of the `n × n` matrices over a commutative ring. The
examples below show that the hypotheses of this theorem, and of the results leading to it, are
needed.

* *The degree.* On the staircase of matrix units `e₀₀, e₀₁, e₁₁, …, e_{n-1,n-1}` the polynomial
  `S_{2n-1}` takes the value `e_{0,n-1}`, and the units have a nonzero product in no other order.
  So an algebra may satisfy `S₄` and not `S₂`.
* *Commutative coefficients.* The `n × n` matrices over the noncommutative ring of `k × k` matrices
  are the `nk × nk` matrices, so they satisfy `S_m` only for `m ≥ 2nk`.
* *Traces.* `S_m` has trace zero for even `m > 0`, but not in general for `m = 0` or `m = 3`.
* *The trace criterion.* A `d × d` matrix whose first `d` powers have trace zero is nilpotent when
  `d!` is a non-zero-divisor. The identity matrix of size `p` in characteristic `p` shows that this
  assumption is needed, and `diag(1, -1)` that the trace of the last power is.
-/

open Equiv FreeAlgebra Matrix TauCeti

/-! ### The degree -/

section Degree

variable {R : Type*} [CommRing R]

-- For matrices of size `n + 1`, the value of `S_{2n+1}` on the staircase is the corner unit.
example (n : ℕ) :
    lift R (fun j : Fin (2 * n + 1) =>
        (single ⟨j / 2, by omega⟩ ⟨(j + 1) / 2, by omega⟩ 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
      (standardPolynomial R (2 * n + 1)) = single 0 (Fin.last n) 1 := by
  have h := lift_standardPolynomial_single_path (R := R) (A := R)
    (p := fun k : Fin (2 * n + 2) => (⟨k / 2, by omega⟩ : Fin (n + 1))) fun _ _ => Fin.val_eq_of_eq
  have hlast : (⟨(2 * n + 1) / 2, by omega⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (by simp only [Fin.val_last]; omega)
  simpa [hlast] using h

-- The increasing order is the only one in which the staircase units have a nonzero product.
example [Nontrivial R] (n : ℕ) (σ : Perm (Fin (2 * n + 1))) :
    (List.ofFn fun i : Fin (2 * n + 1) => (single ⟨σ i / 2, by omega⟩ ⟨(σ i + 1) / 2, by omega⟩ 1 :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R)).prod ≠ 0 ↔ σ = 1 := by
  -- The word of `σ` is the multilinear polynomial with coefficient `1` at `σ` and `0` elsewhere.
  let p (k : Fin (2 * n + 2)) : Fin (n + 1) := ⟨k / 2, by omega⟩
  have h := lift_multilinearPolynomial_single_path (A := R) (p := p) (fun _ _ => Fin.val_eq_of_eq)
    (Pi.single σ (1 : R)) (Equiv.refl _)
  rw [lift_multilinearPolynomial, Finset.sum_eq_single σ (by simp +contextual) (by simp),
    Matrix.prod_ofFn_single_path] at h
  simp only [Pi.single_eq_same, one_smul, refl_symm, refl_apply, Fin.val_castSucc,
    Fin.val_succ, p] at h
  rw [h]
  by_cases hσ : σ = 1
  · refine iff_of_true (fun h0 => ?_) hσ
    simpa [p, hσ, ← Perm.one_def] using congrFun₂ h0 (p 0) (p (Fin.last _))
  · simp [hσ, ← Perm.one_def]

-- For `2 × 2` matrices this gives `S₃(e₀₀, e₀₁, e₁₁) = e₀₁`.
example : lift R ![single 0 0 1, single 0 1 1, single 1 1 1] (standardPolynomial R 3) =
    (single 0 1 1 : Matrix (Fin 2) (Fin 2) R) := by
  have h := lift_standardPolynomial_single_path (R := R) (A := R) (p := ![(0 : Fin 2), 0, 1, 1])
    (by decide)
  convert h using 3
  · ext j : 1
    fin_cases j <;> simp
  · simp
  · simp

-- The converse of upward closure fails: `S₄` is an identity of the `2 × 2` matrices, `S₂` is not.
example : (standardPolynomial ℤ 4).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℤ) ∧
    ¬ (standardPolynomial ℤ 2).IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℤ) := by
  simp

-- Only the zero algebra satisfies `S₁`, although every commutative ring is spanned by one element.
example (A : Type*) [Ring A] [Algebra R A] :
    (standardPolynomial R 1).IsPolynomialIdentity A ↔ Subsingleton A := by
  refine ⟨fun h => ?_, fun _ => isPolynomialIdentity_iff.2 fun _ => Subsingleton.elim _ _⟩
  exact subsingleton_of_forall_eq 0 fun a => by simpa using h.lift_eq_zero fun _ => a

end Degree

/-! ### Commutative coefficients -/

-- `S_m` is an identity of the `n × n` matrices over the ring of `k × k` matrices iff `m ≥ 2nk`.
example (R : Type*) [CommRing R] [Nontrivial R] (n k m : ℕ) :
    (standardPolynomial R m).IsPolynomialIdentity
      (Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) R)) ↔ 2 * (n * k) ≤ m := by
  rw [(compAlgEquiv (Fin n) (Fin k) R R).isPolynomialIdentity_iff]
  simp

/-! ### Traces -/

-- The trace of `S₀ = 1` is the size of the matrices.
example (R : Type*) [CommRing R] (n : ℕ) (x : Fin 0 → Matrix (Fin n) (Fin n) R) :
    trace (lift R x (standardPolynomial R 0)) = n := by
  simp

-- In odd degree, `S₃(e₀₀, e₀₁, e₁₀)` has trace `3`.
example : trace (lift ℤ ![single 0 0 1, single 0 1 1, single 1 0 1] (standardPolynomial ℤ 3) :
    Matrix (Fin 2) (Fin 2) ℤ) = 3 := by
  rw [lift_standardPolynomial]
  decide

/-! ### The trace criterion -/

-- In characteristic `p` all powers of the identity matrix of size `p` have trace zero.
example (p : ℕ) [Fact p.Prime] :
    (∀ j, trace ((1 : Matrix (Fin p) (Fin p) (ZMod p)) ^ j) = 0) ∧
      ¬ IsNilpotent (1 : Matrix (Fin p) (Fin p) (ZMod p)) := by
  have : Nonempty (Fin p) := ⟨⟨0, (Fact.out : p.Prime).pos⟩⟩
  exact ⟨by simp, not_isNilpotent_one⟩

-- Over the field with three elements `2!` is invertible, so the first two traces suffice.
example (B : Matrix (Fin 2) (Fin 2) (ZMod 3)) (h₁ : trace B = 0) (h₂ : trace (B ^ 2) = 0) :
    B ^ 2 = 0 := by
  have h2 : IsRegular ((Fintype.card (Fin 2)).factorial : ZMod 3) :=
    IsUnit.isRegular (by decide)
  refine pow_card_eq_zero_of_trace_pow_eq_zero_of_isRegular h2 fun j hj hj2 => ?_
  rw [Fintype.card_fin] at hj2
  interval_cases j <;> simpa

-- The trace of `B` alone does not suffice: `diag(1, -1)` has trace zero and is not nilpotent.
example : trace (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℚ) = 0 ∧
    trace ((diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℚ) ^ 2) = 2 ∧
    ¬ IsNilpotent (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨by simp, by norm_num [diagonal_pow, trace_diagonal], fun h => ?_⟩
  obtain ⟨k, hk⟩ := h
  simpa [diagonal_pow] using congrFun₂ hk 0 0
