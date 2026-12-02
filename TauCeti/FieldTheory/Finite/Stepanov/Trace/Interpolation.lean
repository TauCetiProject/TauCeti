/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.Trace.Derivative
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.FieldTheory.Finite.Polynomial
import TauCeti.LinearAlgebra.FiniteDimensional.Kernel

/-!
# Stepanov interpolation on a zero set

Choose the coefficients of an auxiliary polynomial by imposing linear conditions on the
reduced Hasse derivatives. Each condition involves low-degree polynomials even when the
original trace polynomial has large degree in the size of the finite field.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- Replacing the Frobenius coordinate by the ordinary coordinate and the Hasse derivatives
by their reduced forms gives the same value at every root of `S`. -/
private theorem eval_hasseDeriv_trace_aux {S : F[X]} {x : F} (hx : S.eval x = 0)
    {q J ℓ : ℕ} (hℓ : ℓ < Nat.card F) (B : Fin q × Fin J → F[X]) :
    (hasseDeriv ℓ (∑ u, B u * S ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * Nat.card F))).eval x =
      (∑ u : Fin q × Fin J, rootHasseDeriv S u.1 ℓ (B u) * X ^ (u.2 : ℕ)).eval x := by
  let := Fintype.ofFinite F
  rw [map_sum, eval_finsetSum, eval_finsetSum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [pow_mul, hasseDeriv_mul_pow_natCard hℓ]
  simp only [eval_mul, eval_pow, eval_X, Nat.card_eq_fintype_card, FiniteField.pow_card,
    eval_rootHasseDeriv hx, mul_comm (B u)]

/-- A nonzero solution of the Stepanov interpolation conditions for the zero set of `S`.
All bounds use the degree cost of positive derivatives, so they apply to relative traces. -/
theorem exists_ne_zero_trace_interpolation (S : F[X]) {m q D J M : ℕ}
    (hS : ∀ ℓ, 0 < ℓ → (hasseDeriv ℓ S).natDegree ≤ ℓ * m) (hM : M ≤ Nat.card F)
    (hcount : ∑ ℓ ∈ range M, (ℓ * m + D + J) < q * J * (D + 1)) :
    ∃ B : Fin q × Fin J → F[X], (∃ u, B u ≠ 0) ∧ (∀ u, (B u).natDegree ≤ D) ∧
      ∀ x, S.eval x = 0 → ∀ ℓ < M,
        (hasseDeriv ℓ (∑ u, B u * S ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * Nat.card F))).eval x = 0 := by
  classical
  let K ℓ := ℓ * m + D + J
  let V := (Fin q × Fin J) × Fin (D + 1) → F
  let B (u : Fin q × Fin J) : V →ₗ[F] F[X] :=
    ofFn (D + 1) ∘ₗ LinearMap.funLeft F F fun r ↦ (u, r)
  have hBa (u a) : B u a = ofFn (D + 1) fun r ↦ a (u, r) := by
    simp only [B, LinearMap.comp_apply]
    exact congrArg _ (_root_.funext fun r ↦ LinearMap.funLeft_apply _ _ _ _ _)
  let L (ℓ : ℕ) : V →ₗ[F] F[X] := ∑ u : Fin q × Fin J,
    LinearMap.mulRight F (X ^ (u.2 : ℕ)) ∘ₗ rootHasseDeriv S u.1 ℓ ∘ₗ B u
  have hLa (ℓ a) : L ℓ a = ∑ u, rootHasseDeriv S u.1 ℓ (B u a) * X ^ (u.2 : ℕ) := by
    simp [L]
  have hdim : Nat.card (Σ ℓ : Fin M, Fin (K ℓ)) < Module.finrank F V := by
    have h : ∑ ℓ ∈ range M, K ℓ < q * J * (D + 1) := hcount
    simpa [V, Nat.card_sigma, Fin.sum_univ_eq_sum_range, Module.finrank_fintype_fun_eq_card,
      Nat.mul_assoc] using h
  obtain ⟨a, ha, hz⟩ := TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank
    (fun k : Σ ℓ : Fin M, Fin (K ℓ) ↦ lcoeff F (k.2 : ℕ) ∘ₗ L k.1) hdim
  have hB (u) : (B u a).natDegree ≤ D := by
    rw [hBa]
    exact Nat.lt_succ_iff.mp (ofFn_natDegree_lt (by omega) _)
  refine ⟨fun u ↦ B u a, ?_, hB, ?_⟩
  · by_contra! hall
    apply ha
    funext ⟨u, r⟩
    have hu : (fun r ↦ a (u, r)) = 0 :=
      injective_ofFn (D + 1) (by rw [← hBa, hall u, map_zero])
    exact congrFun hu r
  · intro x hx ℓ hℓ
    have hdeg : (L ℓ a).natDegree < K ℓ := by
      have hJ : 0 < J := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hcount
      apply lt_of_le_of_lt (b := ℓ * m + D + (J - 1)) _ (by dsimp [K]; omega)
      rw [hLa]
      apply natDegree_sum_le_of_forall_le
      intro u _
      apply natDegree_mul_le.trans (Nat.add_le_add _ _)
      · exact (natDegree_rootHasseDeriv_le S hS u.1 ℓ (B u a)).trans (Nat.add_le_add_left (hB u) _)
      · exact (natDegree_X_pow_le _).trans (by have := u.2.isLt; omega)
    have hz' : toFn (K ℓ) (L ℓ a) = 0 := by
      funext r
      simpa using hz ⟨⟨ℓ, hℓ⟩, r⟩
    have hL : L ℓ a = 0 := by rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg, hz', map_zero]
    rw [eval_hasseDeriv_trace_aux hx (hℓ.trans_le hM), ← hLa, hL, eval_zero]

end Polynomial
