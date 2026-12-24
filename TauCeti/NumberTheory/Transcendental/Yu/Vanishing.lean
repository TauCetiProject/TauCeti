/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Binomial
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.Taylor.LinearIndependent
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# The polynomial part of Yu's auxiliary functions

In Yu's `p`-adic method for linear forms in logarithms, the auxiliary function at stage `J` of the
main induction is a sum over exponent vectors `λ = (λ₋₁, λ₀, λ₁, …, λ_n)` whose polynomial factor
in the variable `z` is

`P_{λ₋₁, λ₀}(z) = Δ(u z + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`,

where `Δ(X; k) = (X + 1) ⋯ (X + k) / k!` is Baker's binomial polynomial, `u = q⁻ᴶ` and
`0 ≤ λ₋₁ ≤ L₋₁`, `0 ≤ λ₀ ≤ L₀`. When the exponential factors of the terms of a support class
coincide, as they do once the class fixes the exponents `λ₁, …, λ_n`, the vanishing of the
auxiliary function on that class to order `T` at the grid points is the vanishing of a combination
of these polynomials. This file shows that such a vanishing forces every coefficient to vanish,
which is how a nonzero coefficient, as supplied by Yu's Lemma 2.1
(`TauCeti.Yu.exists_auxiliaryCoefficients`), leads to a contradiction.

* The polynomials `P_{λ₋₁, λ₀}` are linearly independent over every field of characteristic zero
  (`TauCeti.Yu.linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow`). Indeed
  `Δ(u z + λ₋₁; L₋₁ + 1)` is the translate by `λ₋₁ / u` of the polynomial `Δ(u z; L₋₁ + 1)` of
  degree `L₋₁ + 1`, and there are `L₋₁ + 1` distinct shifts, so this is
  `Polynomial.linearIndependent_taylor_pow`.
* A combination `Q = ∑ c(λ₋₁, λ₀) P_{λ₋₁, λ₀}` has degree at most `(L₋₁ + 1) (L₀ + 1)`. If its
  Hasse derivatives of order `< T` vanish at the points of a finite set `S` with
  `(L₋₁ + 1) (L₀ + 1) < T · #S`, then `Q` has too many zeros counted with multiplicity, so `Q = 0`
  and every coefficient vanishes (the second main result below).

## Main results

* `TauCeti.Yu.linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow`: the
  polynomials `Δ(u X + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)` are linearly independent.
* In `TauCeti.Yu`,
`eq_zero_of_forall_sum_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_eq_zero`
  says that a combination of them vanishing to order `T` at more than `(L₋₁ + 1) (L₀ + 1) / T`
  points is trivial.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.
-/

public section

open Finset Polynomial

namespace TauCeti.Yu

variable {F : Type*} [Field F] [CharZero F]

/-- `Δ(u X + l; k)` is the translate by `l / u` of `Δ(u X; k)`, over a field of characteristic
zero. -/
private theorem map_multichoose_X_add_one_comp_C_mul_X_add_C_eq_taylor {u : ℚ} (hu : u ≠ 0) (k : ℕ)
    (l : ℚ) :
    ((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C u * X + C l)).map (algebraMap ℚ F) =
      taylor (algebraMap ℚ F (l / u))
        (((Ring.multichoose (X + 1 : ℚ[X]) k).comp (C u * X)).map (algebraMap ℚ F)) := by
  rw [taylor_apply, ← map_X (algebraMap ℚ F), ← map_C, ← Polynomial.map_add, ← Polynomial.map_comp,
    comp_assoc]
  congr 2
  simp only [mul_comp, C_comp, X_comp, mul_add, ← C_mul, mul_div_cancel₀ l hu]

/-- **The polynomial parts of Yu's auxiliary functions are linearly independent.** Over a field of
characteristic zero and for `u ≠ 0`, the polynomials `Δ(u X + λ₋₁; L + 1) ^ (λ₀ + 1)` with
`0 ≤ λ₋₁ ≤ L` and `λ₀ : ℕ` are linearly independent. -/
theorem linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow {u : ℚ} (hu : u ≠ 0)
    (L : ℕ) :
    LinearIndependent F fun x : Fin (L + 1) × ℕ ↦
      (((Ring.multichoose (X + 1 : ℚ[X]) (L + 1)).comp (C u * X + C (x.1 : ℚ))).map
        (algebraMap ℚ F)) ^ (x.2 + 1) := by
  simp_rw [map_multichoose_X_add_one_comp_C_mul_X_add_C_eq_taylor (F := F) hu]
  refine linearIndependent_taylor_pow (g := ((Ring.multichoose (X + 1 : ℚ[X]) (L + 1)).comp
    (C u * X)).map (algebraMap ℚ F)) (a := fun i : Fin (L + 1) ↦ algebraMap ℚ F ((i : ℚ) / u))
    (fun i j hij ↦ ?_) ?_
  · have := (algebraMap ℚ F).injective hij
    rw [div_left_inj₀ hu, Nat.cast_inj] at this
    exact Fin.ext this
  · rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, natDegree_comp,
      natDegree_multichoose_X_add_one, natDegree_C_mul_X _ hu, Fintype.card_fin, mul_one]

/-- **Yu's polynomial parts admit no nontrivial vanishing combination.** Let `F` be a field of
characteristic zero, `u ≠ 0` rational, and `S ⊆ F` a finite set with
`(L₋₁ + 1) (L₀ + 1) < T · #S`. If the combination

`Q(z) = ∑_{λ₋₁ ≤ L₋₁} ∑_{λ₀ ≤ L₀} c(λ₋₁, λ₀) Δ(u z + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)`

has all Hasse derivatives of order `t < T` vanishing at every point of `S`, then every coefficient
`c(λ₋₁, λ₀)` with `λ₋₁ ≤ L₋₁` and `λ₀ ≤ L₀` vanishes. -/
theorem
  eq_zero_of_forall_sum_mul_eval_hasseDeriv_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow_eq_zero
    {u : ℚ} (hu : u ≠ 0) {L₁ L₀ T : ℕ} {S : Finset F} (hST : (L₁ + 1) * (L₀ + 1) < T * #S)
    {c : ℕ → ℕ → F}
    (h : ∀ s ∈ S, ∀ t < T, ∑ l₁ ∈ range (L₁ + 1), ∑ l₀ ∈ range (L₀ + 1), c l₁ l₀ *
      (hasseDeriv t ((((Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1)).comp
        (C u * X + C (l₁ : ℚ))).map (algebraMap ℚ F)) ^ (l₀ + 1))).eval s = 0)
    {l₁ l₀ : ℕ} (hl₁ : l₁ ≤ L₁) (hl₀ : l₀ ≤ L₀) : c l₁ l₀ = 0 := by
  set P : ℕ → ℕ → F[X] := fun l₁ l₀ ↦ (((Ring.multichoose (X + 1 : ℚ[X]) (L₁ + 1)).comp
    (C u * X + C (l₁ : ℚ))).map (algebraMap ℚ F)) ^ (l₀ + 1)
  set Q := ∑ l₁ ∈ range (L₁ + 1), ∑ l₀ ∈ range (L₀ + 1), c l₁ l₀ • P l₁ l₀
  -- `Q` has degree at most `(L₁ + 1) (L₀ + 1)`
  have hdeg : Q.natDegree ≤ (L₁ + 1) * (L₀ + 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun l₁ _ ↦
      natDegree_sum_le_of_forall_le _ _ fun e he ↦ (natDegree_smul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, natDegree_comp,
      natDegree_multichoose_X_add_one, natDegree_add_C, natDegree_C_mul_X _ hu, mul_one, mul_comm]
    gcongr
    exact Nat.lt_succ_iff.1 (mem_range.1 he)
  -- and too many zeros, so it vanishes
  have hQ : Q = 0 := by
    by_contra hQ
    refine (hdeg.trans_lt hST).not_ge
      (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hQ fun s hs t ht ↦ ?_)
    simpa [Q, P, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul] using h s hs t ht
  -- so its coefficients vanish, by linear independence
  have hli :=
    (linearIndependent_map_multichoose_X_add_one_comp_C_mul_X_add_C_pow (F := F) hu L₁).comp
      (fun x : Fin (L₁ + 1) × Fin (L₀ + 1) ↦ (x.1, (x.2 : ℕ)))
      (fun x y hxy ↦ Prod.ext (Prod.ext_iff.1 hxy).1 (Fin.ext (Prod.ext_iff.1 hxy).2))
  have hsum : ∑ x : Fin (L₁ + 1) × Fin (L₀ + 1), c x.1 x.2 • P x.1 x.2 = 0 := by
    rw [Fintype.sum_prod_type, ← hQ]
    calc ∑ i : Fin (L₁ + 1), ∑ j : Fin (L₀ + 1), c i j • P i j
        = ∑ l₁ ∈ range (L₁ + 1), ∑ j : Fin (L₀ + 1), c l₁ j • P l₁ j :=
          Fin.sum_univ_eq_sum_range (fun l₁ ↦ ∑ j : Fin (L₀ + 1), c l₁ j • P l₁ j) _
      _ = Q := sum_congr rfl fun l₁ _ ↦ Fin.sum_univ_eq_sum_range (fun l₀ ↦ c l₁ l₀ • P l₁ l₀) _
  simpa using Fintype.linearIndependent_iff.1 hli (fun x ↦ c x.1 x.2) hsum
    (⟨l₁, by omega⟩, ⟨l₀, by omega⟩)

end TauCeti.Yu
