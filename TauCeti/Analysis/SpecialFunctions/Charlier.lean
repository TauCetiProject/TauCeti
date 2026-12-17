/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.RingTheory.Polynomial.Charlier
import Mathlib.Algebra.CharP.Algebra
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Isometry

/-!
# Orthogonality and completeness of the Charlier polynomials

For `a ≠ 0` in a complete normed division ring that is a normed `ℚ`-algebra, such as `ℝ` or
`ℂ`, the Charlier polynomials `cₖ(x; a) = Polynomial.charlier a k` are orthogonal for the Poisson
weight `aˣ / x!` on the natural numbers (DLMF 18.19 and 18.20.8):

`∑ₓ aˣ / x! cₖ(x; a) cₚ(x; a) = δₖₚ k! a⁻ᵏ eᵃ`.

For real `a > 0` the functions `x ↦ (aᵏ⁺ˣ e⁻ᵃ / (k! x!))^{1/2} cₖ(x; a)` are then an orthonormal
family of `ℓ²(ℕ)`. By the duality `cₖ(x; a) = cₓ(k; a)` their matrix is symmetric, so its columns
are orthonormal as well, and the family is a Hilbert basis of `ℓ²(ℕ)`.

## Main results

* `Polynomial.hasSum_charlier_mul_charlier`: the orthogonality relation, for `a ≠ 0`.
* `Polynomial.charlier_orthogonality`: for real `a > 0`, the normalized orthogonality relation and
  the Hilbert basis of `ℓ²(ℕ)`.

The orthogonality relation is proved by induction on the degree, from the dual recurrence
`Polynomial.charlier_succ_eval_natCast_succ` and the forward difference
`Polynomial.charlier_succ_eval_add_one`. The Hilbert basis is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/AffineHeisenberg/Charlier.lean`
(`charlier_orthogonality`).

## References

* NIST *Digital Library of Mathematical Functions*, 18.19 and 18.20.8, <https://dlmf.nist.gov/18>.
* A. U. Klimyk and N. Ya. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 6, §1.4 (5)–(7),
  p. 239.
-/

public section

open Finset
open scoped Nat InnerProductSpace

namespace Polynomial

section Orthogonality

/-- The Poisson weight shifts the dual recurrence of the Charlier polynomials onto the product:
the sum of `aˣ / x! cₖ₊₁(x) g(x)` is the sum of `aˣ / x! cₖ(x) g(x)` minus the sum of
`aˣ / x! cₖ(x) g(x + 1)`. -/
private theorem hasSum_charlier_succ_mul {𝕂 : Type*} [NormedDivisionRing 𝕂] [CharZero 𝕂]
    {a : 𝕂} (ha : a ≠ 0) (k : ℕ) {g : ℕ → 𝕂} {s t : 𝕂}
    (hs : HasSum (fun x : ℕ => a ^ x / x ! * (charlier a k).eval (x : 𝕂) * g x) s)
    (ht : HasSum (fun x : ℕ => a ^ x / x ! * (charlier a k).eval (x : 𝕂) * g (x + 1)) t) :
    HasSum (fun x : ℕ => a ^ x / x ! * (charlier a (k + 1)).eval (x : 𝕂) * g x)
      (s - t) := by
  -- the weights satisfy `w (y + 1) a⁻¹ (y + 1) = w y`; the natural numbers are central
  have hw (y : ℕ) : a ^ (y + 1) / (y + 1)! * (a⁻¹ * (y + 1)) = a ^ y / y ! := by
    have hy : ((y + 1 : ℕ) : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 y.succ_ne_zero
    have ha' : a ^ (y + 1) * a⁻¹ = a ^ y := by rw [pow_succ, mul_inv_cancel_right₀ ha]
    have hf : ((y + 1)! : 𝕂)⁻¹ * (y + 1) = (y ! : 𝕂)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, ← Nat.cast_succ,
        inv_mul_cancel₀ hy, mul_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ a⁻¹,
      (Nat.cast_commute _ a⁻¹).inv_left₀.eq, mul_assoc, ← mul_assoc (a ^ (y + 1)), ha', hf]
  rw [← hasSum_nat_add_iff' 1]
  convert ((hasSum_nat_add_iff' 1).2 hs).sub ht using 1
  · funext y
    rw [charlier_succ_eval_natCast_succ, ← hw y]
    push_cast
    noncomm_ring
  · simp only [sum_range_one, Nat.cast_zero, eval_zero_charlier]
    abel

variable {𝕂 : Type*} [NormedDivisionRing 𝕂] [NormedAlgebra ℚ 𝕂]

/-- **Orthogonality of the Charlier polynomials.** For `a ≠ 0` in a complete normed division ring
that is a normed `ℚ`-algebra, such as `ℝ` or `ℂ`, `∑ₓ aˣ / x! cₖ(x; a) cₚ(x; a)` is `k! a⁻ᵏ eᵃ`
if `k = p` and `0` otherwise. -/
theorem hasSum_charlier_mul_charlier [CompleteSpace 𝕂] {a : 𝕂} (ha : a ≠ 0) (k p : ℕ) :
    HasSum (fun x : ℕ => a ^ x / x ! * (charlier a k).eval (x : 𝕂) * (charlier a p).eval (x : 𝕂))
      (if k = p then k ! * (a ^ k)⁻¹ * NormedSpace.exp a else 0) := by
  have := algebraRat.charZero 𝕂
  -- the case `p = 0`, by induction on `k`
  have h0 (k : ℕ) : HasSum (fun x : ℕ => a ^ x / x ! * (charlier a k).eval (x : 𝕂) *
      (charlier a 0).eval (x : 𝕂)) (if k = 0 then k ! * (a ^ k)⁻¹ * NormedSpace.exp a else 0) := by
    induction k with
    | zero => simpa using NormedSpace.expSeries_div_hasSum_exp a
    | succ k ih =>
      have h := hasSum_charlier_succ_mul ha k ih (by simpa using ih)
      rw [sub_self] at h
      simpa using h
  induction k generalizing p with
  | zero =>
    convert h0 p using 1
    · funext x
      rw [charlier_zero_right, eval_one, mul_one, mul_one]
    · rcases p with _ | p <;> simp [eq_comm]
  | succ k ih =>
    cases p with
    | zero => exact h0 (k + 1)
    | succ p =>
      -- the forward difference `cₚ₊₁(x + 1) = cₚ₊₁(x) - cₚ(x) a⁻¹ (p + 1)`
      have ht := (ih (p + 1)).sub ((ih p).mul_right (a⁻¹ * ((p + 1 : ℕ) : 𝕂)))
      convert hasSum_charlier_succ_mul ha k (ih (p + 1)) (ht.congr_fun fun x => ?_) using 1
      · by_cases hk : k = p
        · subst hk
          have hc : Commute (NormedSpace.exp a) (a⁻¹ * ((k + 1 : ℕ) : 𝕂)) :=
            (Commute.refl a).inv_right₀.exp_left.mul_right (Nat.cast_commute _ _).symm
          simp only [show k ≠ k + 1 by omega, ↓reduceIte, zero_sub, neg_neg]
          rw [mul_assoc _ (NormedSpace.exp a), hc.eq]
          simp only [← nsmul_eq_mul, ← nsmul_eq_mul', smul_mul_assoc, mul_smul_comm, smul_smul,
            ← mul_assoc, ← mul_inv_rev, ← pow_succ']
          rw [Nat.factorial_succ, mul_comm]
        · simp [hk]
      · have hc : Commute (a⁻¹ * ((p + 1 : ℕ) : 𝕂)) ((charlier a p).eval (x : 𝕂)) :=
          (commute_eval_charlier_natCast a p x).symm.inv_left₀.mul_left (Nat.cast_commute _ _)
        rw [Nat.cast_succ x, charlier_succ_eval_add_one, ← Nat.cast_succ p, hc.eq]
        noncomm_ring

end Orthogonality

section Real

open Real

/-- The products of the normalized Charlier functions `(aᵏ⁺ˣ e⁻ᵃ / (k! x!))^{1/2} cₖ(x; a)` of
degrees `k` and `p` sum to `1` if `k = p` and to `0` otherwise, for real `a > 0`. -/
private theorem hasSum_sqrt_mul_charlier_mul {a : ℝ} (ha : 0 < a) (k p : ℕ) :
    HasSum (fun x : ℕ => (√(a ^ (k + x) * exp (-a) / (k ! * x !)) * (charlier a k).eval (x : ℝ)) *
      (√(a ^ (p + x) * exp (-a) / (p ! * x !)) * (charlier a p).eval (x : ℝ)))
      (if k = p then 1 else 0) := by
  have hw (n x : ℕ) : √(a ^ (n + x) * exp (-a) / (n ! * x !)) =
      √(a ^ n / n !) * √(exp (-a)) * √(a ^ x / x !) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity), pow_add]
    congr 1
    field_simp
  have h := (hasSum_charlier_mul_charlier ha.ne' k p).mul_left
    (√(a ^ k / k !) * √(a ^ p / p !) * exp (-a))
  rw [← exp_eq_exp_ℝ] at h
  convert h using 1
  · funext x
    rw [hw, hw]
    have he := mul_self_sqrt (exp_pos (-a)).le
    have hx := mul_self_sqrt (by positivity : 0 ≤ a ^ x / x !)
    linear_combination (√(a ^ k / k !) * √(a ^ p / p !) * (charlier a k).eval (x : ℝ) *
      (charlier a p).eval (x : ℝ)) * (√(exp (-a)) * √(exp (-a)) * hx + a ^ x / x ! * he)
  · split_ifs with hkp
    · subst hkp
      rw [mul_self_sqrt (by positivity), exp_neg]
      field_simp
    · simp

/-- **Orthogonality and completeness of the Charlier polynomials.** For real `a > 0`,
`(aᵏ e⁻ᵃ / k!) ∑ₓ (aˣ / x!) cₖ(x; a) cₚ(x; a)` is `1` if `k = p` and `0` otherwise, and the
functions `x ↦ (aᵏ⁺ˣ e⁻ᵃ / (k! x!))^{1/2} cₖ(x; a)` are a Hilbert basis of `ℓ²(ℕ)`. -/
theorem charlier_orthogonality (a : ℝ) (ha : 0 < a) :
    (∀ k p : ℕ, HasSum (fun x : ℕ => a ^ k * exp (-a) / k ! *
        (a ^ x / x ! * (charlier a k).eval (x : ℝ) * (charlier a p).eval (x : ℝ)))
      (if k = p then 1 else 0)) ∧
    ∃ b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2),
      ∀ k x : ℕ, b k x = √(a ^ (k + x) * exp (-a) / (k ! * x !)) * (charlier a k).eval (x : ℝ) := by
  refine ⟨fun k p => ?_, ?_⟩
  · have h := (hasSum_charlier_mul_charlier ha.ne' k p).mul_left (a ^ k * exp (-a) / k !)
    rw [← exp_eq_exp_ℝ] at h
    convert h using 1
    split_ifs with hkp
    · rw [exp_neg]
      field_simp
    · simp
  set V : ℕ → ℕ → ℝ := fun k x => √(a ^ (k + x) * exp (-a) / (k ! * x !)) *
    (charlier a k).eval (x : ℝ) with hV
  have hV2 : ∀ k p, HasSum (fun x => V k x * V p x) (if k = p then 1 else 0) :=
    hasSum_sqrt_mul_charlier_mul ha
  -- by duality the matrix `V` is symmetric
  have hsymm (k x : ℕ) : V k x = V x k := by
    simp only [hV]
    rw [charlier_symm a k x, add_comm k x, mul_comm (k ! : ℝ)]
  let v (k : ℕ) : lp (fun _ : ℕ => ℝ) 2 :=
    ⟨V k, memℓp_gen (by simpa [sq] using (hV2 k k).summable)⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k p
    rw [lp.inner_eq_tsum]
    simpa [v, mul_comm] using (hV2 k p).tsum_eq
  refine ⟨HilbertBasis.mk hv
    ((default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).top_le_topologicalClosure_span_of_hasSum
      v fun i j => ?_), fun k x => by rw [HilbertBasis.coe_mk]; rfl⟩
  rw [orthonormal_iff_ite.1 (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).orthonormal]
  refine (hV2 i j).congr_fun fun k => ?_
  rw [real_inner_comm _ (v k), HilbertBasis.inner_default_apply,
    HilbertBasis.inner_default_apply, hsymm i, hsymm j]
  rfl

end Real

end Polynomial
