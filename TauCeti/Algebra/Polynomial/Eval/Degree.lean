/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial evaluation and degree

Substituting `C q * X` for the variable of a polynomial scales coefficients by powers of `q` and
scales the evaluation point by `f q` when the evaluation point commutes with `f q`:

* `Polynomial.monomial_comp_C_mul_X`: `(monomial n a).comp (C q * X) = monomial n (a * q ^ n)`.
  This is the monomial case of Mathlib's `Polynomial.comp_C_mul_X_coeff`, stated as an equality of
  polynomials so that it can be used to rewrite monomials directly.
* `Polynomial.comp_C_mul_X_eq_C_mul_iff`: `f(a X) = b f(X)` in terms of coefficients.
* `Polynomial.coeff_aeval_C_mul_X_mapAlgHom`: applying an algebra homomorphism `f` coefficientwise
  and then substituting `X ↦ a X` acts on the `n`-th coefficient by `c ↦ aⁿ f(c)`.
* `Polynomial.eval₂_comp_C_mul_X_of_pow_eq`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f β'`
  whenever `β' ^ n = f (c ^ n) * β ^ n` for all `n`.
* `Polynomial.eval₂_comp_C_mul_X`: `(Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β)` whenever
  `f c` commutes with `β`.

Equality of weighted power sums through degree `n - 1` also implies equality of weighted
evaluations of any polynomial of natural degree less than `n`, and a polynomial of natural degree
at most two is evaluated by its first three coefficients (`Polynomial.eval_eq_of_natDegree_le_two`).

Over a field with `2 ≠ 0`, every polynomial `h` of natural degree at most one satisfies
`e ^ 2 = h.eval e ^ 2` for some `e`. Cassels' lemma uses this fact
(`Polynomial.exists_sq_eq_eval_sq_of_natDegree_le_one`).

## Provenance

`Polynomial.eval₂_comp_C_mul_X` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/PadicHodge/Characters.lean`
(`New.GaloisRep.eval₂_comp_C_mul_X`).
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Rescaling the variable of a monomial: `(a Xⁿ)(qX) = a qⁿ Xⁿ`. -/
theorem monomial_comp_C_mul_X (q a : R) (n : ℕ) :
    (monomial n a).comp (C q * X) = monomial n (a * q ^ n) := by
  ext k
  simp only [comp_C_mul_X_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- The homogeneity condition `f(a X) = b f(X)` in terms of coefficients: `fₙ aⁿ = b fₙ` for
every `n`. -/
theorem comp_C_mul_X_eq_C_mul_iff {a b : R} {f : R[X]} :
    f.comp (C a * X) = C b * f ↔ ∀ n, f.coeff n * a ^ n = b * f.coeff n := by
  simp [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]

/-- Applying an algebra homomorphism `f` coefficientwise and then substituting `X ↦ a X` acts on
the `n`-th coefficient by `c ↦ aⁿ f(c)`. -/
theorem coeff_aeval_C_mul_X_mapAlgHom {R A B : Type*} [CommSemiring R] [Semiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (a : B) (p : A[X]) (n : ℕ) :
    (aeval (C a * X) (mapAlgHom f p)).coeff n = a ^ n * f (p.coeff n) := by
  rw [← comp_eq_aeval, comp_C_mul_X_coeff, coe_mapAlgHom, coeff_map, mul_comm,
    AlgHom.coe_toRingHom]

/-- Evaluating `Q.comp (C c * X)` at `β` equals evaluating `Q` at `β'` whenever the powers of `β'`
satisfy `β' ^ n = f (c ^ n) * β ^ n` for all `n`. -/
theorem eval₂_comp_C_mul_X_of_pow_eq {S : Type*} [Semiring S] {f : R →+* S} {β β' : S} {c : R}
    (hpow : ∀ n : ℕ, β' ^ n = f (c ^ n) * β ^ n) (Q : R[X]) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f β' := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, eval₂_add, hp, hq]
  | monomial n a =>
    rw [monomial_comp_C_mul_X]
    simp [hpow n, mul_assoc]

/-- Evaluating `Q.comp (C c * X)` at an element `β` that commutes with `f c` equals evaluating `Q`
at `f c * β`. -/
theorem eval₂_comp_C_mul_X {S : Type*} [Semiring S] {f : R →+* S} {β : S} {c : R}
    (hcomm : Commute (f c) β) (Q : R[X]) :
    (Q.comp (C c * X)).eval₂ f β = Q.eval₂ f (f c * β) :=
  eval₂_comp_C_mul_X_of_pow_eq (fun n ↦ by rw [hcomm.mul_pow, map_pow]) Q

/-- A polynomial of natural degree at most two is evaluated by its first three coefficients:
`p(z) = p₀ + p₁ z + p₂ z²`. -/
theorem eval_eq_of_natDegree_le_two {p : R[X]} (hp : p.natDegree ≤ 2) (z : R) :
    p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
  rw [eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

open Finset in
/-- If two weighted power sums `∑ᵢ cᵢ zᵢ ^ k` and `∑ⱼ dⱼ wⱼ ^ k` agree for every `k < n`, then
`∑ᵢ cᵢ f (zᵢ) = ∑ⱼ dⱼ f (wⱼ)` for every polynomial `f` of natural degree less than `n`. -/
theorem sum_mul_eval_eq_of_sum_mul_pow_eq {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] {z c : ι → R} {w d : κ → R} {n : ℕ}
    (h : ∀ k < n, ∑ i, c i * z i ^ k = ∑ j, d j * w j ^ k) {f : R[X]} (hf : f.natDegree < n) :
    ∑ i, c i * f.eval (z i) = ∑ j, d j * f.eval (w j) := by
  simp only [eval_eq_sum_range' hf, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_left_comm (c _), mul_left_comm (d _), ← Finset.mul_sum,
    h k (Finset.mem_range.mp hk)]

/-- An affine polynomial over a field of characteristic different from two takes the
value `e` or `-e` at some point `e`. -/
theorem exists_sq_eq_eval_sq_of_natDegree_le_one {F : Type*} [Field F]
    (hF : (2 : F) ≠ 0) {h : F[X]}
    (hdeg : h.natDegree ≤ 1) : ∃ e : F, e ^ 2 = h.eval e ^ 2 := by
  rw [eq_X_add_C_of_natDegree_le_one hdeg]
  set c := h.coeff 1
  set d := h.coeff 0
  simp only [eval_add, eval_mul, eval_C, eval_X]
  -- The difference of the squares is `((1 - c) e - d) ((1 + c) e + d)`.
  by_cases hc : 1 - c = 0
  · have hc' : 1 + c ≠ 0 := fun h0 ↦ hF (by linear_combination hc + h0)
    refine ⟨-d / (1 + c), ?_⟩
    linear_combination ((1 - c) * (-d / (1 + c)) - d) * mul_div_cancel₀ (-d) hc'
  · refine ⟨d / (1 - c), ?_⟩
    linear_combination ((1 + c) * (d / (1 - c)) + d) * mul_div_cancel₀ d hc

end Polynomial
