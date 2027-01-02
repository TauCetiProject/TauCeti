/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Span

/-!
# Forward differences of orbits of polynomial maps congruent to the identity

If a polynomial self-map `P` is congruent to the identity modulo `π` over a commutative ring `R`,
then `πᵐ` divides the `m`-th forward differences of any polynomial evaluated along every orbit of
`P`. This is the algebraic step of Poonen's proof of the divisibility estimate for orbits of
`p`-adic analytic maps.

## Main results

* `TauCeti.pow_dvd_fwdDiff_iter_eval_iterate`: if `π` divides `Pᵢ - Xᵢ` for every `i`, then
  `πᵐ` divides every `m`-th forward difference of `k ↦ h(Pᵏ(ω))`.

## References

* B. Poonen, *p-adic interpolation of iterates*, Bull. London Math. Soc. 46 (2014), 525–527.
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- **Poonen's divisibility estimate for polynomial maps.** If `π` divides `Pᵢ - Xᵢ` for every
`i`, then for every polynomial `h` and every starting point `ω`, `πᵐ` divides every `m`-th
forward difference of the sequence `k ↦ h(Pᵏ(ω))`. -/
theorem pow_dvd_fwdDiff_iter_eval_iterate (π : R) (P : σ → MvPolynomial σ R)
    (hP : ∀ i, C π ∣ P i - X i) (m : ℕ) (h : MvPolynomial σ R) (ω : σ → R) (j : ℕ) :
    π ^ m ∣ (fwdDiff 1)^[m] (fun k : ℕ ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) h) j := by
  induction m generalizing h j with
  | zero => simp
  | succ m ih =>
    -- `h(P) - h = π g`, since `P ≡ X` modulo `π`
    have hmem := aeval_sub_aeval_mem (I := Ideal.span {C π}) (x := P) (t := X) h
      fun i ↦ Ideal.mem_span_singleton.mpr (hP i)
    rw [aeval_X_left_apply] at hmem
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hΔ : fwdDiff 1 (fun k : ℕ ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) h) =
        π • fun k ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) g := by
      funext k
      have hk := congr_arg (eval ((fun x i ↦ eval x (P i))^[k] ω)) hg
      rw [map_sub, map_mul, eval_C] at hk
      have he : eval ((fun x i ↦ eval x (P i))^[k] ω) (aeval P h) =
          eval (fun i ↦ eval ((fun x i ↦ eval x (P i))^[k] ω) (P i)) h := by
        set y := (fun x i ↦ eval x (P i))^[k] ω
        calc
          eval y (aeval P h) = aeval y (aeval P h) :=
            (congr_fun (aeval_eq_eval (f := y)) (aeval P h)).symm
          _ = aeval (fun i ↦ aeval y (P i)) h := comp_aeval_apply P (aeval y) h
          _ = eval (fun i ↦ eval y (P i)) h := by simp only [aeval_eq_eval]
      rw [he] at hk
      rw [fwdDiff, Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul]
      exact hk
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
      pow_succ']
    exact mul_dvd_mul_left π (ih g j)

end TauCeti
