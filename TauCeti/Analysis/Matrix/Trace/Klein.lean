/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Convex.Strong

/-!
# Klein-type trace inequalities

For Hermitian matrices `A` and `B` over `𝕜 = ℝ, ℂ` with eigenpairs `(aⱼ, uⱼ)` and `(bₖ, vₖ)`,
the trace of a product of functions of `A` and of `B` is the double sum
`Tr f(A) g(B) = ∑ⱼ,ₖ f(aⱼ) g(bₖ) |⟨uⱼ, vₖ⟩|²`
(`Matrix.IsHermitian.re_trace_cfc_mul_cfc`). Scalar inequalities between functions of two
variables therefore lift to trace inequalities.

* **The generalized Klein inequality** (`TauCeti.re_trace_sum_cfc_mul_cfc_nonneg`): if
  `∑ i ∈ s, fᵢ(a) gᵢ(h) ≥ 0` for `a ∈ spectrum ℝ A` and `h ∈ spectrum ℝ B`, then
  `Tr (∑ i ∈ s, fᵢ(A) gᵢ(B)) ≥ 0`. This is in `TauCeti.Analysis.Matrix.FunctionalCalculus`.
* **Klein's inequality with a derivative** (`ConvexOn.re_trace_mul_cfc_deriv_le`): for `f`
  convex on `I`, Hermitian `A` and `B` with both spectra in `I`, and derivative `f'` within `I`
  at every point of the spectrum of `B`,
  `Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`. It is the generalized Klein inequality for the four
  pairs `(f, 1)`, `(1, -f)`, `(-id, f')`, `(1, id · f')`, by the supporting-line inequality
  `f(h) + (a - h) f'(h) ≤ f(a)` (`ConvexOn.add_le_of_hasFDerivWithinAt`).

For positive semidefinite `ρ` and `σ`, Klein's inequality for the relative entropy,
`Tr ρ - Tr σ ≤ D(ρ ‖ σ)`, and its equality case are
`Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy` and
`Matrix.PosSemidef.relativeEntropy_eq_re_trace_sub_trace_iff` in `TauCeti.Analysis.Matrix.Entropy`.

## Main results

* `ConvexOn.re_trace_mul_cfc_deriv_le`: Klein's inequality with a derivative.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Found. Trends Mach.
  Learn. **8** (2015), Proposition 8.3.4 (p. 182).
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Problem IX.8.13, (IX.64) (p. 281).
* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed.,
  Springer (1997), Lemma 6.2.21 (p. 268).
* I. Bengtsson, K. Zyczkowski, *Geometry of Quantum States: An Introduction to Quantum
  Entanglement*, 2nd ed., Cambridge University Press (2017), (13.8) (p. 358).
-/

public section

open Matrix

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

namespace ConvexOn

/-- **Klein's inequality with a derivative.** For `f` convex on `I` with derivative `f'` within
`I` at every point of the spectrum of `B`, and Hermitian `A`, `B` with spectra in `I`,
`Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`. -/
theorem re_trace_mul_cfc_deriv_le {f f' : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {A B : Matrix ι ι 𝕜} (hd : ∀ x ∈ spectrum ℝ B, HasDerivWithinAt f (f' x) I x)
    (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) :
    RCLike.re ((A - B) * cfc f' B).trace ≤ RCLike.re (cfc f A - cfc f B).trace := by
  have key := TauCeti.re_trace_sum_cfc_mul_cfc_nonneg (s := Finset.univ) (A := A) (B := B)
    (f := ![f, fun _ ↦ 1, fun x ↦ -x, fun _ ↦ 1]) (g := ![fun _ ↦ 1, fun x ↦ -f x, f',
      fun x ↦ x * f' x]) (fun a ha h hh ↦ by
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, cons_val', cons_val_fin_one,
          Fin.sum_univ_four, Fin.isValue, cons_val_zero, mul_one, cons_val_one, mul_neg,
          one_mul, cons_val_two, tail_cons, head_cons, neg_mul, cons_val_three, head_fin_const]
        -- The supporting-line inequality `f(h) + (a - h) f'(h) ≤ f(a)`.
        have hsup := hf.add_le_of_hasFDerivWithinAt (hBI hh) (hAI ha) (hd h hh).hasFDerivWithinAt
        rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hsup
        linarith)
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, cons_val', cons_val_fin_one,
    Fin.sum_univ_four, Fin.isValue, cons_val_zero, cfc_const_one ℝ B hB.isSelfAdjoint,
    mul_one, cons_val_one, cfc_const_one ℝ A hA.isSelfAdjoint, cfc_neg f B, mul_neg,
    one_mul, cons_val_two, tail_cons, head_cons, cfc_neg_id A hA.isSelfAdjoint, neg_mul,
    cons_val_three, head_fin_const, ← hB.mul_cfc, trace_add, trace_neg, map_add, map_neg] at key
  simp only [sub_mul, trace_sub, map_sub]
  linarith

end ConvexOn
