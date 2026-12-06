/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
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
  `∑ᵢ fᵢ(a) gᵢ(h) ≥ 0` for all `a, h ∈ I`, then `Tr ∑ᵢ fᵢ(A) gᵢ(B) ≥ 0` whenever the spectra of
  `A` and `B` lie in `I`.
* **Klein's inequality with a derivative** (`TauCeti.re_trace_mul_cfc_deriv_le`): for `f`
  convex on `I` with derivative `f'` within `I` at every point of `I`,
  `Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`. It is the generalized Klein inequality for the four
  pairs `(f, 1)`, `(1, -f)`, `(-id, f')`, `(1, id · f')`, by the supporting-line inequality
  `f(h) + (a - h) f'(h) ≤ f(a)` (`ConvexOn.add_le_of_hasFDerivWithinAt`).

Klein's inequality for the relative entropy, `Tr ρ - Tr σ ≤ D(ρ ‖ σ)`, and its equality case are
`Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy` and
`Matrix.PosSemidef.relativeEntropy_eq_iff` in `TauCeti.Analysis.Matrix.Entropy`.

## Main results

* `TauCeti.re_trace_sum_cfc_mul_cfc_nonneg`: the generalized Klein inequality.
* `TauCeti.re_trace_mul_cfc_deriv_le`: Klein's inequality with a derivative.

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
open scoped InnerProductSpace

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

namespace TauCeti

/-- **The generalized Klein inequality.** If `∑ᵢ fᵢ(a) gᵢ(h) ≥ 0` for all `a, h ∈ I`, then
`Tr ∑ᵢ fᵢ(A) gᵢ(B) ≥ 0` for matrices `A`, `B` with spectra in `I`. If `A` or `B` is not
Hermitian, the functional calculus of it is `0` by convention and the trace is `0`. -/
theorem re_trace_sum_cfc_mul_cfc_nonneg {κ : Type*} [Fintype κ] {f g : κ → ℝ → ℝ} {I : Set ℝ}
    (hfg : ∀ a ∈ I, ∀ h ∈ I, 0 ≤ ∑ i, f i a * g i h) {A B : Matrix ι ι 𝕜}
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) :
    0 ≤ RCLike.re (∑ i, cfc (f i) A * cfc (g i) B).trace := by
  by_cases hA : A.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate A (mt isHermitian_iff_isSelfAdjoint.2 hA)]
  by_cases hB : B.IsHermitian
  swap
  · simp [cfc_apply_of_not_predicate B (mt isHermitian_iff_isSelfAdjoint.2 hB)]
  simp only [trace_sum, map_sum, hA.re_trace_cfc_mul_cfc hB]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_nonneg (hfg _ (hAI (hA.eigenvalues_mem_spectrum_real j)) _
    (hBI (hB.eigenvalues_mem_spectrum_real k))) (by positivity)

/-- **Klein's inequality with a derivative.** For `f` convex on `I` with derivative `f'` within
`I` at every point of `I`, and Hermitian `A`, `B` with spectra in `I`,
`Tr ((A - B) f'(B)) ≤ Tr (f(A) - f(B))`. -/
theorem re_trace_mul_cfc_deriv_le {f f' : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    (hd : ∀ x ∈ I, HasDerivWithinAt f (f' x) I x) {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) :
    RCLike.re ((A - B) * cfc f' B).trace ≤ RCLike.re (cfc f A - cfc f B).trace := by
  have key := re_trace_sum_cfc_mul_cfc_nonneg (A := A) (B := B)
    (f := ![f, fun _ ↦ 1, fun x ↦ -x, fun _ ↦ 1]) (g := ![fun _ ↦ 1, fun x ↦ -f x, f',
      fun x ↦ x * f' x]) (I := I) (fun a ha h hh ↦ by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        -- The supporting-line inequality `f(h) + (a - h) f'(h) ≤ f(a)`.
        have hsup := hf.add_le_of_hasFDerivWithinAt hh ha (hd h hh).hasFDerivWithinAt
        rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hsup
        linarith) hAI hBI
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at key
  rw [cfc_const_one ℝ A hA.isSelfAdjoint, cfc_const_one ℝ B hB.isSelfAdjoint,
    cfc_neg_id A hA.isSelfAdjoint, cfc_neg f B, ← hB.mul_cfc] at key
  rw [sub_mul, trace_sub, map_sub, trace_sub, map_sub]
  simp only [mul_one, one_mul, neg_mul, trace_add, trace_neg, map_add, map_neg] at key
  linarith

end TauCeti
