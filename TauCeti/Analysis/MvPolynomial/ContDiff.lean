/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multivariate polynomials of `C^n` functions are `C^n`

If `f i` is `C^n` for every variable `i`, then so is `x ↦ p(f x)` for every multivariate polynomial
`p`, with coefficients in any commutative semiring acting on the normed algebra of values: it is
built from the `f i` and constants by sums and products. These are the `C^n` counterparts of
Mathlib's `AnalyticAt.aeval_mvPolynomial`.
-/

public section

open MvPolynomial

variable {𝕜 E B A σ : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedCommRing B] [NormedAlgebra 𝕜 B] [CommSemiring A] [Algebra A B] {n : WithTop ℕ∞}
  {f : E → σ → B} {s : Set E} {x : E}

theorem ContDiffWithinAt.aeval_mvPolynomial (hf : ∀ i, ContDiffWithinAt 𝕜 n (f · i) s x)
    (p : MvPolynomial σ A) : ContDiffWithinAt 𝕜 n (fun y ↦ aeval (f y) p) s x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using contDiffWithinAt_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.mul (hf i)

theorem ContDiffAt.aeval_mvPolynomial (hf : ∀ i, ContDiffAt 𝕜 n (f · i) x)
    (p : MvPolynomial σ A) : ContDiffAt 𝕜 n (fun y ↦ aeval (f y) p) x :=
  ContDiffWithinAt.aeval_mvPolynomial hf p

theorem ContDiffOn.aeval_mvPolynomial (hf : ∀ i, ContDiffOn 𝕜 n (f · i) s)
    (p : MvPolynomial σ A) : ContDiffOn 𝕜 n (fun y ↦ aeval (f y) p) s :=
  fun x hx ↦ .aeval_mvPolynomial (fun i ↦ hf i x hx) p

theorem ContDiff.aeval_mvPolynomial (hf : ∀ i, ContDiff 𝕜 n (f · i)) (p : MvPolynomial σ A) :
    ContDiff 𝕜 n fun y ↦ aeval (f y) p :=
  contDiff_iff_contDiffAt.2 fun _ ↦ .aeval_mvPolynomial (fun i ↦ (hf i).contDiffAt) p
