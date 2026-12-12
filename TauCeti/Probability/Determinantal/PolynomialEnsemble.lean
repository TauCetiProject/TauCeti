/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Ensemble
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Determinantal ensembles of polynomials times a weight

An orthogonal polynomial ensemble is the finite determinantal ensemble of functions
`φᵢ(x) = pᵢ(x) g(x)`, `i < n`, where `pᵢ` is a polynomial of degree at most `i` and `g` is the
square root of a weight. Since the coefficient of `xʲ` in `pᵢ` vanishes for `j > i`, the evaluation
determinant reduces to a Vandermonde determinant
(`Matrix.det_of_eval_mul_eq_prod_coeff_mul_det_vandermonde`):

`det [pᵢ(xⱼ) g(xⱼ)] = ∏ᵢ cᵢ ∏ⱼ g(xⱼ) ∏_{i<j} (xⱼ - xᵢ)`,

where `cᵢ` is the coefficient of `xⁱ` in `pᵢ`. So the determinantal density
`|det [φᵢ(xⱼ)]|² / n!` is `|∏ᵢ cᵢ|² ∏ⱼ |g(xⱼ)|² ∏_{i<j} |xᵢ - xⱼ|² / n!`: up to a constant, the
weight `∏ⱼ |g(xⱼ)|²` times the squared Vandermonde determinant, the eigenvalue density of the
classical unitary ensembles (Anderson–Guionnet–Zeitouni, Lemma 3.2.2 and its proof). The
scalars are real or complex (`RCLike`), so particles on the line and in the plane are covered.

## Main results

* `TauCeti.determinantalDensity_eval_mul`: the determinantal density of the functions
  `pᵢ(x) g(x)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.2.1, Lemma 3.2.2.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped Nat

namespace TauCeti

variable {n : ℕ}

/-- **The determinantal density of polynomials times a weight**: if `pᵢ` has degree at most `i`,
the density of the functions `pᵢ(x) g(x)` is `|∏ᵢ cᵢ|² ∏ⱼ |g(xⱼ)|² |det V(x)|² / n!`, where `cᵢ`
is the coefficient of `xⁱ` in `pᵢ`. -/
theorem determinantalDensity_eval_mul {𝕜 : Type*} [RCLike 𝕜] (p : Fin n → 𝕜[X])
    (hp : ∀ i, (p i).natDegree ≤ i) (g : 𝕜 → 𝕜) (x : Fin n → 𝕜) :
    determinantalDensity (fun i y ↦ (p i).eval y * g y) x =
      ‖∏ i, (p i).coeff i‖ ^ 2 * (∏ j, ‖g (x j)‖ ^ 2) * ‖det (vandermonde x)‖ ^ 2 / n ! := by
  rw [determinantalDensity_def, det_of_eval_mul_eq_prod_coeff_mul_det_vandermonde p hp,
    Fintype.card_fin, norm_mul, norm_mul, norm_prod _ fun j ↦ g (x j), mul_pow, mul_pow,
    Finset.prod_pow]

end TauCeti
