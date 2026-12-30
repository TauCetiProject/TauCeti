/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

/-!
# Multivariate polynomial twists

For exponents `h_j(g) ∈ ℤ/q`, the polynomial twist is the product of `(1 + X_j)` raised to the
natural representatives `ZMod.val (h_j(g))`. Evaluating these polynomials gives the products of
specialized factors used in polynomial families of characters.
-/

public section

noncomputable section

namespace TauCeti

variable {G : Type*} {O : Type*} [CommSemiring O] {σ : Type*} [Fintype σ] {q : ℕ}

/-- **The polynomial twist** `ψ_X(g) = ∏_j (1 + X_j)^(h_j(g))` in `O[X_j : j ∈ σ]`, with the
exponents `h_j(g) ∈ ℤ/q` read through `ZMod.val`: in `[0, q)` when `q > 0`, and as the absolute
value of the integer `h_j(g)` when `q = 0`. Specialising `X_j` to `ζ_j - 1` gives
`g ↦ ∏_j ζ_j^(h_j(g))` (`TauCeti.eval₂_sub_one_polynomialTwist`); when `q > 0`, the `ζ_j` are
`q`-th roots of unity and the `h_j` are homomorphisms, this is a character of `G`. -/
def polynomialTwist (h : σ → G → ZMod q) (g : G) : MvPolynomial σ O :=
  ∏ j, (1 + MvPolynomial.X j) ^ (h j g).val

/-- The polynomial twist is the product of the shifted variables raised to their exponents. -/
theorem polynomialTwist_def (h : σ → G → ZMod q) (g : G) :
    polynomialTwist (O := O) h g = ∏ j, (1 + MvPolynomial.X j) ^ (h j g).val := (rfl)

/-- The specialisation of the polynomial twist at a point `x` over `e : O → O'` is
`∏_j (1 + x_j)^(h_j(g))`. -/
@[simp]
theorem eval₂_polynomialTwist {O' : Type*} [CommSemiring O'] (e : O →+* O') (x : σ → O')
    (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.eval₂ e x (polynomialTwist h g) = ∏ j, (1 + x j) ^ (h j g).val := by
  simp [polynomialTwist, MvPolynomial.eval₂_prod]

/-- At a point `x` over the coefficient semiring, the polynomial twist evaluates to
`∏_j (1 + x_j)^(h_j(g))`. -/
@[simp]
theorem eval_polynomialTwist (x : σ → O) (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.eval x (polynomialTwist h g) = ∏ j, (1 + x j) ^ (h j g).val := by
  simpa only [MvPolynomial.eval₂_id] using eval₂_polynomialTwist (RingHom.id O) x h g

/-- At a point `x` over an algebra of the coefficient semiring, the polynomial twist evaluates
with the algebra map to `∏_j (1 + x_j)^(h_j(g))`. -/
@[simp]
theorem aeval_polynomialTwist {O' : Type*} [CommSemiring O'] [Algebra O O'] (x : σ → O')
    (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.aeval (R := O) x (polynomialTwist h g) = ∏ j, (1 + x j) ^ (h j g).val := by
  rw [MvPolynomial.aeval_def, eval₂_polynomialTwist]

/-- The polynomial twist is `1` at an element where all the `h_j` vanish. -/
theorem polynomialTwist_eq_one {h : σ → G → ZMod q} {g : G} (hg : ∀ j, h j g = 0) :
    polynomialTwist (O := O) h g = 1 := by
  simp [polynomialTwist, hg]

/-- At `X_j = ζ_j - 1` the polynomial twist is the product `∏_j ζ_j^(h_j(g))`. -/
theorem eval₂_sub_one_polynomialTwist {O' : Type*} [CommRing O'] (e : O →+* O')
    (ζ : σ → O') (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.eval₂ e (fun j ↦ ζ j - 1) (polynomialTwist h g) = ∏ j, ζ j ^ (h j g).val := by
  simp

end TauCeti
