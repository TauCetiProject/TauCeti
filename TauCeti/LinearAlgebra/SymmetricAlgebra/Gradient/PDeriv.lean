/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# The gradient of a symmetric tensor as a polynomial on the dual module

Let `M` be a module over a commutative semiring `R`. Every element `p : SymmetricAlgebra R M`
defines a polynomial function on the dual module `Module.Dual R M` via
`ξ ↦ SymmetricAlgebra.lift ξ p`. The formal gradient of the symmetric tensor `p`, evaluated at `ξ`,
is the vector `SymmetricAlgebra.gradient ξ p` of `M`, defined in
`TauCeti.LinearAlgebra.SymmetricAlgebra.Gradient.Basic` together with its calculation rules. It
depends on `p` itself and not only on the values of the function. It is natural in `M`
(`SymmetricAlgebra.gradient_map`).

Pairing `gradient ξ p` with any linear form `η : Module.Dual R M` recovers the directional
derivative `SymmetricAlgebra.lift ξ (SymmetricAlgebra.pderiv η p)`. In the coordinates of a finite
basis `b`, `gradient ξ p` agrees with the partial-derivative coordinate sum
`∑ i, (∂ᵢ P)(ξ(b₁), …, ξ(bₙ)) • bᵢ` (`SymmetricAlgebra.gradient_eq_sum`).

## Main results

* `SymmetricAlgebra.apply_gradient`: for every `η : Module.Dual R M`,
  `η (gradient ξ p) = SymmetricAlgebra.lift ξ (SymmetricAlgebra.pderiv η p)`.
* `SymmetricAlgebra.apply_gradient_self_of_mem_homogeneousSubmodule`: Euler's identity
  `ξ (gradient ξ p) = n • SymmetricAlgebra.lift ξ p` for homogeneous `p` of degree `n`.
* `SymmetricAlgebra.gradient_eq_sum`: coordinate expansion of `gradient ξ p` in a finite basis.

## References

* N. Bourbaki, *Algebra*, Chapters 1–3, Springer (1989), Chapter III, §6 (symmetric algebras and
  polynomial functions on the dual).
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Springer
  (1999), §10.1 (functional derivatives of polynomial functions on `𝔤*`).
-/

public section

namespace SymmetricAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Coordinate-free pairing formula.** Every linear form `η : Module.Dual R M` pairs with
`gradient ξ p` to give the directional derivative `SymmetricAlgebra.pderiv η p` evaluated at `ξ`. -/
theorem apply_gradient (p : SymmetricAlgebra R M) (ξ η : Module.Dual R M) :
    η (gradient ξ p) = lift ξ (pderiv η p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp
  | mul a b ha hb => simp [Derivation.leibniz, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- **Euler's homogeneous identity for `gradient`.** Pairing the gradient at `ξ` of a
homogeneous symmetric tensor of degree `n` with `ξ` itself recovers
`n • SymmetricAlgebra.lift ξ p`. -/
theorem apply_gradient_self_of_mem_homogeneousSubmodule
    {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) (ξ : Module.Dual R M) :
    ξ (gradient ξ p) = n • lift ξ p := by
  simpa [nsmul_eq_mul] using
    (ξ.comp (gradient ξ)).apply_eq_mul_of_mem_homogeneousSubmodule (lift ξ)
      (by simp) (fun a b ↦ by simp [smul_eq_mul]) (c := 1) (fun x ↦ by simp) hp

/-- The `i`-th coordinate of `gradient ξ p` is the partial derivative along `b.coord i`
evaluated at `ξ`. -/
@[simp]
theorem _root_.Module.Basis.repr_gradient {ι : Type*} (b : Module.Basis ι R M)
    (p : SymmetricAlgebra R M) (ξ : Module.Dual R M) (i : ι) :
    b.repr (gradient ξ p) i = lift ξ (pderiv (b.coord i) p) :=
  apply_gradient p ξ (b.coord i)

/-- **Coordinate expansion of `gradient`.** In a finite basis `b`, `gradient ξ p` is the
partial-derivative sum `∑ i, (∂ᵢ P)(ξ(b₁), …, ξ(bₙ)) • bᵢ`. -/
theorem gradient_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M)
    (p : SymmetricAlgebra R M) (ξ : Module.Dual R M) :
    gradient ξ p =
      ∑ i, MvPolynomial.eval (fun j ↦ ξ (b j))
          (MvPolynomial.pderiv i (equivMvPolynomial b p)) • b i := by
  classical
  refine b.ext_elem fun i ↦ ?_
  simp [← equivMvPolynomial_pderiv_coord, ← b.lift_apply_eq_eval_equivMvPolynomial,
    Finsupp.single_apply]

end SymmetricAlgebra
