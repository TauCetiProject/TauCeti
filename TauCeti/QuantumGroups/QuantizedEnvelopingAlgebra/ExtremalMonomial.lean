/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic

/-!
# Extremal monomials in the half algebra

For a word `i₁ ⋯ i_r` in the simple roots and a weight `λ`, this file defines the monomial
`θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)` in Lusztig's algebra `f`, with the exponents
`a_k = max(⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩, 0)`. For `λ` dominant and a reduced word, its image
in the negative half of the quantized enveloping algebra, applied to a highest-weight vector of
weight `λ` in an integrable module, gives an extremal vector, if all `qᵢ` are generic. For `λ`
dominant and the two reduced words of the longest element of a dihedral group, the images are the
two sides of the quantum Verma identity.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.halfExtremalMonomial`: the monomial
  `θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 5 and 39.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the monomial `θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)` in
Lusztig's algebra `f`, with `a_k = max(⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩, 0)`. -/
noncomputable def halfExtremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X) :
    List ι → Half (cartanBraiding D q) (cartanBraiding_symm D q)
  | [] => 1
  | i :: ω => quantumDividedPower (q ^ D.symmetrizer i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (D.coweight ((ω.map D.reflection).prod lam) i).toNat * halfExtremalMonomial D q lam ω

variable (D : CartanDatum ι X Y) (q : K)

@[simp]
theorem halfExtremalMonomial_nil (lam : X) : halfExtremalMonomial D q lam [] = 1 := by
  rw [halfExtremalMonomial]

theorem halfExtremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    halfExtremalMonomial D q lam (i :: ω) = quantumDividedPower (q ^ D.symmetrizer i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (D.coweight ((ω.map D.reflection).prod lam) i).toNat * halfExtremalMonomial D q lam ω := by
  rw [halfExtremalMonomial]

end TauCeti.QuantizedEnvelopingAlgebra
