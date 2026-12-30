/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Basic

/-!
# Extremal monomials

For a word `i₁ ⋯ i_r` in the simple roots and a weight `λ`, this file defines three monomials with
the exponents `a_k = max(⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩, 0)`:

* `θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)` in Lusztig's algebra `f`;
* its image `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` in the negative half of the quantized enveloping algebra;
* `f_(i₁)^(a₁) ⋯ f_(i_r)^(a_r)` in the quantized enveloping algebra, where `fᵢ = Fᵢ Kᵢ`.

For `λ` dominant and a reduced word, the values of the last two monomials at a highest-weight vector
of weight `λ` in an integrable module are extremal vectors, in the normalizations of Lusztig and
Kashiwara, if all `qᵢ` are generic. The action on modules is in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ExtremalVector`. For `λ` dominant and the
two reduced words of the longest element of a dihedral group, the images of the monomials in `f`
under `f → U⁻` are the two sides of the quantum Verma identity.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.halfExtremalMonomial`: the monomial
  `θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)`.
* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial`: the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)`,
  the image of the first monomial under `f → U⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.normalizedExtremalMonomial`: the product
  `f_(i₁)^(a₁) ⋯ f_(i_r)^(a_r)`, the image of the second monomial under the automorphism
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv` with `Fᵢ ↦ fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.extremalExponent`: the sum `∑ₖ d_(i_k) a_k`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial_mem_range_negativeHalf`: the product
  `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` lies in the negative half.
* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial_cons`,
  `TauCeti.QuantizedEnvelopingAlgebra.normalizedExtremalMonomial_cons`: the recursions in the word.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke Math.
  J. 71 (1993), 839--858.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 5 and 39.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-! ### The monomial in the half algebra -/

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the monomial `θ_(i₁)^(a₁) ⋯ θ_(i_r)^(a_r)` in
Lusztig's algebra `f`, with `a_k = max(⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩, 0)`. -/
noncomputable def halfExtremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X) :
    List ι → Half (cartanBraiding D q) (cartanBraiding_symm D q)
  | [] => 1
  | i :: ω => quantumDividedPower (q ^ D.symmetrizer i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (D.coweight ((ω.map D.reflection).prod lam) i).toNat * halfExtremalMonomial D q lam ω

section Half

variable (D : CartanDatum ι X Y) (q : K)

@[simp]
theorem halfExtremalMonomial_nil (lam : X) : halfExtremalMonomial D q lam [] = 1 := by
  rw [halfExtremalMonomial]

theorem halfExtremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    halfExtremalMonomial D q lam (i :: ω) = quantumDividedPower (q ^ D.symmetrizer i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (D.coweight ((ω.map D.reflection).prod lam) i).toNat * halfExtremalMonomial D q lam ω := by
  rw [halfExtremalMonomial]

end Half

/-! ### The monomials in the quantized enveloping algebra -/

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` of
divided powers with `a_k = ⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩`, where a negative exponent is
replaced by zero. For `λ` dominant and `ω` reduced with product `w`, its value at a highest-weight
vector of weight `λ` in an integrable module, with all `qᵢ` generic, is the extremal vector of
weight `wλ` in Lusztig's normalization, with the generators `Fᵢ`; see `normalizedExtremalMonomial`
for the one of Kashiwara, with `fᵢ = Fᵢ Kᵢ`. -/
noncomputable def extremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X) (ω : List ι) :
    QuantizedEnvelopingAlgebra D q :=
  negativeHalf D q (halfExtremalMonomial D q lam ω)

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the product `f_(i₁)^(a₁) ⋯ f_(i_r)^(a_r)` of
divided powers of `fᵢ = Fᵢ Kᵢ`, with the exponents of `extremalMonomial`. For `λ` dominant and `ω`
reduced with product `w`, its value at a highest-weight vector `u_λ` of weight `λ` in an integrable
module, with all `qᵢ` generic, is Kashiwara's extremal vector `u_(wλ)`. -/
noncomputable def normalizedExtremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X)
    (ω : List ι) : QuantizedEnvelopingAlgebra D q :=
  kashiwaraEquiv D q (extremalMonomial D q lam ω)

/-- The sum `∑ₖ d_(i_k) a_k` over the exponents `a_k` of `extremalMonomial`, where a negative
exponent is replaced by zero. By `normalizedExtremalMonomial_smul`, for `λ` dominant and `ω` reduced
the monomial in the `fᵢ` acts on `M_λ` as this power of `q` times the monomial in the `Fᵢ`. -/
noncomputable def extremalExponent (D : CartanDatum ι X Y) (lam : X) : List ι → ℕ
  | [] => 0
  | i :: ω => D.symmetrizer i *
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat +
        extremalExponent D lam ω

variable {D : CartanDatum ι X Y} {q : K}

/-- The map `f → U⁻` sends the monomial in the `θᵢ` to the monomial in the `Fᵢ`. -/
@[simp]
theorem negativeHalf_halfExtremalMonomial (lam : X) (ω : List ι) :
    negativeHalf D q (halfExtremalMonomial D q lam ω) = extremalMonomial D q lam ω := by
  rw [extremalMonomial]

/-- The automorphism with `Fᵢ ↦ fᵢ = Fᵢ Kᵢ` sends the monomial in the `Fᵢ` to the monomial in the
`fᵢ`. -/
@[simp]
theorem kashiwaraEquiv_extremalMonomial (lam : X) (ω : List ι) :
    kashiwaraEquiv D q (extremalMonomial D q lam ω) = normalizedExtremalMonomial D q lam ω := by
  rw [normalizedExtremalMonomial]

@[simp]
theorem extremalMonomial_nil (lam : X) : extremalMonomial D q lam [] = 1 := by
  rw [extremalMonomial, halfExtremalMonomial_nil, map_one]

theorem extremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    extremalMonomial D q lam (i :: ω) = quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
        extremalMonomial D q lam ω := by
  rw [← negativeHalf_halfExtremalMonomial, halfExtremalMonomial_cons, map_mul,
    map_quantumDividedPower, negativeHalf_generator, negativeHalf_halfExtremalMonomial,
    D.weightAction_wordProd, D.coweight_def]

/-- The monomial in the `Fᵢ` lies in the negative half `U⁻`. -/
theorem extremalMonomial_mem_range_negativeHalf (lam : X) (ω : List ι) :
    extremalMonomial D q lam ω ∈ (negativeHalf D q).range := by
  rw [← negativeHalf_halfExtremalMonomial]
  exact (negativeHalf D q).mem_range_self _

@[simp]
theorem normalizedExtremalMonomial_nil (lam : X) : normalizedExtremalMonomial D q lam [] = 1 := by
  rw [← kashiwaraEquiv_extremalMonomial, extremalMonomial_nil, map_one]

/-- The recursion for the monomials in the `fᵢ`, for every weight and every word. For `λ` dominant
and `i ω` reduced, with `w` the product of `ω`, it gives Kashiwara's recursion
`u_(sᵢwλ) = fᵢ^(⟨wλ, hᵢ⟩) u_(wλ)` for the extremal vectors: apply both sides to a highest-weight
vector of weight `λ` in an integrable module, with all `qᵢ` generic. -/
theorem normalizedExtremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    normalizedExtremalMonomial D q lam (i :: ω) =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i)
        (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
          normalizedExtremalMonomial D q lam ω := by
  rw [← kashiwaraEquiv_extremalMonomial, extremalMonomial_cons, map_mul, map_quantumDividedPower,
    kashiwaraEquiv_f, kashiwaraEquiv_extremalMonomial]

@[simp]
theorem extremalExponent_nil (lam : X) : extremalExponent D lam [] = 0 := by
  rw [extremalExponent]

theorem extremalExponent_cons (lam : X) (i : ι) (ω : List ι) :
    extremalExponent D lam (i :: ω) = D.symmetrizer i *
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat +
        extremalExponent D lam ω := by
  rw [extremalExponent]

end TauCeti.QuantizedEnvelopingAlgebra
