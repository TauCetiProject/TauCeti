/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.Kummer.Monomial

import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.Kummer.Capelli

/-!
# Kummer independence after adjoining a root of unity of prime-power order

Let `q` be a prime and `K` a field containing a primitive `q ^ u`-th root of unity `ζ`, with
`u ≠ 1` if `q = 2`. Let `x₁, …, xₙ` be elements of an extension `L` whose `q`-th powers lie in
`K`, and let `x₀` be a `q`-th root of `ζ ^ k d ^ q` for some `d ∈ K`. Suppose the Kummer condition
`[K(x₀, x₁, …, xₙ) : K] = q ^ (n + 1)`. If `ω ∈ L` is a `q ^ m`-th root of `ζ`, then the `xⱼ`
stay independent over `K(ω)`: `[K(ω)(x₁, …, xₙ) : K(ω)] = qⁿ`. Consequently, for every `N`
prime to `q`, the reduced monomials `∏ (xⱼ ^ N) ^ rⱼ` with `0 ≤ rⱼ < q` are linearly independent
over `K(ω)`.

The argument is Yu's. Put `K' = K(x₁, …, xₙ)`. The Kummer condition makes `X ^ q - x₀ ^ q`
irreducible over `K'` (`TauCeti.irreducible_X_pow_sub_C_of_finrank_adjoin_insert_eq`), so `ζ` is
not a `q`-th power in `K'`. Hence `X ^ (q ^ m) - ζ` is irreducible over `K'`
(`IsPrimitiveRoot.irreducible_X_pow_prime_pow_sub_C`). Since the minimal
polynomial of `ω` over `K'` thus comes from `K`, the fields `K(ω)` and `K'` are linearly disjoint
over `K` (`IntermediateField.linearDisjoint_adjoin_simple_of_minpoly_mem_lifts`), so
`[K(ω) K' : K(ω)] = [K' : K]`.

In Yu's `p`-adic method for linear forms in logarithms, `ζ = α₀ ^ (p ^ v)` is the primitive
`q ^ u`-th root of unity of `K`, `x₀` is a `q`-th root of the root of unity `α₀` of order
`p ^ v q ^ u`, the `xⱼ` are `q`-th roots of the `αⱼ`, and `ω` is the root of unity `ξ ^ G₁` of
`q`-power order. Choosing `k` with `p ^ v k ≡ 1 (mod q ^ u)` writes `α₀ = ζ ^ k d ^ q` with `d`
an integer power of `α₀`, which is the shape required of `x₀ ^ q`. The result is the Kummer
independence over `K(ξ ^ G₁)` that separates the support classes in his main induction.

## Main results

* `TauCeti.finrank_adjoin_range_eq_pow_of_pow_eq_primitiveRoot`: Yu's degree identity (2.97),
  `[K(ω)(x₁, …, xₙ) : K(ω)] = qⁿ`.
* `TauCeti.linearIndependent_prod_pow_pow_of_pow_eq_primitiveRoot`: Yu's independence (2.110) of
  the reduced monomials in the `xⱼ ^ N` over `K(ω)`, for `N` prime to `q`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2,
  (2.15), the proof of Lemma 2.5, (2.97)–(2.100) and (2.110).
-/

public section

open Module Polynomial IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {ι : Type*} [Fintype ι] {q : ℕ}

/-- **Yu's degree identity (2.97).** Let `q` be a prime and `ζ ∈ K` a primitive `q ^ u`-th root
of unity, with `u ≠ 1` if `q = 2`. Let the `q`-th powers of `x₁, …, xₙ ∈ L` lie in
`K`, let `x₀ ^ q = ζ ^ k d ^ q` with `d ∈ K`, and assume the Kummer condition
`[K(x₀, x₁, …, xₙ) : K] = q ^ (n + 1)`. Then for every `q ^ m`-th root `ω ∈ L` of `ζ`,
`[K(ω)(x₁, …, xₙ) : K(ω)] = qⁿ`. -/
theorem finrank_adjoin_range_eq_pow_of_pow_eq_primitiveRoot (hq : q.Prime) {u : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q ^ u)) (hu2 : q = 2 → u ≠ 1) {x : ι → L}
    (hx : ∀ j, ∃ a : K, algebraMap K L a = x j ^ q) {x₀ : L} {k : ℕ} {d : K}
    (hx₀ : algebraMap K L (ζ ^ k * d ^ q) = x₀ ^ q)
    (hdeg : finrank K (adjoin K (insert x₀ (Set.range x))) = q ^ (Fintype.card ι + 1))
    {ω : L} {m : ℕ} (hω : ω ^ q ^ m = algebraMap K L ζ) :
    finrank K⟮ω⟯ (adjoin K⟮ω⟯ (Set.range x)) = q ^ Fintype.card ι := by
  have hK' := finrank_adjoin_range_eq_pow_of_finrank_adjoin_insert_eq hq.ne_zero hx hx₀ hdeg
  have hirr₀ := irreducible_X_pow_sub_C_of_finrank_adjoin_insert_eq hq.ne_zero hx hx₀ hdeg
  set K' := adjoin K (Set.range x)
  -- `ζ` is not a `q`-th power in `K'`: otherwise `y ^ k d` would be a `q`-th root of
  -- `ζ ^ k d ^ q`, against the irreducibility of `X ^ q - ζ ^ k d ^ q`.
  have hnot (y : K') : y ^ q ≠ algebraMap K K' ζ := fun hy ↦ by
    have h : (y ^ k) ^ q = (y ^ q) ^ k := by ring
    exact (irreducible_X_pow_sub_C_iff_of_prime hq).1 hirr₀ (y ^ k * algebraMap K K' d)
      (by simp [mul_pow, h, hy])
  have hirr := (hζ.map_of_injective (algebraMap K K').injective).irreducible_X_pow_prime_pow_sub_C
    hq hu2 hnot m
  -- So the minimal polynomial of `ω` over `K'` is `X ^ q ^ m - ζ`, which comes from `K`.
  have hmin : (X ^ q ^ m - C ζ).map (algebraMap K K') = minpoly K' ω := by
    refine minpoly.eq_of_irreducible_of_monic (by simpa using hirr) ?_
      ((monic_X_pow_sub_C ζ (pow_ne_zero _ hq.ne_zero)).map _)
    simp [hω]
  have hld : K⟮ω⟯.LinearDisjoint K' := linearDisjoint_adjoin_simple_of_minpoly_mem_lifts ⟨_, hmin⟩
  rw [← relfinrank_restrictScalars, restrictScalars_adjoin_eq_sup, sup_comm,
    relfinrank_sup_right_eq_finrank_of_linearDisjoint K' K⟮ω⟯ hld.symm, hK']

/-- **Yu's Kummer independence (2.110).** Under the hypotheses of
`TauCeti.finrank_adjoin_range_eq_pow_of_pow_eq_primitiveRoot`, for every `N` prime to `q` the
reduced monomials `∏ (xⱼ ^ N) ^ rⱼ` with `0 ≤ rⱼ < q` are linearly independent over `K(ω)`. -/
theorem linearIndependent_prod_pow_pow_of_pow_eq_primitiveRoot (hq : q.Prime) {u : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ (q ^ u)) (hu2 : q = 2 → u ≠ 1) {x : ι → L}
    (hx : ∀ j, ∃ a : K, algebraMap K L a = x j ^ q) {x₀ : L} {k : ℕ} {d : K}
    (hx₀ : algebraMap K L (ζ ^ k * d ^ q) = x₀ ^ q)
    (hdeg : finrank K (adjoin K (insert x₀ (Set.range x))) = q ^ (Fintype.card ι + 1))
    {ω : L} {m : ℕ} (hω : ω ^ q ^ m = algebraMap K L ζ) {N : ℕ} (hN : N.Coprime q) :
    LinearIndependent K⟮ω⟯ fun r : ι → Fin q ↦ ∏ j, (x j ^ N) ^ (r j : ℕ) := by
  have hx' (j : ι) : ∃ a : K⟮ω⟯, algebraMap K⟮ω⟯ L a = x j ^ q := by
    obtain ⟨a, ha⟩ := hx j
    exact ⟨algebraMap K K⟮ω⟯ a, by rw [← IsScalarTower.algebraMap_apply, ha]⟩
  exact linearIndependent_prod_pow_pow_of_coprime hx'
    (linearIndependent_prod_pow_of_finrank_adjoin_eq hq.ne_zero hx'
      (finrank_adjoin_range_eq_pow_of_pow_eq_primitiveRoot hq hζ hu2 hx hx₀ hdeg hω)) hN

end TauCeti
