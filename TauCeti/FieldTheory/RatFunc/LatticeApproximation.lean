/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.RatFunc
public import TauCeti.FieldTheory.RatFunc.Specialization
import TauCeti.Algebra.Module.Lattice
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Laurent approximation in rational-function lattices

Write `A₀` for the rational functions regular at zero and `A` for the Laurent polynomials
inside `K(X)`. Every rational function is a Laurent polynomial modulo `Xⁿ A₀`, for any integer
`n`. More generally, if an `A`-submodule `Q` and an `A₀`-submodule `L` both span a `K(X)`-vector
space `V`, then `V = Q + Xⁿ L` for every integer `n`. No finite-dimensionality or freeness is
needed for this approximation statement.

This approximation property is used to lift vectors when comparing the intersections of
Laurent forms and lattices in balanced triples.

The scalar approximation uses the finite Laurent expansion at the rational place `X = 0`.
The vector-space statement applies it to scalar multiples of generators of `Q`, after moving
each generator into `L` by a power of `X`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §2.2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., §IV.2, for local expansions.
-/

public section

open scoped LaurentPolynomial

open TauCeti TauCeti.RationalSpecialization

namespace RatFunc

variable {K : Type*} [Field K]

/-- Every rational function has a Laurent-polynomial approximation to arbitrary integer order
at zero: `K(X) = K[X, X⁻¹] + Xⁿ A₀`. -/
theorem exists_sub_laurentToRatFunc_eq_X_zpow_mul (f : RatFunc K) (n : ℤ) :
    ∃ p : K[T;T⁻¹], ∃ r : regularSubring (0 : K),
      f - laurentToRatFunc K p = RatFunc.X ^ n * (r : RatFunc K) := by
  classical
  let P := Place.adicOfIrreducible (Polynomial.irreducible_X (R := K))
  have hP : P.degree = 1 := by simp [P, Place.degree_adicOfIrreducible]
  have ht : P.ord RatFunc.X = 1 := Place.ord_adicOfIrreducible_X_self
  let p : K[T;T⁻¹] := ∑ j ∈ Finset.Ico (P.ord f) n,
    LaurentPolynomial.C (P.laurentCoeff hP ht j f) * LaurentPolynomial.T j
  have hp : f - laurentToRatFunc K p ∈ P.filtration n := by
    simpa [p] using P.sub_sum_laurentCoeff_mem_filtration hP ht n f
  have hr : RatFunc.X ^ (-n) * (f - laurentToRatFunc K p) ∈ regularSubring (0 : K) := by
    rw [mem_regularSubring_zero_iff_mem_integers]
    exact P.mul_mem_integers_of_mem_filtration (by rw [P.ord_zpow, ht, mul_one]) hp
  refine ⟨p, ⟨_, hr⟩, ?_⟩
  simp [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n (RatFunc.X_ne_zero (K := K)))]

/-- A power of `X` clears the pole at zero of any rational function. -/
theorem exists_X_pow_mul_mem_regularSubring (f : RatFunc K) :
    ∃ n : ℕ, RatFunc.X ^ n * f ∈ regularSubring (0 : K) := by
  let P := Place.adicOfIrreducible (Polynomial.irreducible_X (R := K))
  refine ⟨(-P.ord f).toNat, ?_⟩
  rw [mem_regularSubring_zero_iff_mem_integers, P.mem_integers_iff_ord_nonneg]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [P.ord_mul (pow_ne_zero _ RatFunc.X_ne_zero) hf, P.ord_pow,
    Place.ord_adicOfIrreducible_X_self, mul_one]
  omega

end RatFunc

namespace Submodule

variable {K : Type*} [Field K]

variable {V : Type*} [AddCommGroup V] [Module (RatFunc K) V]

/-- If an `A₀`-submodule spans the ambient rational-function vector space, every vector can be
moved into it by a nonnegative power of `X`. -/
theorem exists_ratFunc_X_pow_smul_mem (L : Submodule (regularSubring (0 : K)) V)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) :
    ∃ n : ℕ, (RatFunc.X : RatFunc K) ^ n • v ∈ L := by
  have : IsFractionRing (regularSubring (0 : K)) (RatFunc K) := by
    refine IsFractionRing.of_field (regularSubring (0 : K)) (RatFunc K) fun f ↦ ?_
    obtain ⟨n, hn⟩ := RatFunc.exists_X_pow_mul_mem_regularSubring f
    refine ⟨⟨_, hn⟩, ⟨RatFunc.X ^ n, ?_⟩, ?_⟩
    · simpa using algebraMap_mem_regularSubring (0 : K) (Polynomial.X ^ n)
    · simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
        (mul_div_cancel_left₀ f (pow_ne_zero n RatFunc.X_ne_zero)).symm
  obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem (RatFunc K) L hL v
  obtain ⟨n, hn⟩ := RatFunc.exists_X_pow_mul_mem_regularSubring (c : RatFunc K)⁻¹
  refine ⟨n, ?_⟩
  have hc' : (c : RatFunc K) ≠ 0 := Subtype.coe_ne_coe.mpr hc
  have := L.smul_mem (⟨_, hn⟩ : regularSubring (0 : K)) hcv
  simpa only [Subring.smul_def, smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one] using this

/-- Laurent forms approximate every vector modulo any integer translate of a spanning
`A₀`-submodule: `V = Q + Xⁿ L`. Neither submodule needs to be finitely generated. -/
theorem exists_sub_eq_ratFunc_X_zpow_smul
    (Q : Submodule (laurentToRatFunc K).range V)
    (L : Submodule (regularSubring (0 : K)) V)
    (hQ : Submodule.span (RatFunc K) (Q : Set V) = ⊤)
    (hL : Submodule.span (RatFunc K) (L : Set V) = ⊤) (v : V) (n : ℤ) :
    ∃ a ∈ Q, ∃ w ∈ L, v - a = (RatFunc.X : RatFunc K) ^ n • w := by
  have hv : v ∈ Submodule.span (RatFunc K) (Q : Set V) := by rw [hQ]; trivial
  -- Include an arbitrary coefficient in the induction motive so that scalar multiplication
  -- preserves the approximation property without requiring `Q` to be a vector subspace.
  have h : ∀ c : RatFunc K, ∀ n : ℤ,
      ∃ a ∈ Q, ∃ w ∈ L, c • v - a = (RatFunc.X : RatFunc K) ^ n • w := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      intro c n
      obtain ⟨m, hm⟩ := L.exists_ratFunc_X_pow_smul_mem hL x
      obtain ⟨p, r, hp⟩ := c.exists_sub_laurentToRatFunc_eq_X_zpow_mul (n + m)
      refine ⟨laurentToRatFunc K p • x, ?_,
        (r : RatFunc K) • ((RatFunc.X : RatFunc K) ^ m • x), ?_, ?_⟩
      · exact Q.smul_mem (⟨_, ⟨p, rfl⟩⟩ : (laurentToRatFunc K).range) hx
      · exact L.smul_mem r hm
      · rw [← sub_smul, hp, smul_smul, smul_smul,
          zpow_add₀ (RatFunc.X_ne_zero (K := K)), zpow_natCast]
        congr 1
        ring
    | zero => intro c n; exact ⟨0, Q.zero_mem, 0, L.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      intro c n
      obtain ⟨a, ha, w, hw, hwa⟩ := hx c n
      obtain ⟨b, hb, z, hz, hzb⟩ := hy c n
      refine ⟨a + b, Q.add_mem ha hb, w + z, L.add_mem hw hz, ?_⟩
      rw [smul_add, smul_add, ← hwa, ← hzb]
      abel
    | smul d x _ hx =>
      intro c n
      simpa only [smul_smul] using hx (c * d) n
  simpa only [one_smul] using h 1 n

end Submodule
