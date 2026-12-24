/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Basic
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation
import TauCeti.RingTheory.LaurentSeries.Transcendence
import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Kronecker's congruence for the prime-level modular polynomial

The cyclic isogeny between the lattices of `τ` and `pτ` gives integral Laurent identities in
both orders. In characteristic `p`, replacement of `q` by `q^p` is Frobenius. The resulting
two polynomial graphs, together with monicity and the bound `p + 1` on the degree, determine
the reduction of the modular polynomial. A diagonal root detected in an extension ring therefore
reduces to a Frobenius-fixed element in every reduced ring of characteristic `p`. Conversely, a
root whose first coordinate is fixed by Frobenius lies on the diagonal.

## Provenance

David A. Cox, *Primes of the Form x² + ny²*, Theorem 11.18(v).
Xiangmiao Yin formalized the congruence by cyclotomic descent in
[Cox.theorem_11_18_v](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/KroneckerFrobenius.lean#L82-L100)
and deduced the diagonal-root implication over domains in
[Cox.pow_eq_of_modularPolynomial_diagonal_root](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Reduction.lean#L23-L41).
The converse over domains is his
[Cox.eq_of_modularPolynomial_root_of_pow_eq](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Reduction.lean#L42-L53),
the deduction from Cox's (11.32) and (11.33) on p. 239.
Here the two Laurent identities give a proof on the Frobenius graphs, and both criteria hold in
every reduced ring of characteristic `p`.
-/

public noncomputable section

open Complex Function Polynomial
open UpperHalfPlane hiding I
open scoped MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm
open TauCeti.UpperHalfPlane

private theorem qExpansion_zero_of_modular_relation (n : ℕ+) (P : ℂ[X][Y])
    (h : ∀ τ, aevalAeval (j τ) (j (scaleGL (n : ℕ) • τ)) P = 0) :
    aevalAeval (laurentQExpansion 1 j)
      (LaurentSeries.expand ℂ n (laurentQExpansion 1 j)) P = 0 := by
  have hn : 0 < (n : ℝ) := by positivity
  let c : {x : ℝ // 0 < x} := ⟨n, hn⟩
  have hc (τ : ℍ) : c • τ = scaleGL (n : ℕ) • τ := by
    ext1
    simp [coe_pos_real_smul, coe_scaleGL_smul, c, Complex.real_smul]
  have hper := meromorphicAt_cuspFunction_pnat_mul one_pos periodic_j_comp_ofComplex
    meromorphicAt_cuspFunction_j n
  have hm : MeromorphicAt (cuspFunction ((n : ℕ) : ℝ) j) 0 := by simpa using hper
  have h1 := meromorphicAt_cuspFunction_pos_real_smul hn c hm
  have h2 := laurentQExpansion_pos_real_smul hn c hm
  have hdiv : (n : ℝ) / c = 1 := div_self (by positivity)
  rw [hdiv] at h1 h2
  have h3 := aevalAeval_laurentQExpansion_eq_zero_of_forall meromorphicAt_cuspFunction_j h1 P
    (fun τ ↦ by simpa only [hc] using h τ)
  rw [h2] at h3
  simpa only [← laurentQExpansion_pnat_mul periodic_j_comp_ofComplex
    meromorphicAt_cuspFunction_j, mul_one] using h3

/-- Reducing the integral Laurent identity at a prime turns rescaling of the parameter
into Frobenius. Its simple pole makes the reduced series transcendental. -/
private theorem polynomial_graph_eq_zero {p : ℕ} [hp : Fact p.Prime] (P : ℤ[X][Y])
    (h : ∀ τ, aevalAeval (j τ) (j (scaleGL p • τ)) P = 0) :
    aevalAeval (X : (ZMod p)[X]) (X ^ p)
      (P.map (mapRingHom (Int.castRingHom (ZMod p)))) = 0 := by
  let n : ℕ+ := ⟨p, hp.out.pos⟩
  obtain ⟨J, hJ⟩ := laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)
  have map_eval (R : Type) [CommRing R] : let φ := HahnSeries.mapRingHom (Int.castRingHom R)
      φ (aevalAeval J (LaurentSeries.expand ℤ n J) P) =
        aevalAeval (φ J) (LaurentSeries.expand R n (φ J)) P := by
    simpa only [mapRingHom_id, map_id, LaurentSeries.mapRingHom_expand] using
      Polynomial.map_aevalAeval_eq_aevalAeval_map (φ := RingHom.id ℤ)
        (HahnSeries.mapRingHom (Int.castRingHom R)) (Subsingleton.elim _ _) J
        (LaurentSeries.expand ℤ n J) P
  let r := HahnSeries.mapRingHom (Γ := ℤ) (Int.castRingHom (ZMod p))
  have hr : aevalAeval J (LaurentSeries.expand ℤ n J) P = 0 := by
    apply HahnSeries.mapRingHom_injective (Γ := ℤ) (f := Int.castRingHom ℂ) Int.cast_injective
    rw [map_zero, map_eval ℂ, hJ]
    have hC (τ : ℍ) : aevalAeval (j τ) (j (scaleGL (n : ℕ) • τ))
        (P.map (mapRingHom (algebraMap ℤ ℂ))) = 0 := by
      rw [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)]
      exact h τ
    simpa only [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)] using
      qExpansion_zero_of_modular_relation n _ hC
  have hcoeff : J.coeff (-1) = 1 := by
    apply Int.cast_injective (α := ℂ)
    simpa [← laurentQExpansion_j_coeff_neg_one] using
      congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-1)) hJ
  have horder : (r J).orderTop < 0 :=
    lt_of_le_of_lt (HahnSeries.orderTop_le_of_coeff_ne_zero (g := (-1 : ℤ)) (by
      simp [r, HahnSeries.coeff_mapRingHom, hcoeff]))
      (WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0))
  apply (transcendental_iff.mp (LaurentSeries.transcendental_of_orderTop_lt_zero horder))
  rw [← Polynomial.aevalAeval_algHom_apply, aeval_X, map_pow, aeval_X,
    Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)]
  have hn : (n : ℕ) = Fintype.card (ZMod p) := by simp [n]
  simpa only [hr, map_zero, FiniteField.LaurentSeries.expand_card n hn, ZMod.card] using
    (map_eval (ZMod p)).symm

/-- **Kronecker's congruence** for the prime-level cyclic modular polynomial:
its reduction is the product of the Frobenius graph and its transpose. -/
theorem modularPolynomial_map_zmod (p : ℕ) [hp : Fact p.Prime] :
    (modularPolynomial p).map (mapRingHom (Int.castRingHom (ZMod p))) =
      (Y ^ p - C X) * (Y - C X ^ p) := by
  apply Polynomial.eq_mul_of_aevalAeval_X_pow_eq_zero hp.out.ne_one
    ((monic_modularPolynomial p).map _)
  · rw [(monic_modularPolynomial p).natDegree_map, natDegree_modularPolynomial]
    have hc := FixedDetMatrices.card_primitiveReps (p : ℤ)
    rw [Int.natAbs_natCast, ArithmeticFunction.dedekindPsi_apply_prime hp.out] at hc
    omega
  · exact polynomial_graph_eq_zero _ (aevalAeval_j_scaleGL_smul_modularPolynomial (n := p))
  · have hg := polynomial_graph_eq_zero _
      (aevalAeval_j_scaleGL_smul_swap_modularPolynomial (n := p))
    rw [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _),
      Bivariate.aevalAeval_swap] at hg
    rwa [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)]

/-- In any reduced ring of characteristic `p`, a diagonal root of the prime-level modular
polynomial is exactly an element fixed by Frobenius. -/
theorem aevalAeval_self_modularPolynomial_eq_zero_iff (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [IsReduced R] [CharP R p] (z : R) :
    aevalAeval z z (modularPolynomial p) = 0 ↔ z ^ p = z := by
  let : Algebra (ZMod p) R := ZMod.algebra _ _
  rw [← Polynomial.aevalAeval_map_of_comp_eq (φ := Int.castRingHom (ZMod p))
    (Subsingleton.elim _ _), modularPolynomial_map_zmod]
  simp only [map_mul, map_sub, map_pow, aevalAeval_X, aevalAeval_Y]
  have hdiag : (z ^ p - z) * (z - z ^ p) = -((z ^ p - z) ^ 2) := by ring
  rw [hdiag, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Suppose `z` becomes a diagonal root of the level-`p` modular polynomial under an
injective map. Its image in any reduced ring of characteristic `p` is fixed by Frobenius. -/
theorem map_pow_eq_of_aevalAeval_self_modularPolynomial_eq_zero (p : ℕ) [Fact p.Prime]
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [IsReduced C] [CharP C p]
    (e : A →ₐ[ℤ] B) (he : Function.Injective e) (f : A →ₐ[ℤ] C) (z : A)
    (hz : aevalAeval (e z) (e z) (modularPolynomial p) = 0) : f z ^ p = f z := by
  have h : aevalAeval z z (modularPolynomial p) = 0 :=
    (Polynomial.aevalAeval_algHom_apply_eq_zero_iff e he z z _).mp hz
  apply (aevalAeval_self_modularPolynomial_eq_zero_iff p _).mp
  simpa only [← Polynomial.aevalAeval_algHom_apply, map_zero] using congrArg f h

/-- In any reduced ring of characteristic `p`, a root of the prime-level modular polynomial
whose first coordinate is fixed by Frobenius lies on the diagonal. -/
theorem eq_of_aevalAeval_modularPolynomial_eq_zero (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [IsReduced R] [CharP R p] {x y : R} (hx : x ^ p = x)
    (h : aevalAeval x y (modularPolynomial p) = 0) : y = x := by
  let : Algebra (ZMod p) R := ZMod.algebra _ _
  rw [← Polynomial.aevalAeval_map_of_comp_eq (φ := Int.castRingHom (ZMod p))
    (Subsingleton.elim _ _), modularPolynomial_map_zmod] at h
  simp only [map_mul, map_sub, map_pow, aevalAeval_X, aevalAeval_Y, hx] at h
  -- As `x` is fixed by Frobenius, the first factor is `(y - x) ^ p`, so `y - x` is nilpotent.
  have hfrob : y ^ p - x = (y - x) ^ p := by rw [sub_pow_char, hx]
  rw [hfrob, ← pow_succ] at h
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨_, h⟩)

/-- Suppose `(a, b)` becomes a root of the level-`p` modular polynomial under an injective map.
In any reduced ring of characteristic `p` in which the image of `a` is fixed by Frobenius,
`a` and `b` have the same image. -/
theorem map_eq_of_aevalAeval_modularPolynomial_eq_zero (p : ℕ) [Fact p.Prime]
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [IsReduced C] [CharP C p]
    (e : A →ₐ[ℤ] B) (he : Function.Injective e) (f : A →ₐ[ℤ] C) {a b : A}
    (hab : aevalAeval (e a) (e b) (modularPolynomial p) = 0) (ha : f a ^ p = f a) :
    f b = f a := by
  have h : aevalAeval a b (modularPolynomial p) = 0 :=
    (Polynomial.aevalAeval_algHom_apply_eq_zero_iff e he a b _).mp hab
  apply eq_of_aevalAeval_modularPolynomial_eq_zero p ha
  simpa only [← Polynomial.aevalAeval_algHom_apply, map_zero] using congrArg f h

end TauCeti.ModularForm
