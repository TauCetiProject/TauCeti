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
the reduction of the modular polynomial.

## Provenance

David A. Cox, *Primes of the Form x² + ny²*, Theorem 11.18(v).
Xiangmiao Yin formalized the congruence by cyclotomic descent in
[Cox.theorem_11_18_v](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/KroneckerFrobenius.lean#L82-L100)
and deduced the diagonal-root implication over domains in
[Cox.pow_eq_of_modularPolynomial_diagonal_root](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Reduction.lean#L23-L41).
Here the two Laurent identities give a proof on the Frobenius graphs, and the diagonal
criterion holds in every reduced ring of characteristic `p`.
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
  let c : {x : ℝ // 0 < x} := ⟨(n : ℕ), by positivity⟩
  have hc (τ : ℍ) : c • τ = scaleGL (n : ℕ) • τ := by
    ext1
    simp [coe_pos_real_smul, coe_scaleGL_smul, c, Complex.real_smul]
  have hper := meromorphicAt_cuspFunction_pnat_mul one_pos periodic_j_comp_ofComplex
    meromorphicAt_cuspFunction_j n
  have hm : MeromorphicAt (cuspFunction ((n : ℕ) : ℝ) j) 0 := by simpa using hper
  have h1 := meromorphicAt_cuspFunction_pos_real_smul (show 0 < (n : ℝ) by positivity) c hm
  have h2 := laurentQExpansion_pos_real_smul (show 0 < (n : ℝ) by positivity) c hm
  have hdiv : (n : ℝ) / c = 1 := div_self (by positivity)
  rw [hdiv] at h1 h2
  have h3 := aevalAeval_laurentQExpansion_eq_zero_of_forall meromorphicAt_cuspFunction_j h1 P
    (fun τ ↦ by simpa only [hc] using h τ)
  rw [h2] at h3
  simpa only [← laurentQExpansion_pnat_mul periodic_j_comp_ofComplex
    meromorphicAt_cuspFunction_j, mul_one] using h3

private theorem scaleGL_S_scaleGL (n : ℕ) [NeZero n] (τ : ℍ) :
    scaleGL (n : ℕ) • (ModularGroup.S • (scaleGL (n : ℕ) • τ)) = ModularGroup.S • τ := by
  ext1
  simp only [coe_scaleGL_smul, UpperHalfPlane.modular_S_smul]
  field_simp [show (n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n)]

/-- Reducing the integral Laurent identity at a prime turns rescaling of the parameter
into Frobenius. Its simple pole makes the reduced series transcendental. -/
private theorem polynomial_graph_eq_zero {p : ℕ} [hp : Fact p.Prime] (P : ℤ[X][Y])
    (h : ∀ τ, aevalAeval (j τ) (j (scaleGL p • τ)) P = 0) :
    aevalAeval (X : (ZMod p)[X]) (X ^ p)
      (P.map (mapRingHom (Int.castRingHom (ZMod p)))) = 0 := by
  let n : ℕ+ := ⟨p, hp.out.pos⟩
  obtain ⟨J, hJ⟩ := laurentQExpansion_j_mem_map_rangeS (Int.castRingHom ℂ)
  let c : LaurentSeries ℤ →+* LaurentSeries ℂ := HahnSeries.mapRingHom (Int.castRingHom ℂ)
  let r : LaurentSeries ℤ →+* LaurentSeries (ZMod p) := HahnSeries.mapRingHom (Int.castRingHom _)
  have hc : c J = laurentQExpansion 1 j := hJ
  have hr : aevalAeval J (LaurentSeries.expand ℤ n J) P = 0 := by
    apply HahnSeries.mapRingHom_injective (Γ := ℤ) (f := Int.castRingHom ℂ) Int.cast_injective
    -- The injective coefficient map just applied is the integral-to-complex map `c`.
    change c _ = c 0
    have hcP := Polynomial.map_aevalAeval_eq_aevalAeval_map (φ := RingHom.id ℤ) c
      (Subsingleton.elim _ _) J (LaurentSeries.expand ℤ n J) P
    simp only [mapRingHom_id, map_id] at hcP
    rw [map_zero, hcP, hc]
    -- Unfold `c` on the expanded series so coefficient change commutes with exponent rescaling.
    change aevalAeval _ (HahnSeries.mapRingHom _ _) P = 0
    have hC (τ : ℍ) : aevalAeval (j τ) (j (scaleGL (n : ℕ) • τ))
        (P.map (mapRingHom (algebraMap ℤ ℂ))) = 0 := by
      rw [Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)]
      exact h τ
    simpa only [← hJ, LaurentSeries.expand_apply, HahnSeries.mapRingHom_apply,
      HahnSeries.map_embDomain, Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)] using
      qExpansion_zero_of_modular_relation n _ hC
  have hcoeff : J.coeff (-1) = 1 := by
    apply Int.cast_injective (α := ℂ)
    simpa [c, ← laurentQExpansion_j_coeff_neg_one] using
      congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-1)) hc
  have horder : (r J).orderTop < 0 :=
    lt_of_le_of_lt (HahnSeries.orderTop_le_of_coeff_ne_zero (g := (-1 : ℤ)) (by
      simp [r, HahnSeries.coeff_mapRingHom, hcoeff]))
      (by exact_mod_cast (show (-1 : ℤ) < 0 by decide))
  apply (transcendental_iff.mp (LaurentSeries.transcendental_of_orderTop_lt_zero horder))
  rw [Polynomial.map_aevalAeval, aeval_X, map_pow, aeval_X,
    Polynomial.aevalAeval_map_of_comp_eq (Subsingleton.elim _ _)]
  have hF := congrArg r hr
  rw [map_zero] at hF
  have hrP := Polynomial.map_aevalAeval_eq_aevalAeval_map (φ := RingHom.id ℤ) r
    (Subsingleton.elim _ _) J (LaurentSeries.expand ℤ n J) P
  simp only [mapRingHom_id, map_id] at hrP
  rw [hrP] at hF
  have hpow : r (LaurentSeries.expand ℤ n J) = (r J) ^ p := by
    calc
      _ = LaurentSeries.expand (ZMod p) n (r J) := by
        simp only [r, LaurentSeries.expand_apply, HahnSeries.mapRingHom_apply,
          HahnSeries.map_embDomain]
      _ = _ := by rw [FiniteField.LaurentSeries.expand_card n (by simp [n]), ZMod.card]
  rwa [hpow] at hF

/-- **Kronecker's congruence** for the prime-level cyclic modular polynomial:
its reduction is the product of the Frobenius graph and its transpose. -/
theorem modularPolynomial_map_zmod (p : ℕ) [hp : Fact p.Prime] :
    (modularPolynomial p).map (mapRingHom (Int.castRingHom (ZMod p))) =
      (Y ^ p - C X) * (Y - C X ^ p) := by
  have h := @aevalAeval_j_scaleGL_smul_modularPolynomial p _
  apply Polynomial.eq_mul_of_aevalAeval_X_pow_eq_zero hp.out.ne_one
    ((monic_modularPolynomial p).map _)
  · rw [(monic_modularPolynomial p).natDegree_map, natDegree_modularPolynomial]
    have hc := FixedDetMatrices.card_primitiveReps (p : ℤ)
    rw [Int.natAbs_natCast, ArithmeticFunction.dedekindPsi_apply_prime hp.out] at hc
    omega
  · exact polynomial_graph_eq_zero _ h
  · have hg := polynomial_graph_eq_zero (p := p) (Bivariate.swap (modularPolynomial p)) (fun τ ↦ by
      rw [Bivariate.aevalAeval_swap]
      have he := h (ModularGroup.S • (scaleGL p • τ))
      rw [scaleGL_S_scaleGL, j_smul_SL2Z, j_smul_SL2Z] at he
      exact he)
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
  rw [show (z ^ p - z) * (z - z ^ p) = -((z ^ p - z) ^ 2) by ring,
    neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]

end TauCeti.ModularForm
