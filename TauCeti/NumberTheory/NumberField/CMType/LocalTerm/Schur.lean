/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.LocalTerm.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MonicCoeff
import TauCeti.Data.Multiset.Filter
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Local terms against alternant quotients in the coefficients

Let `E` be a number field with a CM type `Φ` and base embedding `φ₀`, let `P ∈ E[X]` be monic,
separable and of degree `a` odd, and let `r_1, …, r_a` be the numbered roots of `φ₀(P)`. For each
embedding `σ : E → ℂ` let `q_σ` be an integer polynomial in the coefficients `c_0, …, c_{a-1}` of a
monic polynomial of degree `a`: the alternant quotient of the exponents `l`
(`TauCeti.monicAlternantQuotient`) at `φ₀`, the `m`-th power `(-c_0) ^ m` of the product of the
roots at `star φ₀` and at the other embeddings of `Φ`, and an arbitrary polynomial at the remaining
embeddings. The alternant quotient is, up to sign, a Schur polynomial in the roots when the `l_k`
are distinct, and it is `0` otherwise.

For the mark `r_k`, evaluate `q_σ` at the coefficients of `∏_{η ∈ R_σ} (X - η)`, where `R_σ` lists
the roots of `σ(P)` multiplied by `X` when they are Lie roots
(`TauCeti.localTermRootPolynomials`). Then the sum over `k` of these products, times the Lagrange
factors `L_k(r_k X)` of the local terms, is the product of the `q_σ` at the coefficients of `σ(P)`
times `∑_k X ^ (N + l_k)`, with `N = m (a - 1 + a (|Φ| - 1))`.

Sums of this kind come from weighted sums of the local terms `TauCeti.localTerm`: if such a weighted
sum vanishes for all tuples `α` of algebraic integers, then `TauCeti.map_prod_aeval_coeff_eq_zero`
replaces the factors that depend on `α` by the values of the `q_σ`. The identity here evaluates the
sum over the marks of a single `P` that results, as a multiple of the value of the alternant
quotient at the coefficients of `φ₀(P)`.

## Main results

* `TauCeti.sum_lagrangeBasis_comp_mul_prod_aeval_coeff_localTermRootPolynomials`: the identity
  above.

## Provenance

Adapted from `New.Variety.rootCoeffEval_map`, `New.Variety.rootCoeffEval_X_zero_of_odd` and
`New.Variety.sum_basis_comp_mul_prod_rootCoeffEval_eq` in `src/Lib/General/Combinatorics.lean` and
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The source
indexes the embeddings by the infinite places; here they are the embeddings of a CM type, the
evaluation `New.Variety.rootCoeffEval` is `MvPolynomial.aeval` at the coefficients, and the source's
generic Schur polynomial is the alternant quotient `TauCeti.monicAlternantQuotient ℤ l`.
-/

public section

open Polynomial Finset

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {Φ : CMType E} {φ₀ : Φ} {a : ℕ} {P : E[X]}

omit [NumberField E] in
/-- A polynomial of degree `a` has `a` roots at each complex embedding. -/
private theorem card_roots_map (hdeg : P.natDegree = a) (σ : E →+* ℂ) :
    Multiset.card (P.map σ).roots = a := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, hdeg]

omit [NumberField E] in
/-- A monic polynomial is the product of the linear factors of its roots at each complex
embedding. -/
private theorem prod_roots_map (hP : P.Monic) (σ : E →+* ℂ) :
    ((P.map σ).roots.map fun t ↦ X - C t).prod = P.map σ :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map σ) IsAlgClosed.card_roots_eq_natDegree

omit [NumberField E] in
/-- For monic `P` of degree `a`, the numbered roots of `σ(P)` are its roots, listed with
multiplicity. -/
private theorem roots_map_eq_map_rootEnumeration (hP : P.Monic) (hdeg : P.natDegree = a)
    (σ : E →+* ℂ) :
    (P.map σ).roots = univ.val.map ((P.map σ).rootEnumeration ℂ (Fin a)) := by
  have h : IsRootEnumeration (P.map σ) ((P.map σ).rootEnumeration ℂ (Fin a)) :=
    (hP.map σ).isRootEnumeration_rootEnumeration (by rw [natDegree_map, hdeg, Fintype.card_fin])
  simpa [isRootEnumeration_iff] using h

omit [NumberField E] in
/-- The numbered roots of `σ(P)` are distinct when `P` is separable. -/
private theorem injective_rootEnumeration (hP : P.Monic) (hdeg : P.natDegree = a)
    (hsep : P.Separable) (σ : E →+* ℂ) :
    Function.Injective ((P.map σ).rootEnumeration ℂ (Fin a)) := by
  have hcard : (P.map σ).natDegree = Fintype.card (Fin a) := by
    rw [natDegree_map, hdeg, Fintype.card_fin]
  exact (((hP.map σ).isRootEnumeration_rootEnumeration hcard).injective_iff_separable hcard.le
    (hP.map σ).ne_zero).2 hsep.map

open scoped Classical in
omit [NumberField E] in
/-- At an embedding `σ` where `q` is `(-c_0) ^ m`, or where there are no Lie roots, the value of `q`
at the coefficients of `∏_{η ∈ R_σ} (X - η)` is its value at the coefficients of `σ(P)` times `X` to
the power `m` times the number of Lie roots. -/
private theorem aeval_coeff_localTermRootPolynomials [NeZero a] (ha : Odd a)
    {q : MvPolynomial (Fin a) ℤ} {m : ℕ} (hP : P.Monic) (hdeg : P.natDegree = a) {σ : E →+* ℂ}
    (hq : σ ∈ Φ ∨ σ = star (φ₀ : E →+* ℂ) → q = (-MvPolynomial.X 0) ^ m) (μ : ℂ) :
    MvPolynomial.aeval (fun i : Fin a ↦
        ((localTermRootPolynomials Φ φ₀ P μ σ).map fun η ↦ X - C η).prod.coeff i) q =
      X ^ (m * Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ))) *
        C (MvPolynomial.aeval (fun i : Fin a ↦ (P.map σ).coeff i) q) := by
  by_cases hσ : σ ∈ Φ ∨ σ = star (φ₀ : E →+* ℂ)
  · have hcoeff : (P.map σ).coeff 0 = -(P.map σ).roots.prod := by
      rw [← prod_roots_map hP σ, Multiset.prod_X_sub_C_coeff_zero, prod_roots_map hP σ,
        card_roots_map hdeg, ha.neg_one_pow, neg_one_mul]
    have hcoeff' : ((localTermRootPolynomials Φ φ₀ P μ σ).map fun η ↦ X - C η).prod.coeff 0 =
        -(C (P.map σ).roots.prod *
          X ^ Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ))) := by
      rw [Multiset.prod_X_sub_C_coeff_zero, card_localTermRootPolynomials, card_roots_map hdeg,
        ha.neg_one_pow, neg_one_mul, localTermRootPolynomials_def, Multiset.prod_map_ite_mul,
        ← map_multiset_prod]
    rw [hq hσ]
    simp only [map_pow, map_neg, MvPolynomial.aeval_X, Fin.val_zero, hcoeff, hcoeff', neg_neg]
    ring
  · -- there are no Lie roots at `σ`
    obtain ⟨hΦ, hstar⟩ := not_or.1 hσ
    have h_no (t : ℂ) : ¬ IsLieRoot Φ φ₀ σ μ t := not_isLieRoot_of_notMem hΦ hstar μ t
    have h_prod : ((localTermRootPolynomials Φ φ₀ P μ σ).map fun η ↦ X - C η).prod =
        (P.map σ).map C := by
      conv_rhs => rw [← prod_roots_map hP σ]
      simp [localTermRootPolynomials_def, h_no, Polynomial.map_multiset_prod]
    simp only [h_prod, coeff_map C, h_no, Multiset.filter_false, Multiset.card_zero, mul_zero,
      pow_zero, one_mul]
    exact (MvPolynomial.comp_aeval_apply _ (CAlgHom (R := ℤ) (A := ℂ)) q).symm

open scoped Classical in
/-- For a separable `P` and a root `μ` of `φ₀(P)` as mark, only `μ` is a Lie root at `φ₀`, so the
Lie roots at the other embeddings number `deg P · |Φ| - 1`. -/
private theorem sum_erase_card_filter_isLieRoot (hsep : P.Separable) {μ : ℂ}
    (hμ : μ ∈ (P.map (φ₀ : E →+* ℂ)).roots) :
    ∑ σ ∈ univ.erase (φ₀ : E →+* ℂ),
        Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)) =
      P.natDegree * Nat.card Φ - 1 := by
  have h_self : Multiset.card ((P.map (φ₀ : E →+* ℂ)).roots.filter (IsLieRoot Φ φ₀ φ₀ μ)) = 1 := by
    rw [Multiset.filter_congr fun t _ ↦ isLieRoot_self_iff, Multiset.filter_eq',
      Multiset.card_replicate, Multiset.count_eq_one_of_mem (nodup_roots hsep.map) hμ]
  rw [← sum_card_filter_isLieRoot (Φ := Φ) (φ₀ := φ₀) P μ,
    ← add_sum_erase _ _ (mem_univ (φ₀ : E →+* ℂ)), h_self, Nat.add_sub_cancel_left]

omit [NumberField E] in
/-- The Lagrange scaling identity for the factors at `φ₀`: only the marked root is multiplied by `X`
there. -/
private theorem sum_lagrangeBasis_comp_mul_aeval_coeff_localTermRootPolynomials_self
    (hP : P.Monic) (hdeg : P.natDegree = a) (hsep : P.Separable) (l : Fin a → ℕ) :
    ∑ k : Fin a, (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)) k).comp
        (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) * X) *
      MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P
        ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) φ₀).map fun η ↦ X - C η).prod.coeff i)
          (monicAlternantQuotient ℤ l) =
    C (MvPolynomial.aeval (fun i : Fin a ↦ (P.map (φ₀ : E →+* ℂ)).coeff i)
      (monicAlternantQuotient ℤ l)) * ∑ k : Fin a, X ^ l k := by
  classical
  have hroots := roots_map_eq_map_rootEnumeration hP hdeg (φ₀ : E →+* ℂ)
  have hinj := injective_rootEnumeration hP hdeg hsep (φ₀ : E →+* ℂ)
  set r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)
  have h_prod : P.map (φ₀ : E →+* ℂ) = ∏ t : Fin a, (X - C (r t)) := by
    rw [← prod_roots_map hP, hroots, Multiset.map_map, Finset.prod_eq_multiset_prod,
      Function.comp_def]
  have h_marked (k : Fin a) :
      ((localTermRootPolynomials Φ φ₀ P (r k) φ₀).map fun η ↦ X - C η).prod =
        ∏ t : Fin a, (X - C ((if t = k then X else 1) * C (r t))) := by
    rw [localTermRootPolynomials_def, hroots, Multiset.map_map, Multiset.map_map,
      Finset.prod_eq_multiset_prod]
    refine congrArg _ (Multiset.map_congr rfl fun t _ ↦ ?_)
    simp only [Function.comp_apply, isLieRoot_self_iff, hinj.eq_iff]
    split_ifs
    · rw [mul_comm]
    · rw [one_mul]
  have hφ := (map_aeval_coeff_freeMonic (R := ℤ) (hP.map (φ₀ : E →+* ℂ))
    (by rw [natDegree_map, hdeg])).trans h_prod
  have hψ (k : Fin a) := (map_aeval_coeff_freeMonic (R := ℤ)
    (monic_multiset_prod_of_monic (localTermRootPolynomials Φ φ₀ P (r k) φ₀)
      (fun η ↦ X - C η) fun η _ ↦ monic_X_sub_C η)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card, card_localTermRootPolynomials,
      card_roots_map hdeg])).trans (h_marked k)
  rw [AlgHom.toRingHom_eq_coe] at hφ
  simp only [AlgHom.toRingHom_eq_coe] at hψ
  refine Eq.trans (sum_congr rfl fun k _ ↦ ?_)
    (sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient l ⟨r, hinj⟩ _ hφ _ hψ)
  rw [comp_eq_aeval, mul_comm (C (r k)) X, Function.Embedding.coeFn_mk]

variable (Φ φ₀)

/-- **Local terms against alternant quotients.** Let `a` be odd, `P ∈ E[X]` monic, separable and of
degree `a`, and `r` the numbered roots of `φ₀(P)`. Let `q_σ` be the alternant quotient
`TauCeti.monicAlternantQuotient ℤ l` of arbitrary exponents `l` at `φ₀`, let it be `(-c_0) ^ m` at
`star φ₀` and at the other embeddings of `Φ`, and let it be an arbitrary integer polynomial at the
embeddings outside `Φ` other than `star φ₀`. Evaluate `q_σ` at the coefficients of
`∏_{η ∈ R_σ} (X - η)`, where `R_σ` (`TauCeti.localTermRootPolynomials` for the mark `r_k`) lists the
roots of `σ(P)`, multiplied by `X` at the Lie roots. Summed over `k` against the Lagrange factors
`L_k(r_k X)`, the products over `σ` give the product of the values of `q_σ` at the coefficients of
`σ(P)` times `∑_k X ^ (m (a - 1 + a (|Φ| - 1)) + l_k)`.

The alternant quotient is a Schur polynomial in the roots, up to sign, when the `l_k` are distinct,
and is `0` otherwise. -/
theorem sum_lagrangeBasis_comp_mul_prod_aeval_coeff_localTermRootPolynomials [NeZero a] (ha : Odd a)
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (hq : q φ₀ = monicAlternantQuotient ℤ l)
    (hq_conj : q (star (φ₀ : E →+* ℂ)) = (-MvPolynomial.X 0) ^ m)
    (hq_mem : ∀ σ ∈ Φ, σ ≠ φ₀ → q σ = (-MvPolynomial.X 0) ^ m)
    (hP : P.Monic) (hdeg : P.natDegree = a) (hsep : P.Separable) :
    ∑ k : Fin a, (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)) k).comp
        (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) * X) *
      ∏ σ : E →+* ℂ, MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P
        ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) σ).map fun η ↦ X - C η).prod.coeff i)
          (q σ) =
    C (∏ σ : E →+* ℂ, MvPolynomial.aeval (fun i : Fin a ↦ (P.map σ).coeff i) (q σ)) *
      ∑ k : Fin a, X ^ (m * (a - 1 + a * (Nat.card Φ - 1)) + l k) := by
  classical
  have h_mem (k : Fin a) : (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k ∈
      (P.map (φ₀ : E →+* ℂ)).roots := by
    rw [roots_map_eq_map_rootEnumeration hP hdeg]
    exact Multiset.mem_map_of_mem _ (mem_univ k)
  have h_self := sum_lagrangeBasis_comp_mul_aeval_coeff_localTermRootPolynomials_self
    (φ₀ := φ₀) hP hdeg hsep l
  set r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)
  have h_exp : a * Nat.card Φ - 1 = a - 1 + a * (Nat.card Φ - 1) := by
    have : Nonempty Φ := ⟨φ₀⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Nat.card_pos (α := Φ))
    have := ha.pos
    rw [hn, zero_add, Nat.add_sub_cancel, mul_add, mul_one]
    omega
  -- the factors away from `φ₀` do not depend on the mark
  have h_other (k : Fin a) : ∏ σ ∈ univ.erase (φ₀ : E →+* ℂ), MvPolynomial.aeval (fun i : Fin a ↦
      ((localTermRootPolynomials Φ φ₀ P (r k) σ).map fun η ↦ X - C η).prod.coeff i) (q σ) =
      X ^ (m * (a - 1 + a * (Nat.card Φ - 1))) * C (∏ σ ∈ univ.erase (φ₀ : E →+* ℂ),
        MvPolynomial.aeval (fun i : Fin a ↦ (P.map σ).coeff i) (q σ)) := by
    rw [prod_congr rfl fun σ hσ ↦ aeval_coeff_localTermRootPolynomials ha hP hdeg
        (fun h ↦ h.elim (hq_mem σ · (ne_of_mem_erase hσ)) (· ▸ hq_conj)) (r k),
      prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum,
      sum_erase_card_filter_isLieRoot hsep (h_mem k), hdeg, h_exp, map_prod]
  simp only [← mul_prod_erase _ _ (mem_univ (φ₀ : E →+* ℂ)), h_other, hq, ← mul_assoc, ← sum_mul,
    h_self, pow_add, ← mul_sum, map_mul]
  ring

end TauCeti
