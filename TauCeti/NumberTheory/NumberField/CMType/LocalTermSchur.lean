/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.LocalTerm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MonicCoeff
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Local terms against Schur polynomials in the coefficients

Let `E` be a number field with a CM type `Φ` and base embedding `φ₀`, let `P ∈ E[X]` be monic,
separable and of degree `a` odd, and let `r_1, …, r_a` be the numbered roots of `φ₀(P)`. For each
embedding `σ : E → ℂ` let `q_σ` be an integer polynomial in the coefficients `c_0, …, c_{a-1}` of a
monic polynomial of degree `a`: the Schur polynomial of the exponents `l`
(`TauCeti.monicAlternantQuotient`) at `φ₀`, and `(-c_0) ^ m`, the `m`-th power of the product of the
roots, at `star φ₀` and at the other embeddings of `Φ`. For the mark `r_k`, evaluate `q_σ` at the
coefficients of `∏_{η ∈ R_σ} (X - η)`, where `R_σ` lists the roots of `σ(P)` multiplied by `X` when
they are Lie roots (`TauCeti.localTermRootPolynomials`). Then the sum over `k` of these products,
times the Lagrange factors `L_k(r_k X)` of the local terms, is the product of the `q_σ` at the
coefficients of `σ(P)` times `∑_k X ^ (N + l_k)`, with `N = m (a - 1 + a (|Φ| - 1))`.

## Main results

* `Polynomial.map_freeMonic_aeval_coeff`: evaluation at the coefficients of a monic `Q` of degree
  `a` specializes the generic monic polynomial to `Q`.
* `TauCeti.aeval_coeff_map`: evaluation at the coefficients of `∏ (X - t)` commutes with ring
  homomorphisms applied to the roots.
* `TauCeti.aeval_coeff_neg_X_zero`: for odd `a`, `-c_0` evaluates to the product of the roots.
* `TauCeti.sum_basis_comp_mul_prod_aeval_coeff_eq`: the identity above.

## Provenance

Adapted from `New.Variety.rootCoeffEval_map`, `New.Variety.rootCoeffEval_X_zero_of_odd` and
`New.Variety.sum_basis_comp_mul_prod_rootCoeffEval_eq` in `src/Lib/General/Combinatorics.lean` and
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The source
indexes the embeddings by the infinite places; here they are the embeddings of a CM type, the
evaluation `New.Variety.rootCoeffEval` is `MvPolynomial.aeval` at the coefficients, and the Schur
polynomial is `TauCeti.monicAlternantQuotient ℤ l`.
-/

public section

open Polynomial Finset

/-- Evaluation at the coefficients of a monic polynomial `Q` of degree `a` sends the generic monic
polynomial of degree `a` to `Q`. -/
theorem Polynomial.map_freeMonic_aeval_coeff {S : Type*} [CommRing S] {a : ℕ} {Q : S[X]}
    (hQ : Q.Monic) (hdeg : Q.natDegree = a) :
    (freeMonic ℤ a).map
      ((MvPolynomial.aeval fun i : Fin a ↦ Q.coeff i : MvPolynomial (Fin a) ℤ →ₐ[ℤ] S) :
        MvPolynomial (Fin a) ℤ →+* S) = Q := by
  ext k
  rw [coeff_map, coeff_freeMonic]
  split_ifs with h₁ h₂
  · simp
  · subst h₂
    rw [map_one, ← hdeg, hQ.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

namespace TauCeti

section Coefficients

variable {a : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]

/-- Evaluation at the coefficients of `∏_{t ∈ s} (X - t)` commutes with a ring homomorphism `f`
applied to the roots. -/
theorem aeval_coeff_map (f : R →+* S) (s : Multiset R) (q : MvPolynomial (Fin a) ℤ) :
    MvPolynomial.aeval (fun i : Fin a ↦ ((s.map f).map fun t ↦ X - C t).prod.coeff i) q =
      f (MvPolynomial.aeval (fun i : Fin a ↦ (s.map fun t ↦ X - C t).prod.coeff i) q) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom,
    RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  congr 2
  ext i
  simp [← coeff_map, Polynomial.map_multiset_prod, Multiset.map_map]

/-- For odd `a` and a multiset `s` of `a` elements, `-c_0` evaluates at the coefficients of
`∏_{t ∈ s} (X - t)` to the product of `s`. -/
theorem aeval_coeff_neg_X_zero [NeZero a] (ha : Odd a) {s : Multiset R}
    (hs : Multiset.card s = a) :
    MvPolynomial.aeval (fun i : Fin a ↦ (s.map fun t ↦ X - C t).prod.coeff i)
      (-MvPolynomial.X 0 : MvPolynomial (Fin a) ℤ) = s.prod := by
  rw [map_neg, MvPolynomial.aeval_X, Fin.val_zero, coeff_zero_eq_eval_zero, eval_multiset_prod,
    Multiset.map_map]
  simp [Multiset.prod_map_neg, hs, ha.neg_one_pow]

omit [Algebra ℤ R] in
/-- Multiplying by `X` the elements of `s` that satisfy `p` multiplies the product by a power of
`X`. -/
theorem prod_map_ite_mul_X (s : Multiset R) (p : R → Prop) [DecidablePred p] :
    (s.map fun t ↦ if p t then C t * X else C t).prod =
      C s.prod * X ^ Multiset.card (s.filter p) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.prod_cons, Multiset.filter_cons]
    split_ifs with h
    · rw [Multiset.singleton_add, Multiset.card_cons, map_mul, pow_succ]
      ring
    · rw [zero_add, map_mul]
      ring

end Coefficients

variable {E : Type*} [Field E] [NumberField E] (Φ : CMType E) (φ₀ : Φ)

open scoped Classical in
/-- **Local terms against Schur polynomials.** Let `a` be odd, `P ∈ E[X]` monic, separable and of
degree `a`, and `r` the numbered roots of `φ₀(P)`. Let `q_σ` be the Schur polynomial of `l`
(`TauCeti.monicAlternantQuotient ℤ l`) at `φ₀`, and `(-c_0) ^ m` at `star φ₀` and at the other
embeddings of `Φ`. Evaluate `q_σ` at the coefficients of `∏_{η ∈ R_σ} (X - η)`, where `R_σ`
(`TauCeti.localTermRootPolynomials` for the mark `r_k`) lists the roots of `σ(P)`, multiplied by `X`
at the Lie roots. Summed over `k` against the Lagrange factors `L_k(r_k X)`, the products over `σ`
give the product of the values of `q_σ` at the coefficients of `σ(P)` times
`∑_k X ^ (m (a - 1 + a (|Φ| - 1)) + l_k)`. -/
theorem sum_basis_comp_mul_prod_aeval_coeff_eq {a : ℕ} [NeZero a] (ha : Odd a)
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (hq : q φ₀ = monicAlternantQuotient ℤ l)
    (hq_conj : q (star (φ₀ : E →+* ℂ)) = (-MvPolynomial.X 0) ^ m)
    (hq_mem : ∀ σ ∈ Φ, σ ≠ φ₀ → q σ = (-MvPolynomial.X 0) ^ m)
    {P : E[X]} (hP : P.Monic) (hdeg : P.natDegree = a) (hsep : P.Separable) :
    ∑ k : Fin a, (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)) k).comp
        (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) * X) *
      ∏ σ : E →+* ℂ, MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P
        ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a) k) σ).map fun η ↦ X - C η).prod.coeff i)
          (q σ) =
    C (∏ σ : E →+* ℂ, MvPolynomial.aeval (fun i : Fin a ↦ (P.map σ).coeff i) (q σ)) *
      ∑ k : Fin a, X ^ (m * (a - 1 + a * (Nat.card Φ - 1)) + l k) := by
  set r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ (Fin a)
  have hmonic (σ : E →+* ℂ) : (P.map σ).Monic := hP.map σ
  have hdegσ (σ : E →+* ℂ) : (P.map σ).natDegree = a := by rw [natDegree_map, hdeg]
  have hcard (σ : E →+* ℂ) : Multiset.card (P.map σ).roots = a := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdegσ]
  have hprod (σ : E →+* ℂ) : ((P.map σ).roots.map fun t ↦ X - C t).prod = P.map σ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmonic σ)
      IsAlgClosed.card_roots_eq_natDegree
  -- the numbered roots of `φ₀(P)` list its roots, and are distinct
  have hr : IsRootEnumeration (P.map (φ₀ : E →+* ℂ)) r :=
    (hmonic φ₀).isRootEnumeration_rootEnumeration (by rw [hdegσ, Fintype.card_fin])
  have hroots₀ : (P.map (φ₀ : E →+* ℂ)).roots = univ.val.map r := by
    simpa [isRootEnumeration_iff] using hr
  have hinj : Function.Injective r :=
    (hr.injective_iff_separable (by rw [hdegσ, Fintype.card_fin]) (hmonic φ₀).ne_zero).2
      (hsep.map)
  -- the value `s σ` of `q σ` and the number `e σ k` of Lie roots at `σ` for the mark `r k`
  set s : (E →+* ℂ) → ℂ := fun σ ↦ MvPolynomial.aeval (fun i : Fin a ↦ (P.map σ).coeff i) (q σ)
    with hs_def
  have hs (σ : E →+* ℂ) : s σ = MvPolynomial.aeval
      (fun i : Fin a ↦ ((P.map σ).roots.map fun t ↦ X - C t).prod.coeff i) (q σ) := by
    rw [hprod]
  set e : (E →+* ℂ) → Fin a → ℕ := fun σ k ↦
    Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ (r k))) with he_def
  -- away from `φ₀` each factor is a power of `X` times the constant `s σ`
  have h_other (σ : E →+* ℂ) (hσ : σ ≠ φ₀) (k : Fin a) :
      MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P (r k) σ).map
        fun η ↦ X - C η).prod.coeff i) (q σ) = X ^ (m * e σ k) * C (s σ) := by
    rw [localTermRootPolynomials_def]
    by_cases hqσ : q σ = (-MvPolynomial.X 0) ^ m
    · rw [hs, hqσ, map_pow, map_pow, aeval_coeff_neg_X_zero ha (hcard σ),
        aeval_coeff_neg_X_zero ha ((Multiset.card_map _ _).trans (hcard σ)), prod_map_ite_mul_X]
      simp only [he_def, map_pow]
      ring
    · -- there are no Lie roots at `σ`
      have hΦ : σ ∉ Φ := fun h ↦ hqσ (hq_mem σ h hσ)
      have hstar : σ ≠ star (φ₀ : E →+* ℂ) := fun h ↦ hqσ (h ▸ hq_conj)
      have h_no (t : ℂ) : ¬ IsLieRoot Φ φ₀ σ (r k) t := not_isLieRoot_of_notMem hΦ hstar _ t
      have he : e σ k = 0 := by
        simp only [he_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
        exact fun t _ ↦ h_no t
      simp only [h_no, ite_false, he, mul_zero, pow_zero, one_mul, hs]
      exact aeval_coeff_map C _ _
  -- at `φ₀` only the mark is a Lie root
  have h_marked (k : Fin a) : localTermRootPolynomials Φ φ₀ P (r k) φ₀ =
      univ.val.map fun t ↦ if t = k then C (r t) * X else C (r t) := by
    rw [localTermRootPolynomials_def, hroots₀, Multiset.map_map]
    refine Multiset.map_congr rfl fun t _ ↦ ?_
    simp [hinj.eq_iff]
  have he₀ (k : Fin a) : e φ₀ k = 1 := by
    have h_filter : (P.map (φ₀ : E →+* ℂ)).roots.filter (IsLieRoot Φ φ₀ φ₀ (r k)) =
        (P.map (φ₀ : E →+* ℂ)).roots.filter (· = r k) :=
      Multiset.filter_congr fun t _ ↦ isLieRoot_self_iff
    simp only [he_def, h_filter, Multiset.filter_eq', Multiset.card_replicate]
    exact Multiset.count_eq_one_of_mem (nodup_roots (hsep.map))
      (hroots₀ ▸ Multiset.mem_map_of_mem r (mem_univ k))
  -- the Lie roots away from `φ₀` number `a |Φ| - 1`
  have h_count (k : Fin a) : ∑ σ ∈ univ.erase (φ₀ : E →+* ℂ), e σ k = a * Nat.card Φ - 1 := by
    have h := sum_card_filter_isLieRoot (Φ := Φ) (φ₀ := φ₀) P (r k)
    rw [← add_sum_erase _ _ (mem_univ (φ₀ : E →+* ℂ)), hdeg] at h
    have := he₀ k
    simp only [he_def] at this ⊢
    omega
  have : Nonempty Φ := ⟨φ₀⟩
  have hΦ_pos : 0 < Nat.card Φ := Nat.card_pos
  have h_exp : m * (a - 1 + a * (Nat.card Φ - 1)) = m * (a * Nat.card Φ - 1) := by
    have h₁ : a * (Nat.card Φ - 1) = a * Nat.card Φ - a := Nat.mul_sub_one _ _
    have h₂ : a ≤ a * Nat.card Φ := Nat.le_mul_of_pos_right a hΦ_pos
    have h₃ := ha.pos
    rw [h₁]
    congr 1
    omega
  -- the product over `σ`, with the factor at `φ₀` kept apart
  set c : ℂ := ∏ σ ∈ univ.erase (φ₀ : E →+* ℂ), s σ with hc
  have h_prod (k : Fin a) : ∏ σ : E →+* ℂ, MvPolynomial.aeval (fun i : Fin a ↦
      ((localTermRootPolynomials Φ φ₀ P (r k) σ).map fun η ↦ X - C η).prod.coeff i) (q σ) =
      MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P (r k) φ₀).map
        fun η ↦ X - C η).prod.coeff i) (q φ₀) * (X ^ (m * (a * Nat.card Φ - 1)) * C c) := by
    rw [← mul_prod_erase _ _ (mem_univ (φ₀ : E →+* ℂ)),
      prod_congr rfl fun σ hσ ↦ h_other σ (ne_of_mem_erase hσ) k, prod_mul_distrib,
      prod_pow_eq_pow_sum, ← mul_sum, h_count, map_prod]
  -- the Lagrange identity of `TauCeti.sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient`
  have h_lagrange := sum_aeval_lagrangeBasis_mul_map_monicAlternantQuotient l ⟨r, hinj⟩
    (MvPolynomial.aeval fun i : Fin a ↦ (P.map (φ₀ : E →+* ℂ)).coeff i)
    (by
      refine (map_freeMonic_aeval_coeff (hmonic φ₀) (hdegσ φ₀)).trans ?_
      rw [← hprod, hroots₀, Multiset.map_map]
      rfl)
    (fun k ↦ MvPolynomial.aeval fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P (r k) φ₀).map
      fun η ↦ X - C η).prod.coeff i)
    (fun k ↦ by
      refine (map_freeMonic_aeval_coeff
        (monic_multiset_prod_of_monic _ _ fun η _ ↦ monic_X_sub_C η)
        (by rw [natDegree_multiset_prod_X_sub_C_eq_card, card_localTermRootPolynomials,
          hcard])).trans ?_
      rw [h_marked, Multiset.map_map]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
      split_ifs <;> (congr 2; ring))
  simp only [Function.Embedding.coeFn_mk] at h_lagrange
  rw [hq] at h_prod
  simp only [h_prod, h_exp]
  calc _ = (∑ k : Fin a, aeval (X * C (r k)) (Lagrange.basis univ r k) *
        MvPolynomial.aeval (fun i : Fin a ↦ ((localTermRootPolynomials Φ φ₀ P (r k) φ₀).map
          fun η ↦ X - C η).prod.coeff i) (monicAlternantQuotient ℤ l)) *
        (X ^ (m * (a * Nat.card Φ - 1)) * C c) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [comp_eq_aeval, mul_comm (C (r k)) X, mul_assoc]
    _ = _ := by
        rw [h_lagrange, ← hq, ← mul_prod_erase _ _ (mem_univ (φ₀ : E →+* ℂ))]
        simp only [← hs_def, ← hc, map_mul, pow_add, ← mul_sum]
        ring

end TauCeti
