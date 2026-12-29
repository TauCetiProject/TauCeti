/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Algebra.Bialgebra.PSH.CanonicalSequence
public import TauCeti.Algebra.Bialgebra.PSH.Decomposition
import TauCeti.Algebra.Bialgebra.PSH.Grading
import TauCeti.Data.Multiset.Filter
import TauCeti.LinearAlgebra.Basis.Mul

/-!
# Canonical sequences are polynomial generators

Let `x` be a canonical sequence over a primitive basis element `ρ` of a PSH-algebra `H`. This file
proves that `x₁, x₂, …` are algebraically independent over `ℤ`, and that the subalgebra they
generate is the `ℤ`-span of the `ρ`-primary basis elements. If `ρ` is the only primitive basis
element, this subalgebra is `H`, so that `H = ℤ[x₁, x₂, …]` is a polynomial ring. For the ring of
symmetric functions this is the fundamental theorem, for the complete homogeneous and for the
elementary symmetric functions at once.

## Construction

Let `y` be the other canonical sequence over `ρ`. The operator `yᵣ*` kills the products of fewer
than `r` terms of `x`, and lowers every index of a product of `r` terms by one:
`yᵣ* (xᵢ₁ ⋯ xᵢᵣ) = xᵢ₁₋₁ ⋯ xᵢᵣ₋₁` for `i₁, …, iᵣ ≥ 1`. By induction on the degree and on the number
of factors, every integer-valued function on the monomials of a given degree in `x₁, x₂, …` is
therefore given by pairing with an element of `ℤ[x₁, x₂, …]`. Pairing with a dual family shows that
the monomials are linearly independent.

For a `ρ`-primary basis element `α` the same statement gives `a ∈ ℤ[x₁, x₂, …]` with
`⟪a, z⟫ = ⟪α, z⟫` for all `z ∈ ℤ[x₁, x₂, …]`. In particular `⟪a, a⟫ = ⟪α, a⟫`, and since the
coordinates of `a` are integers, `a = 0` or `a = α`. The first is impossible, since `α` occurs in a
power of `ρ = x₁`.

## Main declarations

* `TauCeti.PSHAlgebra.IsCanonicalSequence.adjoint_apply_prod_eq_zero_of_card_lt` and
  `TauCeti.PSHAlgebra.IsCanonicalSequence.adjoint_card_apply_prod`: the operators `yᵣ*` on products
  of at most `r` terms of `x`.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.aeval_injective`: the terms `x₁, x₂, …` satisfy no
  polynomial relation over `ℤ`; `TauCeti.PSHAlgebra.IsCanonicalSequence.algebraicIndependent` is the
  same statement in the language of `AlgebraicIndependent`.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.toSubmodule_adjoin_eq_span`: they generate the span of the
  `ρ`-primary basis elements.
* `TauCeti.PSHAlgebra.IsCanonicalSequence.mvPolynomialEquiv`: the isomorphism of `ℤ[X₀, X₁, …]` with
  `H` sending `Xᵢ` to `xᵢ₊₁`, if `ρ` is the only primitive basis element.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Theorem 3.3.3.
-/

public section

open Finset

namespace TauCeti

namespace PSHAlgebra

namespace IsCanonicalSequence

section CommSemiring

variable {H Ω : Type*} [CommSemiring H] [Bialgebra ℤ H] {P : PSHAlgebra H Ω} {ρ : Ω} {x y : ℕ → Ω}

/-! ### The operators `yᵣ*` on products of terms of `x` -/

/-- If `x` and `y` are two different canonical sequences over a primitive basis element, then `yᵣ*`
kills every product of fewer than `r` terms of `x`. -/
theorem adjoint_apply_prod_eq_zero_of_card_lt (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y)
    {m : Multiset ℕ} {r : ℕ} (h : m.card < r) :
    P.adjoint (P.basis (y r)) (m.map fun i => P.basis (x i)).prod = 0 := by
  induction m using Multiset.induction_on generalizing r with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, ← P.basis_one, ← hy.apply_zero]
    exact hy.adjoint_apply_eq_zero_of_lt (P.isPrimitiveElem_basis_iff.1 hρ).1 (by simpa using h)
  | cons i m ih =>
    rw [Multiset.card_cons] at h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [Multiset.map_cons, Multiset.prod_cons, Nat.succ_eq_add_one,
      hx.adjoint_succ_apply_mul hρ hy hxy, ih (by omega), ih (by omega), mul_zero, mul_zero,
      add_zero]

/-- If `x` and `y` are two different canonical sequences over a primitive basis element, then `yᵣ*`
lowers every index of a product of `r` terms of `x` by one:
`yᵣ* (xᵢ₁₊₁ ⋯ xᵢᵣ₊₁) = xᵢ₁ ⋯ xᵢᵣ`. -/
theorem adjoint_card_apply_prod (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y)
    (m : Multiset ℕ) :
    P.adjoint (P.basis (y m.card)) (m.map fun i => P.basis (x (i + 1))).prod =
      (m.map fun i => P.basis (x i)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp [hy.apply_zero, P.basis_one]
  | cons i m ih =>
    have h0 := hx.adjoint_apply_prod_eq_zero_of_card_lt hρ hy hxy (m := m.map (· + 1))
      (r := m.card + 1) (by simp)
    rw [Multiset.map_map, Function.comp_def] at h0
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      hx.adjoint_succ_apply_mul hρ hy hxy, h0, ih, hx.adjoint_succ, mul_zero, zero_add,
      Multiset.map_cons, Multiset.prod_cons]

/-! ### Monomials in the terms of positive index -/

/-- The monomial `∏ xᵢ₊₁`, over the entries `i` of a multiset `m`. -/
private noncomputable def monomial (P : PSHAlgebra H Ω) (x : ℕ → Ω) (m : Multiset ℕ) : H :=
  (m.map fun i => P.basis (x (i + 1))).prod

/-- Remove the zeros from `m` and lower the other entries by one. -/
private def lower (m : Multiset ℕ) : Multiset ℕ :=
  (m.filter (· ≠ 0)).map (· - 1)

private theorem lower_cons_zero (m : Multiset ℕ) : lower (0 ::ₘ m) = lower m := by
  simp [lower]

private theorem lower_cons_succ (i : ℕ) (m : Multiset ℕ) :
    lower ((i + 1) ::ₘ m) = i ::ₘ lower m := by
  simp [lower]

/-- A product of terms of `x` is a monomial in the terms of positive index, since `x₀ = 1`. -/
private theorem prod_eq_monomial_lower (hx : P.IsCanonicalSequence ρ x) (m : Multiset ℕ) :
    (m.map fun i => P.basis (x i)).prod = monomial P x (lower m) := by
  induction m using Multiset.induction_on with
  | empty => simp [lower, monomial]
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    cases i with
    | zero => rw [lower_cons_zero, hx.apply_zero, P.basis_one, one_mul]
    | succ i => rw [lower_cons_succ, monomial, monomial, Multiset.map_cons, Multiset.prod_cons]

private theorem sum_add_card_lower (m : Multiset ℕ) : (lower m).sum + (lower m).card = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [lower]
  | cons i m ih =>
    cases i with
    | zero => rw [lower_cons_zero, ih, Multiset.sum_cons, zero_add]
    | succ i =>
      rw [lower_cons_succ, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ← ih]
      omega

/-- A multiset is determined by its cardinality and `lower m`. -/
private theorem map_lower_add_replicate (m : Multiset ℕ) :
    (lower m).map (· + 1) + Multiset.replicate (m.card - (lower m).card) 0 = m := by
  have h : (lower m).map (· + 1) = m.filter (· ≠ 0) := by
    rw [lower, Multiset.map_map]
    refine (Multiset.map_congr rfl fun i hi => ?_).trans (Multiset.map_id _)
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2)
  have hm := Multiset.filter_ne_add_replicate_count m 0
  have hcard := congrArg Multiset.card hm
  rw [Multiset.card_add, Multiset.card_replicate, ← h, Multiset.card_map] at hcard
  rw [h, show m.card - (lower m).card = m.count 0 by omega, hm]

/-- The monomial of `m` has degree `∑ (i + 1) * deg ρ`, over the entries `i` of `m`. -/
private theorem monomial_mem_grading_piece (hx : P.IsCanonicalSequence ρ x) (m : Multiset ℕ) :
    monomial P x m ∈ P.grading.piece ((m.sum + m.card) * P.deg ρ) := by
  induction m using Multiset.induction_on with
  | empty => simpa [monomial] using P.one_mem_grading_piece_zero
  | cons i m ih =>
    have h := P.mul_mem_grading_piece (hx.deg_apply (i + 1) ▸ P.basis_mem_grading_piece _) ih
    rw [monomial, Multiset.map_cons, Multiset.prod_cons]
    have hdeg : ((i ::ₘ m).sum + (i ::ₘ m).card) * P.deg ρ =
        (i + 1) * P.deg ρ + (m.sum + m.card) * P.deg ρ := by
      rw [Multiset.sum_cons, Multiset.card_cons]
      ring
    rw [hdeg]
    exact h

/-! ### The subalgebra generated by the terms of positive index -/

/-- The terms of `x` lie in the subalgebra generated by those of positive index. -/
private theorem basis_mem_adjoin (hx : P.IsCanonicalSequence ρ x) (n : ℕ) :
    P.basis (x n) ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) := by
  cases n with
  | zero => rw [hx.apply_zero, P.basis_one]; exact one_mem _
  | succ n => exact Algebra.subset_adjoin ⟨n, rfl⟩

/-- Every canonical sequence over `ρ` lies in the subalgebra generated by the terms of positive
index of any other. -/
theorem basis_mem_adjoin_range (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (n : ℕ) :
    P.basis (y n) ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact hx.basis_mem_adjoin n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => rw [hy.apply_zero, P.basis_one]; exact one_mem _
  | succ n =>
    -- Solve the alternating relation for its term `x₀ * yₙ₊₁`.
    have h := hx.sum_antidiagonal_neg_one_pow_smul_mul_eq_zero hρ hy hxy n.succ_ne_zero
    rw [Nat.sum_antidiagonal_succ, pow_zero, one_smul, hx.apply_zero, P.basis_one, one_mul] at h
    generalize hS : ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ (p.1 + 1) •
      (P.basis (x (p.1 + 1)) * P.basis (y p.2)) = S at h
    have hSmem : S ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) := by
      rw [← hS]
      refine sum_mem fun p hp => Subalgebra.smul_mem _ (mul_mem (hx.basis_mem_adjoin _) ?_) _
      exact ih p.2 (by have := mem_antidiagonal.1 hp; omega)
    have hy' : P.basis (y (n + 1)) = (-1 : ℤ) • S := by
      have hS0 : S + (-1 : ℤ) • S = 0 := by
        nth_rw 1 [← one_smul ℤ S]
        rw [← add_smul, add_neg_cancel, zero_smul]
      rw [← add_zero (P.basis (y (n + 1))), ← hS0, ← add_assoc, h, zero_add]
    rw [hy']
    exact Subalgebra.smul_mem _ hSmem _

/-! ### Duality for monomials -/

/-- If pairing with `a` matches `φ` at a monomial with at most `r` factors, or if the monomial has
`r + 1` factors and `c` pairs with the lowered monomial to the missing value, then pairing with
`a + yᵣ₊₁ * c` matches `φ` there. -/
private theorem inner_add_mul_monomial (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) {r : ℕ}
    {a c : H} {k : ℤ} {m : Multiset ℕ} (hr : m.card ≤ r + 1)
    (ha : m.card ≤ r → P.inner a (monomial P x m) = k)
    (hc : m.card = r + 1 →
      P.inner c (monomial P x (lower m)) = k - P.inner a (monomial P x m)) :
    P.inner (a + P.basis (y (r + 1)) * c) (monomial P x m) = k := by
  rw [map_add, LinearMap.add_apply, ← inner_adjoint_right]
  rcases hr.lt_or_eq with hr | hr
  · have h0 := hx.adjoint_apply_prod_eq_zero_of_card_lt hρ hy hxy (m := m.map (· + 1))
      (r := r + 1) (by simpa using hr)
    rw [Multiset.map_map, Function.comp_def] at h0
    rw [ha (by omega), monomial, h0, map_zero, add_zero]
  · have h1 : P.adjoint (P.basis (y (r + 1))) (monomial P x m) = monomial P x (lower m) := by
      rw [← hr, monomial, hx.adjoint_card_apply_prod hρ hy hxy, hx.prod_eq_monomial_lower]
    rw [h1, hc hr]
    ring

/-- Every integer-valued function on the monomials of degree `n * deg ρ` in `x₁, x₂, …` is given by
pairing with a polynomial of that degree in `x₁, x₂, …`. -/
private theorem exists_inner_monomial_eq (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (n : ℕ) (φ : Multiset ℕ → ℤ) :
    ∃ a ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))),
      a ∈ P.grading.piece (n * P.deg ρ) ∧
        ∀ m : Multiset ℕ, m.sum + m.card = n → P.inner a (monomial P x m) = φ m := by
  obtain ⟨y, hy, hxy⟩ := P.exists_isCanonicalSequence_ne hρ x
  induction n using Nat.strong_induction_on generalizing φ with
  | _ n ihn =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨φ 0 • 1, Subalgebra.smul_mem _ (one_mem _) _, ?_, fun m hm => ?_⟩
    · rw [zero_mul]
      exact Submodule.smul_mem _ _ P.one_mem_grading_piece_zero
    · obtain rfl : m = 0 := Multiset.card_eq_zero.1 (by omega)
      simp [monomial, inner_one_left]
  -- Match `φ` on the monomials with at most `r` factors, by induction on `r`.
  suffices h : ∀ r : ℕ, ∃ a ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))),
      a ∈ P.grading.piece (n * P.deg ρ) ∧ ∀ m : Multiset ℕ, m.sum + m.card = n → m.card ≤ r →
        P.inner a (monomial P x m) = φ m by
    obtain ⟨a, ha, hdeg, h⟩ := h n
    exact ⟨a, ha, hdeg, fun m hm => h m hm (by omega)⟩
  intro r
  induction r with
  | zero =>
    refine ⟨0, zero_mem _, zero_mem _, fun m hm hr => ?_⟩
    obtain rfl : m = 0 := Multiset.card_eq_zero.1 (by omega)
    rw [Multiset.sum_zero, Multiset.card_zero] at hm
    omega
  | succ r ihr =>
    obtain ⟨a, ha, hdeg, h⟩ := ihr
    rcases lt_or_ge n (r + 1) with hrn | hrn
    · exact ⟨a, ha, hdeg, fun m hm _ => h m hm (by omega)⟩
    -- Correct `a` by `yᵣ₊₁ * c`, which pairs to zero with the monomials with at most `r` factors.
    let ψ (m : Multiset ℕ) : ℤ :=
      let m' := m.map (· + 1) + Multiset.replicate (r + 1 - m.card) 0
      φ m' - P.inner a (monomial P x m')
    obtain ⟨c, hc, hcdeg, hcψ⟩ := ihn (n - (r + 1)) (by omega) ψ
    refine ⟨a + P.basis (y (r + 1)) * c,
      add_mem ha (mul_mem (hx.basis_mem_adjoin_range hρ hy _) hc), add_mem hdeg ?_,
      fun m hm hr => ?_⟩
    · have hmem := P.mul_mem_grading_piece
        (hy.deg_apply (r + 1) ▸ P.basis_mem_grading_piece (y (r + 1))) hcdeg
      rwa [← add_mul, Nat.add_sub_cancel' hrn] at hmem
    refine hx.inner_add_mul_monomial hρ hy hxy hr (h m hm) fun hr => ?_
    have h2 := hcψ (lower m) (by rw [sum_add_card_lower]; omega)
    have h3 := map_lower_add_replicate m
    rw [hr] at h3
    simpa only [ψ, h3] using h2

/-- The values of `aeval` on the monomials of the polynomial ring. -/
private theorem aeval_monomial_eq (P : PSHAlgebra H Ω) (x : ℕ → Ω) (e : ℕ →₀ ℕ) :
    MvPolynomial.aeval (fun i => P.basis (x (i + 1))) (MvPolynomial.monomial e (1 : ℤ)) =
      monomial P x (Finsupp.toMultiset e) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, monomial, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _]

/-- Every integer-valued function on the monomials of degree `n * deg ρ` in `x₁, x₂, …` is given by
pairing with a polynomial in `x₁, x₂, …` that is orthogonal to the monomials of other degrees. -/
private theorem exists_inner_monomial_eq_ite (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (n : ℕ) (φ : Multiset ℕ → ℤ) :
    ∃ a ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))), ∀ m : Multiset ℕ,
      P.inner a (monomial P x m) = if m.sum + m.card = n then φ m else 0 := by
  obtain ⟨a, ha, hdeg, h⟩ := hx.exists_inner_monomial_eq hρ n φ
  refine ⟨a, ha, fun m => ?_⟩
  split_ifs with hm
  · exact h m hm
  · refine P.inner_eq_zero_of_mem_grading_piece hdeg (hx.monomial_mem_grading_piece m) fun heq => ?_
    exact hm (Nat.eq_of_mul_eq_mul_right (P.isPrimitiveElem_basis_iff.1 hρ).1 heq).symm

/-! ### Algebraic independence -/

/-- The terms `x₁, x₂, …` of a canonical sequence over a primitive basis element satisfy no
polynomial relation over `ℤ`. -/
theorem aeval_injective (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) :
    Function.Injective
      (MvPolynomial.aeval (R := ℤ) fun i => P.basis (x (i + 1)) : MvPolynomial ℕ ℤ →ₐ[ℤ] H) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => MvPolynomial.ext _ _ fun e => ?_
  -- Pairing with the member at `e` of a dual family extracts the coefficient of `p` at `e`.
  obtain ⟨a, -, ha⟩ := hx.exists_inner_monomial_eq_ite hρ
    ((Finsupp.toMultiset e).sum + (Finsupp.toMultiset e).card)
    fun m => if m = Finsupp.toMultiset e then 1 else 0
  have h : P.inner a ∘ₗ (MvPolynomial.aeval (R := ℤ) fun i => P.basis (x (i + 1))).toLinearMap =
      MvPolynomial.lcoeff ℤ e := by
    refine (MvPolynomial.basisMonomials ℕ ℤ).ext fun e' => ?_
    rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      aeval_monomial_eq, ha, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    rcases eq_or_ne e' e with rfl | hne
    · simp
    · have h' : Finsupp.toMultiset e' ≠ Finsupp.toMultiset e :=
        (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp).ne hne
      simp only [ite_eq_right h', ite_self, ite_eq_right hne.symm]
  have hpe := LinearMap.congr_fun h p
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hp, map_zero, MvPolynomial.lcoeff_apply]
    at hpe
  exact hpe.symm

/-! ### Generation -/

section Primary

variable {ρ : P.primitives}

/-- The basis elements occurring in a polynomial in `x₁, x₂, …` are `ρ`-primary. -/
private theorem mem_primaryBasis_of_repr_ne_zero (hx : P.IsCanonicalSequence ρ x) {z : H}
    (hz : z ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1)))) {β : Ω}
    (hβ : P.basis.repr z β ≠ 0) : β ∈ P.primaryBasis ρ := by
  induction hz using Algebra.adjoin_induction generalizing β with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [Module.Basis.repr_self] at hβ
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβ
    exact P.mem_primaryBasis.2 fun σ hσ => hx.adjoint_basis_apply_eq_zero_of_ne
      (P.isPrimitiveElem_basis ρ) (P.isPrimitiveElem_basis σ) (Subtype.coe_ne_coe.2 hσ) (i + 1)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, repr_one, Finsupp.smul_single] at hβ
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hβ
    exact P.one_mem_primaryBasis ρ
  | add z z' _ _ hz hz' =>
    rw [map_add, add_apply] at hβ
    by_cases h : P.basis.repr z β = 0
    · exact hz' fun h' => hβ (by rw [h, h', add_zero])
    · exact hz h
  | mul z z' _ _ hz hz' =>
    obtain ⟨α, γ, hα, hγ, h⟩ := P.basis.exists_repr_ne_zero_of_repr_mul_ne_zero hβ
    exact (P.mem_primaryBasis_iff_of_repr_mul_ne_zero h).2 ⟨hz hα, hz' hγ⟩

/-- A basis element is a polynomial in the terms `x₁, x₂, …` of a canonical sequence over `ρ`
exactly when it is `ρ`-primary. -/
theorem basis_mem_adjoin_iff (hx : P.IsCanonicalSequence ρ x) {α : Ω} :
    P.basis α ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) ↔
      α ∈ P.primaryBasis ρ := by
  refine ⟨fun h => hx.mem_primaryBasis_of_repr_ne_zero h (by simp), fun hα => ?_⟩
  obtain ⟨n, hn⟩ := P.deg_dvd_deg_of_mem_primaryBasis hα
  -- Choose a polynomial `a` in `x₁, x₂, …` that pairs with all such polynomials as `α` does.
  obtain ⟨a, ha, haα⟩ := hx.exists_inner_monomial_eq_ite (P.isPrimitiveElem_basis ρ) n
    fun m => P.inner (P.basis α) (monomial P x m)
  have key {z : H} (hz : z ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1)))) :
      P.inner a z = P.inner (P.basis α) z := by
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    have h : P.inner a ∘ₗ (MvPolynomial.aeval (R := ℤ) fun i => P.basis (x (i + 1))).toLinearMap =
        P.inner (P.basis α) ∘ₗ
          (MvPolynomial.aeval (R := ℤ) fun i => P.basis (x (i + 1))).toLinearMap := by
      refine (MvPolynomial.basisMonomials ℕ ℤ).ext fun e => ?_
      rw [MvPolynomial.coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, aeval_monomial_eq, haα]
      split_ifs with hm
      · rfl
      · refine (P.inner_eq_zero_of_mem_grading_piece (P.basis_mem_grading_piece α)
          (hx.monomial_mem_grading_piece _) fun heq => hm ?_).symm
        rw [hn, Nat.mul_comm] at heq
        exact (Nat.eq_of_mul_eq_mul_right (P.deg_primitives_pos ρ) heq).symm
    exact LinearMap.congr_fun h p
  rcases P.inner_self_eq_repr_iff.1 ((key ha).trans (P.inner_basis_left α a)) with rfl | h
  · -- `α` occurs in a power of `ρ = x₁`, so it does not pair to zero with all polynomials.
    obtain ⟨k, hk⟩ := P.mem_primaryBasis_iff_exists_repr_pow_ne_zero.1 hα
    refine absurd ?_ hk
    rw [← inner_basis_left, ← key (pow_mem (hx.apply_one ▸ hx.basis_mem_adjoin 1) k), map_zero,
      LinearMap.zero_apply]
  · exact h ▸ ha

/-- The subalgebra generated by the terms `x₁, x₂, …` of a canonical sequence over `ρ` is the span
of the `ρ`-primary basis elements. -/
theorem toSubmodule_adjoin_eq_span (hx : P.IsCanonicalSequence ρ x) :
    (Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1)))).toSubmodule =
      Submodule.span ℤ (P.basis '' P.primaryBasis ρ) := by
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · exact P.basis.mem_span_image.2 fun β hβ =>
      hx.mem_primaryBasis_of_repr_ne_zero hz (Finsupp.mem_support_iff.1 hβ)
  · rintro _ ⟨α, hα, rfl⟩
    exact hx.basis_mem_adjoin_iff.2 hα

end Primary

/-! ### A single primitive basis element -/

/-- If `ρ` is the only primitive basis element of `H`, then the terms `x₁, x₂, …` of a canonical
sequence over `ρ` generate `H`. -/
theorem adjoin_eq_top (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x) :
    Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) = ⊤ := by
  have hρ : ρ ∈ P.primitives := h ▸ Set.mem_singleton ρ
  rw [← Algebra.toSubmodule_eq_top, eq_top_iff, ← P.basis.span_eq, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  refine (basis_mem_adjoin_iff (ρ := ⟨ρ, hρ⟩) hx).2 <| P.mem_primaryBasis.2 fun σ hσ =>
    (hσ (Subtype.ext ?_)).elim
  simpa [h] using σ.property

/-- If `ρ` is the only primitive basis element of `H` and `x` is a canonical sequence over `ρ`, then
`H` is the polynomial ring `ℤ[x₁, x₂, …]`: the variable `Xᵢ` goes to `xᵢ₊₁`. -/
noncomputable def mvPolynomialEquiv (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x) :
    MvPolynomial ℕ ℤ ≃ₐ[ℤ] H :=
  AlgEquiv.ofBijective (MvPolynomial.aeval fun i => P.basis (x (i + 1)))
    ⟨hx.aeval_injective (P.mem_primitives.1 (h ▸ Set.mem_singleton ρ)), by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hx.adjoin_eq_top h]⟩

/-- `mvPolynomialEquiv` is evaluation at `x₁, x₂, …`. -/
theorem mvPolynomialEquiv_apply (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (p : MvPolynomial ℕ ℤ) :
    hx.mvPolynomialEquiv h p = MvPolynomial.aeval (fun i => P.basis (x (i + 1))) p :=
  (rfl)

@[simp]
theorem mvPolynomialEquiv_X (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x) (i : ℕ) :
    hx.mvPolynomialEquiv h (MvPolynomial.X i) = P.basis (x (i + 1)) := by
  rw [mvPolynomialEquiv_apply, MvPolynomial.aeval_X]

@[simp]
theorem mvPolynomialEquiv_symm_basis (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (i : ℕ) : (hx.mvPolynomialEquiv h).symm (P.basis (x (i + 1))) = MvPolynomial.X i := by
  rw [AlgEquiv.symm_apply_eq, mvPolynomialEquiv_X]

end CommSemiring

/-- **The terms `x₁, x₂, …` of a canonical sequence over a primitive basis element are algebraically
independent over `ℤ`.** This is `aeval_injective`, for a PSH-algebra whose carrier is given as a
ring. -/
theorem algebraicIndependent {H Ω : Type*} [CommRing H] [Bialgebra ℤ H] {P : PSHAlgebra H Ω}
    {ρ : Ω} {x : ℕ → Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) :
    AlgebraicIndependent ℤ fun i => P.basis (x (i + 1)) :=
  algebraicIndependent_iff_injective_aeval.2 (hx.aeval_injective hρ)

end IsCanonicalSequence

end PSHAlgebra

end TauCeti
