/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Coset
public import TauCeti.RingTheory.MvPolynomial.Ideal.HilbertFunction
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# The Hilbert function of the coset ideals

The zero estimate in the rank argument of Waldschmidt's proof (W00 §9.2.3) works on
`G = 𝔾ₐᵐ × 𝔾ₘ`, with polynomial ring `K[z₀, …, zₙ, Y]` and torus coordinate `Y` (the variable
`none`). Polynomials are measured by their bidegree: the total degree in the `zᵢ` and the degree
in `Y`. These are the multidegrees for the weights `TauCeti.waldschmidtWeight`, which give `zᵢ`
the weight `(1, 0)` and `Y` the weight `(0, 1)`; they are block weights, so the Hilbert function
`H(J; D)` and the Hilbert–Samuel polynomial along `t • D` of the file
`TauCeti.RingTheory.MvPolynomial.Ideal.HilbertFunction` are available for them.

This file computes these for the ideals `J(u, a)` of the cosets `(u, a) · (U × μ_N)`
(`Submodule.waldschmidtCosetIdeal`) over a field `K`, and their finite intersections, the ideals
of the finite unions `Σ + G*` of translates of an algebraic subgroup `G* = U × μ_N` (W00, Lemma 5.10
for one torus factor). With `e = dim U`,

`H(J(u, a); D) = (D₀ + e choose e) · M`, with `M = D₁ + 1` if `N = 0` and `M = min (D₁ + 1) N`
otherwise

(`TauCeti.multiWeightHilbertFunction_waldschmidtCosetIdeal`). Indeed, choosing coordinates on
`u + U`, the affine substitution `zⱼ ↦ (u + g x)ⱼ` (with `g : Kᵉ ≃ U`) and `Y ↦ Y` identifies
`J(u, a)` with the preimage of the ideal `(Y^N - a^N)` of `K[x₁, …, xₑ, Y]` and preserves the
bidegree filtration, and modulo `Y^N - a^N` the monomials `xᵗ Yᵏ` with `|t| ≤ D₀`, `k ≤ D₁` and
`k < N` (when `N ≠ 0`) form a basis of the polynomials of bidegree at most `D`.

When the cosets are distinct, their ideals are pairwise comaximal
(`Submodule.isCoprime_waldschmidtCosetIdeal_iff`), and the Hilbert function of the intersection
is, up to a bounded shift of the multidegree, the sum of the Hilbert functions. Hence, when both
entries of `D` are positive, the Hilbert–Samuel polynomial of the intersection of `s` coset ideals
of `G*` along `t • D` has degree `e + 1` and leading coefficient `s D₀ᵉ D₁ / e!` if `N = 0`, and
degree `e` and leading coefficient `s D₀ᵉ N / e!` if `N ≠ 0`
(`TauCeti.natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`,
`TauCeti.leadingCoeff_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`). The degree `r`
is the dimension of the union of the cosets, and `r!` times the leading coefficient is its
normalized multidegree `𝓗(J; D)` of W00 §8.2.2: `s (e + 1) D₀ᵉ D₁` if `N = 0` and `s D₀ᵉ N` if
`N ≠ 0`. These are the quantities `H(G*; T₀, 2T₁) · #Σ` that the zero estimate compares with the
number of interpolation points.

The stabilizer argument producing `G*` (W00 §8.4.1) and the final full-rank assembly of the
interpolation matrix are not treated here.

## Main definitions

* `TauCeti.waldschmidtWeight`: the bidegree weights on `K[z₀, …, zₙ, Y]`.

## Main results

* `TauCeti.multiWeightHilbertFunction_waldschmidtCosetIdeal`: the Hilbert function of a coset
  ideal.
* `TauCeti.natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`,
  `TauCeti.leadingCoeff_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`: the degree and
  leading coefficient of the Hilbert–Samuel polynomial of a finite union of cosets.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.2, Lemma 5.10, and §8.2.2 (chapters by D. Roy), and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Module

namespace TauCeti

/-- The bidegree weights on `K[zᵢ, Y]`, the polynomial ring in the variables `some i` (the `zᵢ`)
and `none` (the torus coordinate `Y`): `zᵢ` has weight `(1, 0)` and `Y` has weight `(0, 1)`, so
that the multidegree of a polynomial is its total degree in the `zᵢ` and its degree in `Y`. -/
@[expose] def waldschmidtWeight (ι : Type*) (k : Fin 2) (i : Option ι) : ℕ :=
  i.elim (if k = 1 then 1 else 0) fun _ ↦ if k = 0 then 1 else 0

variable {ι : Type*}

@[simp] theorem waldschmidtWeight_zero_some (i : ι) : waldschmidtWeight ι 0 (some i) = 1 := rfl
@[simp] theorem waldschmidtWeight_zero_none : waldschmidtWeight ι 0 none = 0 := rfl
@[simp] theorem waldschmidtWeight_one_some (i : ι) : waldschmidtWeight ι 1 (some i) = 0 := rfl
@[simp] theorem waldschmidtWeight_one_none : waldschmidtWeight ι 1 none = 1 := rfl

/-- The bidegree weights are at most `1`. -/
theorem waldschmidtWeight_le_one (k : Fin 2) (i : Option ι) : waldschmidtWeight ι k i ≤ 1 := by
  cases i <;> fin_cases k <;> simp

/-- Each variable has a nonzero bidegree weight in at most one entry, so these are block weights. -/
theorem exists_forall_ne_waldschmidtWeight_eq_zero (i : Option ι) :
    ∃ k, ∀ k', k' ≠ k → waldschmidtWeight ι k' i = 0 := by
  cases i with
  | none => exact ⟨1, fun k hk ↦ by fin_cases k <;> simp_all⟩
  | some i => exact ⟨0, fun k hk ↦ by fin_cases k <;> simp_all⟩

/-- Each variable has a nonzero bidegree weight in some entry. -/
theorem exists_waldschmidtWeight_ne_zero (i : Option ι) : ∃ k, waldschmidtWeight ι k i ≠ 0 := by
  cases i with
  | none => exact ⟨1, by simp⟩
  | some i => exact ⟨0, by simp⟩

/-- The first entry of the multidegree of a monomial is its total degree in the `zᵢ`. -/
theorem weight_waldschmidtWeight_zero (v : Option ι →₀ ℕ) :
    Finsupp.weight (waldschmidtWeight ι 0) v = v.some.degree := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, Finsupp.some_add]
  | single i c => cases i <;> simp [Finsupp.weight_single]

/-- The second entry of the multidegree of a monomial is its degree in `Y`. -/
theorem weight_waldschmidtWeight_one (v : Option ι →₀ ℕ) :
    Finsupp.weight (waldschmidtWeight ι 1) v = v none := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i c => cases i <;> simp [Finsupp.weight_single]

section Subst

variable {K : Type*} [Field K] {σ τ : Type*} [Fintype σ] [DecidableEq σ]

/-- The substitution `Y ↦ Y`, `zⱼ ↦ (A x)ⱼ` along an affine map `A`. -/
private noncomputable def optionCompMvPolynomial (A : (σ → K) →ᵃ[K] (τ → K)) :
    _root_.MvPolynomial (Option τ) K →ₐ[K] _root_.MvPolynomial (Option σ) K :=
  aeval fun i ↦ i.elim (X none) fun j ↦ rename some (A.compMvPolynomial (X j))

private theorem optionCompMvPolynomial_apply (A : (σ → K) →ᵃ[K] (τ → K))
    (p : _root_.MvPolynomial (Option τ) K) :
    optionCompMvPolynomial A p =
      aeval (fun i ↦ i.elim (X none) fun j ↦ rename some (A.compMvPolynomial (X j))) p :=
  (rfl)

private theorem optionCompMvPolynomial_X_none (A : (σ → K) →ᵃ[K] (τ → K)) :
    optionCompMvPolynomial A (X none) = X none := by
  simp [optionCompMvPolynomial]

private theorem optionCompMvPolynomial_rename_some (A : (σ → K) →ᵃ[K] (τ → K))
    (p : _root_.MvPolynomial τ K) :
    optionCompMvPolynomial A (rename some p) = rename some (A.compMvPolynomial p) := by
  have : (optionCompMvPolynomial A).comp (rename some) =
      (rename some).comp A.compMvPolynomial := by
    ext j
    simp [optionCompMvPolynomial]
  exact congr($this p)

private theorem optionCompMvPolynomial_comp {ρ : Type*} [Fintype τ] [DecidableEq τ]
    (A : (σ → K) →ᵃ[K] (τ → K)) (B : (τ → K) →ᵃ[K] (ρ → K)) (p : _root_.MvPolynomial (Option ρ) K) :
    optionCompMvPolynomial A (optionCompMvPolynomial B p) =
      optionCompMvPolynomial (B.comp A) p := by
  have : (optionCompMvPolynomial A).comp (optionCompMvPolynomial B) =
      optionCompMvPolynomial (B.comp A) := by
    ext (_ | j)
    · simp [optionCompMvPolynomial_X_none]
    · simp only [AlgHom.comp_apply]
      rw [show (X (some j) : _root_.MvPolynomial (Option ρ) K) = rename some (X j) by simp,
        optionCompMvPolynomial_rename_some, optionCompMvPolynomial_rename_some,
        optionCompMvPolynomial_rename_some, AffineMap.compMvPolynomial_comp_apply]
  exact congr($this p)

private theorem optionCompMvPolynomial_id (p : _root_.MvPolynomial (Option σ) K) :
    optionCompMvPolynomial (AffineMap.id K (σ → K)) p = p := by
  have : optionCompMvPolynomial (AffineMap.id K (σ → K)) = AlgHom.id K _ := by
    ext (_ | j)
    · simp [optionCompMvPolynomial_X_none]
    · rw [show (X (some j) : _root_.MvPolynomial (Option σ) K) = rename some (X j) by simp,
        optionCompMvPolynomial_rename_some]
      simp
  exact congr($this p)

private theorem optionCompMvPolynomial_mem_multiWeightFiltration (A : (σ → K) →ᵃ[K] (τ → K))
    {D : Fin 2 → ℕ} {p : _root_.MvPolynomial (Option τ) K}
    (hp : p ∈ MvPolynomial.multiWeightFiltration K (waldschmidtWeight τ) D) :
    optionCompMvPolynomial A p ∈ MvPolynomial.multiWeightFiltration K (waldschmidtWeight σ) D := by
  refine MvPolynomial.aeval_mem_multiWeightFiltration (fun i ↦ ?_) hp
  cases i with
  | none => exact MvPolynomial.X_mem_multiWeightFiltration none
  | some j =>
    have hX (l : σ) : (X (some l) : _root_.MvPolynomial (Option σ) K) ∈
        MvPolynomial.multiWeightFiltration K (waldschmidtWeight σ)
          fun k ↦ waldschmidtWeight τ k (some j) :=
      MvPolynomial.X_mem_multiWeightFiltration (some l)
    simp only [Option.elim_some, AffineMap.compMvPolynomial_X, AffineMap.toMvPolynomial_eq_sum,
      map_add, map_sum, map_mul, rename_C, rename_X]
    refine add_mem (Submodule.sum_mem _ fun l _ ↦ ?_) (MvPolynomial.C_mem_multiWeightFiltration _ _)
    rw [C_mul']
    exact Submodule.smul_mem _ _ (hX l)

end Subst

section Standard

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The exponents of the monomials `zᵗ Yᵏ` with `|τ| ≤ D 0`, `k ≤ D 1` and, for `N ≠ 0`, `k < N`. -/
private def reducedExponents (N : ℕ) (D : Fin 2 → ℕ) : Set (Option ι →₀ ℕ) :=
  {v | v.some.degree ≤ D 0 ∧ v none ≤ D 1 ∧ (N ≠ 0 → v none < N)}

omit [Fintype ι] in
private theorem monomial_optionElim (y : ℕ) (f : ι →₀ ℕ) :
    (monomial (Finsupp.optionElim y f) 1 : _root_.MvPolynomial (Option ι) K) =
      monomial (Finsupp.optionElim 0 f) 1 * X none ^ y := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    show Finsupp.optionElim y f = Finsupp.optionElim 0 f + Finsupp.single none y from
      Finsupp.ext fun i ↦ by cases i <;> simp]

omit [Fintype ι] in
private theorem restrictSupport_reducedExponents_le (N : ℕ) (D : Fin 2 → ℕ) :
    restrictSupport K (reducedExponents (ι := ι) N D) ≤
      MvPolynomial.multiWeightFiltration K (waldschmidtWeight ι) D := by
  rw [MvPolynomial.multiWeightFiltration_eq_restrictSupport]
  refine restrictSupport_mono K fun v hv k ↦ ?_
  fin_cases k
  · simpa [weight_waldschmidtWeight_zero] using hv.1
  · simpa [weight_waldschmidtWeight_one] using hv.2.1

omit [Fintype ι] in
/-- Modulo `Y^N - a^N`, every polynomial of multidegree at most `D` is congruent to one supported
on the reduced exponents. -/
private theorem map_multiWeightFiltration_le (N : ℕ) (a : K) (D : Fin 2 → ℕ) :
    (MvPolynomial.multiWeightFiltration K (waldschmidtWeight ι) D).map
        (Ideal.Quotient.mkₐ K (Ideal.span {X none ^ N - C (a ^ N)})).toLinearMap ≤
      (restrictSupport K (reducedExponents (ι := ι) N D)).map
        (Ideal.Quotient.mkₐ K (Ideal.span {X none ^ N - C (a ^ N)})).toLinearMap := by
  rw [MvPolynomial.multiWeightFiltration_eq_restrictSupport, restrictSupport_eq_span,
    Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  obtain ⟨y, f, rfl⟩ : ∃ y f, v = Finsupp.optionElim y f :=
    ⟨v none, v.some, Finsupp.ext fun i ↦ by cases i <;> simp⟩
  have h₀ : f.degree ≤ D 0 := by simpa [weight_waldschmidtWeight_zero] using hv 0
  have h₁ : y ≤ D 1 := by simpa [weight_waldschmidtWeight_one] using hv 1
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨_, (monomial_mem_restrictSupport K).2
      (.inl ⟨by simpa using h₀, by simpa using h₁, fun h ↦ (h rfl).elim⟩), rfl⟩
  -- `Y ^ (q N + r) ≡ a ^ (q N) Y ^ r`, with `r = y % N < N`.
  refine ⟨C ((a ^ N) ^ (y / N)) * monomial (Finsupp.optionElim (y % N) f) 1, ?_, ?_⟩
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ ((monomial_mem_restrictSupport K).2 (.inl
      ⟨by simpa using h₀, by simpa using (Nat.mod_le _ _).trans h₁,
        fun _ ↦ by simpa using Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))
  · simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
    rw [monomial_optionElim y, monomial_optionElim (y % N),
      show X none ^ y = (X none ^ N) ^ (y / N) * X none ^ (y % N) by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod], map_pow C (a ^ N) (y / N),
      show ∀ M Q R P : _root_.MvPolynomial (Option ι) K,
        P ^ (y / N) * (M * R) - M * (Q ^ (y / N) * R) = -(M * R) * (Q ^ (y / N) - P ^ (y / N))
        from fun _ _ _ _ ↦ by ring]
    exact (sub_dvd_pow_sub_pow _ _ _).mul_left _

omit [Fintype ι] in
/-- A polynomial supported on the reduced exponents and divisible by `Y^N - a^N` vanishes. -/
private theorem eq_zero_of_mem_restrictSupport_of_mem_span {N : ℕ} {a : K} {D : Fin 2 → ℕ}
    {p : _root_.MvPolynomial (Option ι) K} (hp : p ∈ restrictSupport K (reducedExponents N D))
    (hJ : p ∈ Ideal.span {X none ^ N - C (a ^ N)}) : p = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hJ
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hJ
  by_contra hr
  -- The degree in `Y` of `p` is below `N`, while that of a nonzero multiple of `Y^N - a^N` is not.
  have hlt : degreeOf none (r * (X none ^ N - C (a ^ N))) < N :=
    (degreeOf_lt_iff (Nat.pos_of_ne_zero hN)).2 fun m hm ↦ (hp hm).2.2 hN
  have hq : N ≤ degreeOf none (X none ^ N - C (a ^ N) : _root_.MvPolynomial (Option ι) K) := by
    have hmem : Finsupp.single none N ∈ (X none ^ N - C (a ^ N) :
        _root_.MvPolynomial (Option ι) K).support := by
      classical
      have h₁ : (X none ^ N : _root_.MvPolynomial (Option ι) K).coeff (Finsupp.single none N) = 1 :=
        by simp [X_pow_eq_monomial]
      have h₂ : (C (a ^ N) : _root_.MvPolynomial (Option ι) K).coeff (Finsupp.single none N) = 0 :=
        by rw [coeff_C]; simp [hN]
      rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply, h₁, h₂]
      simp
    simpa using monomial_le_degreeOf none hmem
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)] at hlt
  omega

/-- There are `(D 0 + #ι choose #ι) M` reduced exponents, with `M` the number of `k ≤ D 1` with
`k < N` when `N ≠ 0`. -/
private theorem natCard_reducedExponents (N : ℕ) (D : Fin 2 → ℕ) :
    Nat.card (reducedExponents (ι := ι) N D) =
      (D 0 + Fintype.card ι).choose (Fintype.card ι) *
        if N = 0 then D 1 + 1 else min (D 1 + 1) N := by
  let M := if N = 0 then D 1 + 1 else min (D 1 + 1) N
  have hM (y : ℕ) : (y ≤ D 1 ∧ (N ≠ 0 → y < N)) ↔ y < M := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [M]
    · simp only [ne_eq, hN, not_false_eq_true, forall_const, ↓reduceIte, lt_min_iff, M]
      omega
  let e : reducedExponents (ι := ι) N D ≃ {f : ι →₀ ℕ // f.degree ≤ D 0} × Fin M :=
    { toFun v := (⟨v.val.some, v.property.1⟩, ⟨v.val none, (hM _).1 v.property.2⟩)
      invFun p := ⟨Finsupp.optionElim p.2 p.1.val, by
        refine ⟨?_, (hM _).2 ?_⟩
        · simpa using p.1.property
        · simp⟩
      left_inv v := Subtype.ext (Finsupp.ext fun i ↦ by cases i <;> simp)
      right_inv p := by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **The Hilbert function of `Y^N = a^N`** for the bidegree weights: the monomials `zᵗ Yᵏ` with
`|τ| ≤ D 0`, `k ≤ D 1` and `k < N` (when `N ≠ 0`) form a basis of the image of the polynomials of
multidegree at most `D` modulo `Y^N - a^N`. -/
private theorem multiWeightHilbertFunction_span_X_none_pow_sub_C (N : ℕ) (a : K)
    (D : Fin 2 → ℕ) :
    MvPolynomial.multiWeightHilbertFunction (waldschmidtWeight ι)
        (Ideal.span {X none ^ N - C (a ^ N)}) D =
      (D 0 + Fintype.card ι).choose (Fintype.card ι) *
        if N = 0 then D 1 + 1 else min (D 1 + 1) N := by
  set mk := (Ideal.Quotient.mkₐ K (Ideal.span {X none ^ N - C (a ^ N)} :
    Ideal (_root_.MvPolynomial (Option ι) K))).toLinearMap
  have hinj : Function.Injective (mk.domRestrict (restrictSupport K (reducedExponents N D))) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp ↦ Subtype.ext ?_
    exact eq_zero_of_mem_restrictSupport_of_mem_span p.property
      (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  rw [MvPolynomial.multiWeightHilbertFunction_def, le_antisymm (map_multiWeightFiltration_le N a D)
    (Submodule.map_mono (restrictSupport_reducedExponents_le N D)), ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj hinj, finrank_restrictSupport, natCard_reducedExponents]

end Standard

section Coset

variable {K : Type*} [Field K] {n : ℕ}

/-- **Affine coordinates on `u + U`.** There are affine maps `A : Kᵉ → Kⁿ⁺¹`, parametrizing
`u + U`, and `B : Kⁿ⁺¹ → Kᵉ` with `B ∘ A = id`, such that every `L ∈ U^⊥` is constant equal to
`L(u)` along `A`, and each coordinate of `z - A (B z)` is `L(z) - L(u)` for some `L ∈ U^⊥`. -/
private theorem exists_affineMap_coordinates (U : Submodule K (Fin (n + 1) → K))
    (u : Fin (n + 1) → K) :
    ∃ (A : (Fin (finrank K U) → K) →ᵃ[K] Fin (n + 1) → K)
      (B : (Fin (n + 1) → K) →ᵃ[K] Fin (finrank K U) → K), B.comp A = AffineMap.id K _ ∧
      (∀ L ∈ U.dualAnnihilator, L.toAffineMap.comp A = AffineMap.const K _ (L u)) ∧
      ∀ j, ∃ L ∈ U.dualAnnihilator, (AffineMap.proj j : (Fin (n + 1) → K) →ᵃ[K] K) -
        (AffineMap.proj j).comp (A.comp B) = L.toAffineMap - AffineMap.const K _ (L u) := by
  -- Coordinates `g : Kᵉ ≃ U`, a left inverse `π` of `g`, `A x = g x + u` and `B z = π (z - u)`.
  set e := finrank K U
  let g : (Fin e → K) →ₗ[K] Fin (n + 1) → K :=
    U.subtype ∘ₗ (Module.finBasis K U).equivFun.symm.toLinearMap
  have hgU (x : Fin e → K) : g x ∈ U := ((Module.finBasis K U).equivFun.symm x).property
  have hg : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp (Module.finBasis K U).equivFun.symm.injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective g hg
  have hπg (x : Fin e → K) : π (g x) = x := by rw [← LinearMap.comp_apply, hπ, LinearMap.id_apply]
  refine ⟨g.toAffineMap + AffineMap.const K _ u, π.toAffineMap - AffineMap.const K _ (π u),
    by ext x; simp [hπg], fun L hL ↦ ?_, fun j ↦ ?_⟩
  · ext x
    simp [(Submodule.mem_dualAnnihilator L).1 hL (g x) (hgU x)]
  · -- `Lⱼ = prⱼ ∘ (1 - g ∘ π)` vanishes on `U`.
    refine ⟨LinearMap.proj j ∘ₗ (LinearMap.id - g ∘ₗ π),
      (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x, g x = v := ⟨(Module.finBasis K U).equivFun ⟨v, hv⟩, by simp [g]⟩
      simp [hπg]
    · ext z
      simp
      ring

private theorem exists_waldschmidtCosetIdeal_eq_comap (U : Submodule K (Fin (n + 1) → K)) (N : ℕ)
    (u : Fin (n + 1) → K) (a : K) :
    ∃ Ψ : _root_.MvPolynomial (Option (Fin (n + 1))) K →ₐ[K]
        _root_.MvPolynomial (Option (Fin (finrank K U))) K,
      (∀ D : Fin 2 → ℕ,
        (MvPolynomial.multiWeightFiltration K (waldschmidtWeight _) D).map Ψ.toLinearMap =
          MvPolynomial.multiWeightFiltration K (waldschmidtWeight _) D) ∧
      U.waldschmidtCosetIdeal N u a =
        (Ideal.span {X none ^ N - C (a ^ N)}).comap
          (Ψ : _root_.MvPolynomial (Option (Fin (n + 1))) K →+*
            _root_.MvPolynomial (Option (Fin (finrank K U))) K) := by
  obtain ⟨A, B, hBA, hA, hAB⟩ := exists_affineMap_coordinates U u
  set Ψ := optionCompMvPolynomial A
  set Φ := optionCompMvPolynomial B
  have hΨΦ (p : _root_.MvPolynomial (Option (Fin (finrank K U))) K) : Ψ (Φ p) = p := by
    rw [optionCompMvPolynomial_comp, hBA, optionCompMvPolynomial_id]
  refine ⟨Ψ, fun D ↦ le_antisymm ?_ fun p hp ↦ ?_, le_antisymm ?_ fun p hp ↦ ?_⟩
  · exact Submodule.map_le_iff_le_comap.2 fun p hp ↦
      optionCompMvPolynomial_mem_multiWeightFiltration A hp
  · exact ⟨Φ p, optionCompMvPolynomial_mem_multiWeightFiltration B hp, hΨΦ p⟩
  · refine Submodule.waldschmidtCosetIdeal_le_iff.2 ⟨fun L hL ↦ ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simp [Ψ, optionCompMvPolynomial_rename_some, hA L hL]
    · rw [Ideal.mem_comap]
      simp [Ψ, optionCompMvPolynomial_X_none]
  · -- `Φ` maps the ideal of `Y^N = a^N` into the coset ideal, and `Φ ∘ Ψ` moves every variable
    -- by an element of the coset ideal.
    rw [Ideal.mem_comap, RingHom.coe_coe] at hp
    have h₁ : Φ (Ψ p) ∈ U.waldschmidtCosetIdeal N u a := by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hp
      rw [← hr, map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      simpa [Φ, optionCompMvPolynomial_X_none] using
        Submodule.X_none_pow_sub_C_mem_waldschmidtCosetIdeal (U := U) (N := N) (u := u) (a := a)
    have h₂ : p - Φ (Ψ p) ∈ U.waldschmidtCosetIdeal N u a := by
      have h := aeval_sub_aeval_mem p (I := U.waldschmidtCosetIdeal N u a) (x := X)
        (t := fun i ↦ i.elim (X none) fun j ↦ rename some ((A.comp B).compMvPolynomial (X j)))
      rw [aeval_X_left_apply] at h
      rw [optionCompMvPolynomial_comp, optionCompMvPolynomial_apply]
      refine h fun i ↦ ?_
      cases i with
      | none => simp
      | some j =>
        obtain ⟨L, hL, hLj⟩ := hAB j
        have := Submodule.rename_toMvPolynomial_sub_C_mem_waldschmidtCosetIdeal (N := N) (u := u)
          (a := a) hL
        rw [← rename_C (f := some), ← AffineMap.toMvPolynomial_const (σ := Fin (n + 1)), ← map_sub,
          ← AffineMap.toMvPolynomial_sub, ← hLj, AffineMap.toMvPolynomial_sub, map_sub] at this
        simpa [optionCompMvPolynomial] using this
    simpa using add_mem h₂ h₁

/-- **The Hilbert function of a coset ideal.** For the bidegree weights, the Hilbert function of
the ideal of the coset `(u, a) · (U × μ_N)` at `D` is `(D₀ + e choose e) (D₁ + 1)` if `N = 0` and
`(D₀ + e choose e) min (D₁ + 1) N` otherwise, where `e = dim U`. -/
theorem multiWeightHilbertFunction_waldschmidtCosetIdeal (U : Submodule K (Fin (n + 1) → K))
    (N : ℕ) (u : Fin (n + 1) → K) (a : K) (D : Fin 2 → ℕ) :
    MvPolynomial.multiWeightHilbertFunction (waldschmidtWeight (Fin (n + 1)))
        (U.waldschmidtCosetIdeal N u a) D =
      (D 0 + finrank K U).choose (finrank K U) * if N = 0 then D 1 + 1 else min (D 1 + 1) N := by
  obtain ⟨Ψ, hΨ, hJ⟩ := exists_waldschmidtCosetIdeal_eq_comap U N u a
  rw [hJ, MvPolynomial.multiWeightHilbertFunction_comap Ψ _ (hΨ D),
    multiWeightHilbertFunction_span_X_none_pow_sub_C, Fintype.card_fin]

/-- The Hilbert–Samuel polynomial of a coset ideal along `t • D`. -/
private theorem multiWeightHilbertPolynomial_waldschmidtCosetIdeal
    (U : Submodule K (Fin (n + 1) → K)) (N : ℕ) (u : Fin (n + 1) → K) (a : K) {D : Fin 2 → ℕ}
    (hD : D 1 ≠ 0) :
    MvPolynomial.multiWeightHilbertPolynomial (waldschmidtWeight (Fin (n + 1)))
        (U.waldschmidtCosetIdeal N u a) D =
      Polynomial.C ((finrank K U).factorial : ℚ)⁻¹ *
        (ascPochhammer ℚ (finrank K U)).comp
          (Polynomial.C (D 0 : ℚ) * Polynomial.X + Polynomial.C 1) *
          if N = 0 then Polynomial.C (D 1 : ℚ) * Polynomial.X + Polynomial.C 1
          else Polynomial.C (N : ℚ) := by
  refine MvPolynomial.multiWeightHilbertPolynomial_eq_of_eventually
    (Filter.eventually_ge_atTop N |>.mono fun t ht ↦ ?_)
  rw [multiWeightHilbertFunction_waldschmidtCosetIdeal]
  set e := finrank K U
  have hasc : (ascPochhammer ℚ e).eval ((t * D 0 : ℕ) + 1 : ℚ) =
      e.factorial * ((t * D 0 + e).choose e : ℚ) := by
    rw [← Nat.cast_add_one, ← Nat.cast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hfac : (e.factorial : ℚ) ≠ 0 := by positivity
  have hev : ((ascPochhammer ℚ e).comp
      (Polynomial.C (D 0 : ℚ) * Polynomial.X + Polynomial.C 1)).eval (t : ℚ) =
      e.factorial * ((t * D 0 + e).choose e : ℚ) := by
    rw [Polynomial.eval_comp, ← hasc]
    simp [mul_comm]
  rw [Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, hev]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp
    field_simp
  · have hmin : min (t * D 1 + 1) N = N :=
      min_eq_right (ht.trans (Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero hD)) |>.trans
        (Nat.le_succ _))
    simp only [hN, ite_false, Pi.smul_apply, smul_eq_mul, hmin, Polynomial.eval_C]
    push_cast
    field_simp

/-- The polynomial `(ascPochhammer ℚ e).comp (d X + 1)`, whose value at `t` is
`e! (d t + e choose e)`, has degree `e` and leading coefficient `dᵉ`. -/
private theorem natDegree_leadingCoeff_ascPochhammer_comp (e : ℕ) {d : ℚ} (hd : d ≠ 0) :
    ((ascPochhammer ℚ e).comp (Polynomial.C d * Polynomial.X + Polynomial.C 1)).natDegree = e ∧
      ((ascPochhammer ℚ e).comp
        (Polynomial.C d * Polynomial.X + Polynomial.C 1)).leadingCoeff = d ^ e := by
  refine ⟨by rw [Polynomial.natDegree_comp, Polynomial.natDegree_linear hd]; simp, ?_⟩
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear hd]; exact one_ne_zero),
    Polynomial.leadingCoeff_linear hd, (monic_ascPochhammer ℚ e).leadingCoeff]
  simp

variable {U : Submodule K (Fin (n + 1) → K)} {N : ℕ} {ι : Type*} [Fintype ι]
  {u : ι → Fin (n + 1) → K} {a : ι → K} {D : Fin 2 → ℕ}

/-- The sum of the Hilbert–Samuel polynomials of `#ι` coset ideals of `U × μ_N`. -/
private theorem sum_multiWeightHilbertPolynomial_waldschmidtCosetIdeal (hD : D 1 ≠ 0) :
    ∑ i, MvPolynomial.multiWeightHilbertPolynomial (waldschmidtWeight (Fin (n + 1)))
        (U.waldschmidtCosetIdeal N (u i) (a i)) D =
      Polynomial.C ((Fintype.card ι : ℚ) * ((finrank K U).factorial : ℚ)⁻¹) *
        ((ascPochhammer ℚ (finrank K U)).comp
          (Polynomial.C (D 0 : ℚ) * Polynomial.X + Polynomial.C 1) *
          if N = 0 then Polynomial.C (D 1 : ℚ) * Polynomial.X + Polynomial.C 1
          else Polynomial.C (N : ℚ)) := by
  simp_rw [multiWeightHilbertPolynomial_waldschmidtCosetIdeal U N _ _ hD]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [map_mul, map_natCast]
  ring

omit [Fintype ι] in
/-- **Degree of the Hilbert–Samuel polynomial of a union of cosets.** For a nonempty finite family
of cosets of `U × μ_N` and a bidegree `D` with positive entries, the Hilbert–Samuel polynomial of
the intersection of their ideals along `t • D` has degree `dim U + 1` if `N = 0` and `dim U`
otherwise: the dimension of the union of the cosets (W00, Lemma 5.10). -/
theorem natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal [Finite ι] [Nonempty ι]
    (hD : ∀ k, D k ≠ 0) :
    (MvPolynomial.multiWeightHilbertPolynomial (waldschmidtWeight (Fin (n + 1)))
        (⨅ i, U.waldschmidtCosetIdeal N (u i) (a i)) D).natDegree =
      finrank K U + if N = 0 then 1 else 0 := by
  have := Fintype.ofFinite ι
  rw [MvPolynomial.natDegree_multiWeightHilbertPolynomial_iInf waldschmidtWeight_le_one
    exists_forall_ne_waldschmidtWeight_eq_zero exists_waldschmidtWeight_ne_zero,
    sum_multiWeightHilbertPolynomial_waldschmidtCosetIdeal (hD 1),
    Polynomial.natDegree_C_mul (by positivity)]
  obtain ⟨hA, hA'⟩ := natDegree_leadingCoeff_ascPochhammer_comp (finrank K U)
    (d := (D 0 : ℚ)) (by exact_mod_cast hD 0)
  have hA₀ := Polynomial.leadingCoeff_ne_zero.1 (hA' ▸ pow_ne_zero _ (by exact_mod_cast hD 0))
  rcases eq_or_ne N 0 with rfl | hN
  · have hD₁ : (D 1 : ℚ) ≠ 0 := by exact_mod_cast hD 1
    simp only [↓reduceIte]
    rw [Polynomial.natDegree_mul hA₀ (Polynomial.leadingCoeff_ne_zero.1
      (by rwa [Polynomial.leadingCoeff_linear hD₁])), hA, Polynomial.natDegree_linear hD₁]
  · simp only [hN, ↓reduceIte]
    rw [Polynomial.natDegree_mul_C (by exact_mod_cast hN), hA, add_zero]

/-- **Leading coefficient of the Hilbert–Samuel polynomial of a union of cosets.** For `s`
distinct cosets of `U × μ_N` and a bidegree `D` with positive entries, the Hilbert–Samuel
polynomial of the intersection of their ideals along `t • D` has leading coefficient
`s D₀ᵉ D₁ / e!` if `N = 0` and `s D₀ᵉ N / e!` otherwise, where `e = dim U`. Multiplied by the
factorial of the degree, `(e + 1)!` if `N = 0` and `e!` otherwise, this gives the normalized
multidegree of the union of the cosets, `s (e + 1) D₀ᵉ D₁` and `s D₀ᵉ N` respectively (W00,
Lemma 5.10 and §8.2.2). -/
theorem leadingCoeff_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal
    (hJ : Pairwise fun i j ↦
      U.waldschmidtCosetIdeal N (u i) (a i) ≠ U.waldschmidtCosetIdeal N (u j) (a j))
    (hD : ∀ k, D k ≠ 0) :
    (MvPolynomial.multiWeightHilbertPolynomial (waldschmidtWeight (Fin (n + 1)))
        (⨅ i, U.waldschmidtCosetIdeal N (u i) (a i)) D).leadingCoeff =
      Fintype.card ι * D 0 ^ finrank K U * (if N = 0 then D 1 else N) /
        (finrank K U).factorial := by
  rw [MvPolynomial.leadingCoeff_multiWeightHilbertPolynomial_iInf waldschmidtWeight_le_one
    exists_forall_ne_waldschmidtWeight_eq_zero exists_waldschmidtWeight_ne_zero
    (fun i j h ↦ Submodule.isCoprime_waldschmidtCosetIdeal_iff.2 (hJ h)) hD,
    sum_multiWeightHilbertPolynomial_waldschmidtCosetIdeal (hD 1), Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (natDegree_leadingCoeff_ascPochhammer_comp (finrank K U) (d := (D 0 : ℚ))
      (by exact_mod_cast hD 0)).2]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte]
    rw [Polynomial.leadingCoeff_linear (by exact_mod_cast hD 1)]
    ring
  · simp only [hN, ↓reduceIte]
    rw [Polynomial.leadingCoeff_C]
    ring

end Coset

end TauCeti
