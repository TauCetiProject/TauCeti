/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Coset
public import TauCeti.RingTheory.MvPolynomial.Ideal.HilbertFunction
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# The Hilbert function of the coset ideals

The zero estimate in the rank argument of Waldschmidt's proof (W00 §9.2.3) works on
`G = 𝔾ₐᵐ × 𝔾ₘ`, with polynomial ring `K[z₀, …, zₙ, Y]` and torus coordinate `Y` (the variable
`none`). Polynomials are measured by their bidegree: the total degree in the `zᵢ` and the degree
in `Y`. These are the multidegrees for the weights `TauCeti.waldschmidtWeight`, which give `zᵢ`
the weight `(1, 0)` and `Y` the weight `(0, 1)`; they are block weights, so the Hilbert function
`H(J; D)` and the Hilbert–Samuel polynomial along `t • D` of the file
`TauCeti.RingTheory.MvPolynomial.Ideal.HilbertFunction` are available for them.

This file computes the Hilbert function of the coset ideals
`J(u, a) = (L(z) - L(u) : L ∈ U^⊥) + (Y^N - a^N)` (`Submodule.waldschmidtCosetIdeal`) over a
field `K`, and the degree and leading coefficient of the Hilbert–Samuel polynomial of their finite
intersections (W00, Lemma 5.10 for one torus factor). When `K` is algebraically closed of
characteristic zero and `a ≠ 0`, `J(u, a)` is the vanishing ideal of the coset `(u, a) · (U × μ_N)`
and these intersections are the ideals of the finite unions `Σ + G*` of translates of the
algebraic subgroup `G* = U × μ_N`; as in `Coset.lean`, this geometric reading is not proved here
and is not used. With `e = dim U`,

`H(J(u, a); D) = (D₀ + e choose e) · M`, with `M = D₁ + 1` if `N = 0` and `M = min (D₁ + 1) N`
otherwise

(`TauCeti.multiWeightHilbertFunction_waldschmidtCosetIdeal`). Indeed, choosing coordinates on
`u + U`, the affine substitution `zⱼ ↦ (u + g x)ⱼ` (with `g : Kᵉ ≃ U`) and `Y ↦ Y` identifies
`J(u, a)` with the preimage of the ideal `(Y^N - a^N)` of `K[x₁, …, xₑ, Y]` and preserves the
bidegree filtration, and modulo `Y^N - a^N` the monomials `xᵗ Yᵏ` with `|t| ≤ D₀`, `k ≤ D₁` and
`k < N` (when `N ≠ 0`) form a basis of the polynomials of bidegree at most `D`.

When the coset ideals are distinct, they are pairwise comaximal
(`Submodule.isCoprime_waldschmidtCosetIdeal_iff`), and the Hilbert function of the intersection
is, up to a bounded shift of the multidegree, the sum of the Hilbert functions. Hence, when both
entries of `D` are positive, the Hilbert–Samuel polynomial of the intersection of `s` distinct
coset ideals of `U × μ_N` along `t • D` has leading coefficient `s D₀ᵉ D₁ / e!` if `N = 0` and
`s D₀ᵉ N / e!` if `N ≠ 0`
(`TauCeti.leadingCoeff_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`) and, when
`s > 0` (the coset ideals need not be distinct for this), degree `e + 1` if `N = 0` and `e` if
`N ≠ 0` (`TauCeti.natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`). Under the
geometric reading above and for `s > 0`, the degree `r` is the dimension of the union of the
cosets, and `r!` times the leading coefficient is its normalized multidegree `𝓗(J; D)` of W00
§8.2.2: `s (e + 1) D₀ᵉ D₁` if `N = 0` and `s D₀ᵉ N` if `N ≠ 0`. This is the quantity
`#((Σ + G*) / G*) · H(G*; T)` of the zero estimate (W00 §9.2.3, Step 3, from Theorem 8.1), which
bounds it, multiplied by the multiplicity factor `(S₀ + ℓ choose ℓ)`, by the normalized
multidegree `H(G; T)` of the ambient group.

The stabilizer argument producing `G*` (W00 §8.4.1) and the final full-rank assembly of the
interpolation matrix are not treated here.

## Main definitions

* `TauCeti.waldschmidtWeight`: the bidegree weights on `K[z₀, …, zₙ, Y]`.

## Main results

* `TauCeti.multiWeightHilbertFunction_waldschmidtCosetIdeal`: the Hilbert function of a coset
  ideal.
* `TauCeti.natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`,
  `TauCeti.leadingCoeff_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`: the degree and
  leading coefficient of the Hilbert–Samuel polynomial of a finite intersection of coset ideals.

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
def waldschmidtWeight (ι : Type*) (k : Fin 2) (i : Option ι) : ℕ :=
  i.elim (if k = 1 then 1 else 0) fun _ ↦ if k = 0 then 1 else 0

variable {ι : Type*}

@[simp] theorem waldschmidtWeight_zero_some (i : ι) : waldschmidtWeight ι 0 (some i) = 1 := (rfl)
@[simp] theorem waldschmidtWeight_zero_none : waldschmidtWeight ι 0 none = 0 := (rfl)
@[simp] theorem waldschmidtWeight_one_some (i : ι) : waldschmidtWeight ι 1 (some i) = 0 := (rfl)
@[simp] theorem waldschmidtWeight_one_none : waldschmidtWeight ι 1 none = 1 := (rfl)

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
@[simp] theorem weight_waldschmidtWeight_zero (v : Option ι →₀ ℕ) :
    Finsupp.weight (waldschmidtWeight ι 0) v = v.some.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul]
  simp [Finsupp.degree_apply, Finsupp.sum]

/-- The second entry of the multidegree of a monomial is its degree in `Y`. -/
@[simp] theorem weight_waldschmidtWeight_one (v : Option ι →₀ ℕ) :
    Finsupp.weight (waldschmidtWeight ι 1) v = v none := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul]
  simp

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

/-- The exponents of the monomials `zᵗ Yᵏ` with `|t| ≤ D 0`, `k ≤ D 1` and, for `N ≠ 0`, `k < N`. -/
private def reducedExponents (N : ℕ) (D : Fin 2 → ℕ) : Set (Option ι →₀ ℕ) :=
  {v | v.some.degree ≤ D 0 ∧ v none ≤ D 1 ∧ (N ≠ 0 → v none < N)}

omit [Fintype ι] in
private theorem monomial_optionElim (y : ℕ) (f : ι →₀ ℕ) :
    (monomial (Finsupp.optionElim y f) 1 : _root_.MvPolynomial (Option ι) K) =
      monomial (Finsupp.optionElim 0 f) 1 * X none ^ y := by
  rw [← monomial_add_single, ← Finsupp.optionElim_zero, ← Finsupp.optionElim_add, add_zero,
    zero_add]

omit [Fintype ι] in
private theorem restrictSupport_reducedExponents_le (N : ℕ) (D : Fin 2 → ℕ) :
    restrictSupport K (reducedExponents (ι := ι) N D) ≤
      MvPolynomial.multiWeightFiltration K (waldschmidtWeight ι) D := by
  rw [MvPolynomial.multiWeightFiltration_eq_restrictSupport]
  refine restrictSupport_mono K fun v hv k ↦ ?_
  fin_cases k
  · simpa using hv.1
  · simpa using hv.2.1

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
    ⟨v none, v.some, (Finsupp.optionElim_some v).symm⟩
  have h₀ : f.degree ≤ D 0 := by simpa using hv 0
  have h₁ : y ≤ D 1 := by simpa using hv 1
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
        rw [← pow_mul, ← pow_add, Nat.div_add_mod], map_pow C (a ^ N) (y / N)]
    exact ((sub_dvd_pow_sub_pow (X none ^ N) (C (a ^ N)) (y / N)).mul_left
      (-(monomial (Finsupp.optionElim 0 f) 1 * X none ^ (y % N)))).trans (dvd_of_eq (by ring))

omit [Fintype ι] in
/-- A polynomial supported on the reduced exponents and divisible by `Y^N - a^N` vanishes. -/
private theorem eq_zero_of_mem_restrictSupport_of_mem_span {N : ℕ} {a : K} {D : Fin 2 → ℕ}
    {p : _root_.MvPolynomial (Option ι) K} (hp : p ∈ restrictSupport K (reducedExponents N D))
    (hJ : p ∈ Ideal.span {X none ^ N - C (a ^ N)}) : p = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hJ
  -- The degree in `Y` of `p` is below `N`, that of `Y^N - a^N` is `N`.
  have hlt : degreeOf none p < N :=
    (degreeOf_lt_iff (Nat.pos_of_ne_zero hN)).2 fun m hm ↦ (hp hm).2.2 hN
  have hdvd := map_dvd (optionEquivLeft K ι) (Ideal.mem_span_singleton.1 hJ)
  rw [map_sub, map_pow, optionEquivLeft_X_none, optionEquivLeft_C] at hdvd
  simpa using Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd
    (by rwa [Polynomial.natDegree_X_pow_sub_C, natDegree_optionEquivLeft])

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
      left_inv v := Subtype.ext (Finsupp.optionElim_some _)
      right_inv p := by ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **The Hilbert function of `Y^N = a^N`** for the bidegree weights: the monomials `zᵗ Yᵏ` with
`|t| ≤ D 0`, `k ≤ D 1` and `k < N` (when `N ≠ 0`) form a basis of the image of the polynomials of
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
  obtain ⟨A, B, hBA, hA, hAB⟩ := U.exists_affineMap_coordinates u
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
        -- `zⱼ - (A (B z))ⱼ = L z - L u` for some `L ∈ U^⊥`.
        obtain ⟨L, hL, hLj⟩ := hAB j
        have hj : rename some ((AffineMap.proj j : (Fin (n + 1) → K) →ᵃ[K] K).toMvPolynomial -
            ((AffineMap.proj j).comp (A.comp B)).toMvPolynomial) ∈
            U.waldschmidtCosetIdeal N u a := by
          rw [← AffineMap.toMvPolynomial_sub, hLj, AffineMap.toMvPolynomial_sub,
            AffineMap.toMvPolynomial_const, map_sub, rename_C]
          exact Submodule.rename_toMvPolynomial_sub_C_mem_waldschmidtCosetIdeal hL
        simpa [AffineMap.compMvPolynomial_X] using hj
    simpa using add_mem h₂ h₁

/-- **The Hilbert function of a coset ideal.** For the bidegree weights, the Hilbert function of
the coset ideal `J(u, a)` of `U × μ_N` at `D` is `(D₀ + e choose e) (D₁ + 1)` if `N = 0` and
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
      (Polynomial.preHilbertPoly ℚ (finrank K U) 0).comp (Polynomial.C (D 0 : ℚ) * Polynomial.X) *
          if N = 0 then Polynomial.C (D 1 : ℚ) * Polynomial.X + Polynomial.C 1
          else Polynomial.C (N : ℚ) := by
  refine MvPolynomial.multiWeightHilbertPolynomial_eq_of_eventually
    (Filter.eventually_ge_atTop N |>.mono fun t ht ↦ ?_)
  rw [multiWeightHilbertFunction_waldschmidtCosetIdeal]
  set e := finrank K U
  have hev : ((Polynomial.preHilbertPoly ℚ e 0).comp
      (Polynomial.C (D 0 : ℚ) * Polynomial.X)).eval (t : ℚ) = ((t * D 0 + e).choose e : ℚ) := by
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm,
      ← Nat.cast_mul, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ e (Nat.zero_le _),
      Nat.sub_zero]
  rw [Polynomial.eval_mul, hev]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  · have hmin : min (t * D 1 + 1) N = N :=
      min_eq_right (ht.trans (Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero hD)) |>.trans
        (Nat.le_succ _))
    simp only [hN, ite_false, Pi.smul_apply, smul_eq_mul, hmin, Polynomial.eval_C]
    push_cast
    ring

/-- The leading coefficient of `(preHilbertPoly ℚ e 0)(d X)`, the binomial factor of the
Hilbert–Samuel polynomial of a coset ideal. -/
private theorem leadingCoeff_preHilbertPoly_comp_C_mul_X (e : ℕ) {d : ℚ} (hd : d ≠ 0) :
    ((Polynomial.preHilbertPoly ℚ e 0).comp (Polynomial.C d * Polynomial.X)).leadingCoeff =
      (e.factorial : ℚ)⁻¹ * d ^ e := by
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X _ hd]; exact one_ne_zero),
    Polynomial.leadingCoeff_preHilbertPoly, Polynomial.leadingCoeff_C_mul_X,
    Polynomial.natDegree_preHilbertPoly]

variable {U : Submodule K (Fin (n + 1) → K)} {N : ℕ} {ι : Type*} [Fintype ι]
  {u : ι → Fin (n + 1) → K} {a : ι → K} {D : Fin 2 → ℕ}

/-- The sum of the Hilbert–Samuel polynomials of `#ι` coset ideals of `U × μ_N`. -/
private theorem sum_multiWeightHilbertPolynomial_waldschmidtCosetIdeal (hD : D 1 ≠ 0) :
    ∑ i, MvPolynomial.multiWeightHilbertPolynomial (waldschmidtWeight (Fin (n + 1)))
        (U.waldschmidtCosetIdeal N (u i) (a i)) D =
      Polynomial.C (Fintype.card ι : ℚ) *
        ((Polynomial.preHilbertPoly ℚ (finrank K U) 0).comp
          (Polynomial.C (D 0 : ℚ) * Polynomial.X) *
          if N = 0 then Polynomial.C (D 1 : ℚ) * Polynomial.X + Polynomial.C 1
          else Polynomial.C (N : ℚ)) := by
  simp_rw [multiWeightHilbertPolynomial_waldschmidtCosetIdeal U N _ _ hD]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

omit [Fintype ι] in
/-- **Degree of the Hilbert–Samuel polynomial of an intersection of coset ideals.** For a
nonempty finite family of coset ideals `J(u i, a i)` of `U × μ_N` and a bidegree `D` with positive
entries, the Hilbert–Samuel polynomial of their intersection along `t • D` has degree `dim U + 1`
if `N = 0` and `dim U` otherwise. Over an algebraically closed field of characteristic zero with
all `a i ≠ 0`, this is the dimension of the union of the cosets (W00, Lemma 5.10). -/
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
  have hD₀ : (D 0 : ℚ) ≠ 0 := by exact_mod_cast hD 0
  have hA : ((Polynomial.preHilbertPoly ℚ (finrank K U) 0).comp
      (Polynomial.C (D 0 : ℚ) * Polynomial.X)).natDegree = finrank K U := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_preHilbertPoly,
      Polynomial.natDegree_C_mul_X _ hD₀, mul_one]
  have hA₀ := Polynomial.leadingCoeff_ne_zero.1
    ((leadingCoeff_preHilbertPoly_comp_C_mul_X (finrank K U) hD₀).symm ▸
      mul_ne_zero (by positivity) (pow_ne_zero _ hD₀))
  rcases eq_or_ne N 0 with rfl | hN
  · have hD₁ : (D 1 : ℚ) ≠ 0 := by exact_mod_cast hD 1
    simp only [↓reduceIte]
    rw [Polynomial.natDegree_mul hA₀ (Polynomial.leadingCoeff_ne_zero.1
      (by rwa [Polynomial.leadingCoeff_linear hD₁])), hA, Polynomial.natDegree_linear hD₁]
  · simp only [hN, ↓reduceIte]
    rw [Polynomial.natDegree_mul_C (by exact_mod_cast hN), hA, add_zero]

/-- **Leading coefficient of the Hilbert–Samuel polynomial of an intersection of coset ideals.**
For `s` distinct coset ideals `J(u i, a i)` of `U × μ_N` and a bidegree `D` with positive entries,
the Hilbert–Samuel polynomial of their intersection along `t • D` has leading coefficient
`s D₀ᵉ D₁ / e!` if `N = 0` and `s D₀ᵉ N / e!` otherwise, where `e = dim U`; this also holds for
`s = 0`. When `s > 0`, the degree is `e + 1` if `N = 0` and `e` otherwise
(`TauCeti.natDegree_multiWeightHilbertPolynomial_iInf_waldschmidtCosetIdeal`), and multiplying
by its factorial gives `s (e + 1) D₀ᵉ D₁` and `s D₀ᵉ N` respectively; over an algebraically closed
field of characteristic zero with all `a i ≠ 0`, this is the normalized multidegree of the union
of the cosets (W00, Lemma 5.10 and §8.2.2). -/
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
    leadingCoeff_preHilbertPoly_comp_C_mul_X (finrank K U) (by exact_mod_cast hD 0)]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [↓reduceIte]
    rw [Polynomial.leadingCoeff_linear (by exact_mod_cast hD 1)]
    ring
  · simp only [hN, ↓reduceIte]
    rw [Polynomial.leadingCoeff_C]
    ring

end Coset

end TauCeti
