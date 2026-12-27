/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.FiniteLength
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic
import TauCeti.Algebra.Module.SpanRank
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Combinatorics.Hall.Threshold
import TauCeti.Data.Sym.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator

/-!
# Elementary divisors of torsion modules over a discrete valuation ring

Let `R` be a discrete valuation ring with maximal ideal `𝔪`. A finitely generated torsion
`R`-module is a finite product `∏ i, R ⧸ 𝔪 ^ e i`
(`TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow` with no free part). This file shows that
the exponents `e i`, its *elementary divisors* or *type*, are well defined, and computes the
graded pieces of the `𝔪`-adic filtration in terms of them: for `M ≃ ∏ i, R ⧸ 𝔪 ^ e i`,

* `M ⧸ 𝔪 ^ k M` has length `∑ i, min k (e i)`, and
* the graded piece `𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` is a vector space over `R ⧸ 𝔪` of dimension
  `#{i | k < e i}`, the number of exponents exceeding `k`.

The truncated sums `∑ i, min k (e i)` determine a family of positive exponents up to reindexing
(`Fintype.exists_equiv_of_forall_sum_min_eq`), so the type of a module is an isomorphism
invariant. For the ring of Witt vectors `W(k)` of a perfect field, a discrete valuation ring with
maximal ideal `(p)`, this is the type `(λ₁ ≥ ⋯ ≥ λₙ)` of a finite `p`-power torsion module
`⊕ W(k) ⧸ p ^ λⱼ`, whose graded pieces `p ^ i Q ⧸ p ^ (i + 1) Q` have the column lengths
`#{j | i < λⱼ}` as dimensions. For `ℤ_[p]` this recovers the uniqueness of the elementary divisors
of a finite abelian `p`-group (`ZMod.exists_equiv_exponents_of_pi_pow_addEquiv`).

Every module of finite length has such a decomposition, so its elementary divisors form a
well-defined multiset `TauCeti.IsDiscreteValuationRing.elementaryDivisors R M`, with sum the length
of `M`, cardinality the minimal number of generators of `M`, and `#M = Q ^ (∑ e i)` when the
residue field has `Q` elements. Since `𝔪` rather than a uniformizer enters the definition, it does
not depend on a choice of uniformizer. The positive fundamental invariants of a lattice `L` with
respect to its dual are the elementary divisors of the discriminant module `L^∨ / L`.

The elementary divisors grow along injections. For a module `X` of finite length, `X ⧸ 𝔪 X` and
the socle `X[ϖ]` have the same length, the kernel and the cokernel of multiplication by a
uniformizer `ϖ`. An injection `N → M` restricts to an injection `(𝔪 ^ k N)[ϖ] → (𝔪 ^ k M)[ϖ]`, so
the graded pieces of `N` are no longer than those of `M`. In terms of the types `e` of `N` and `e'`
of `M` this says `#{i | k < e i} ≤ #{j | k < e' j}` for every `k`, and by Hall's marriage theorem
the summands of `N` then inject into those of `M` with no smaller exponents. Sorted in decreasing
order, `d₁(N) ≥ ⋯ ≥ d_s(N)` and `d₁(M) ≥ ⋯ ≥ d_t(M)`, this is `s ≤ t` and `d_i(N) ≤ d_i(M)` for
`i ≤ s`. This monotonicity is the starting point of the module-theoretic induction in the
self-dual Kolyvagin-system bounds of Castella, Grossi, Lee and Skinner.

The counts `#{i | k < e i}` are the numbers of generators of the submodules `𝔪 ^ k M`, and they
decide embeddability: a module `N` of finite length embeds in a module `M` of finite length exactly
when `𝔪 ^ k N` needs at most as many generators as `𝔪 ^ k M` for every `k`, because Hall's theorem
then matches the summands of `N` with summands of `M` of no smaller exponent, and
`R ⧸ 𝔪 ^ a` embeds in `R ⧸ 𝔪 ^ b` for `a ≤ b`. The numbers of generators of `𝔪 ^ k` cannot
grow along a surjection, so every quotient of a module of finite length embeds in it. This
replaces Pontryagin self-duality of finite modules in arguments that turn a surjection into an
injection.

## Main definitions

* `TauCeti.IsDiscreteValuationRing.elementaryDivisors`: the multiset of exponents `e i` of a
  decomposition `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` with positive exponents.
* `Irreducible.piQuotientSpanPowEquiv`: for a uniformizer `ϖ`, the isomorphism
  `∏ i, R ⧸ (ϖ ^ e i) ≃ ∏ i, R ⧸ 𝔪 ^ e i`.

## Main results

* `TauCeti.IsDiscreteValuationRing.length_quotient_pi_pow_maximalIdeal_smul_top`: the quotient of
  `∏ i, R ⧸ 𝔪 ^ e i` by `∏ i, 𝔪 ^ a i (R ⧸ 𝔪 ^ e i)` has length `∑ i, min (a i) (e i)`.
* `TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top`: for
  `M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, the length of `M ⧸ 𝔪 ^ k M` is `∑ i, min k (e i)`.
* `TauCeti.IsDiscreteValuationRing.length_pow_maximalIdeal_smul_top_quotient_smul_top`: the
  graded piece `𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` has length `#{i | k < e i}`.
* `TauCeti.IsDiscreteValuationRing.finrank_pow_maximalIdeal_smul_top_quotient_smul_top`: the
  same graded piece has dimension `#{i | k < e i}` over the residue field `R ⧸ 𝔪`.
* `TauCeti.IsDiscreteValuationRing.exists_equiv_of_linearEquiv_pi_quotient_pow`: two products
  `∏ i, R ⧸ 𝔪 ^ e i` and `∏ j, R ⧸ 𝔪 ^ e' j` with positive exponents are isomorphic only if
  their exponents agree up to a bijection of the index types.
* `TauCeti.IsDiscreteValuationRing.length_quotient_maximalIdeal_smul_top_eq_length_torsionBy`:
  for `M` of finite length, `M ⧸ 𝔪 M` and `M[ϖ]` have the same length.
* `length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective` (same namespace):
  the graded pieces `𝔪 ^ k N ⧸ 𝔪 ^ (k + 1) N` grow along an injection `N → M`.
* `TauCeti.IsDiscreteValuationRing.card_filter_lt_le_of_injective`: if `N` embeds in `M`, then
  `#{i | k < e i} ≤ #{j | k < e' j}` for their types `e` and `e'` and every `k`.
* `TauCeti.IsDiscreteValuationRing.exists_injective_forall_le_of_injective`: if `N` embeds in `M`,
  there is an injection `σ` of the summands with `e i ≤ e' (σ i)`.
* `TauCeti.IsDiscreteValuationRing.exists_lt_and_le_of_injective`: the same for exponents sorted in
  decreasing order: `s ≤ t` and `d i ≤ d' i` for `i < s`.
* `TauCeti.IsDiscreteValuationRing.elementaryDivisors_eq_of_linearEquiv`: every decomposition
  `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` computes the elementary divisors, as its positive exponents.
* `LinearEquiv.elementaryDivisors_eq_replicate_one` gives one exponent equal to one for each
  factor in a finite product of copies of the residue field.
* `TauCeti.IsDiscreteValuationRing.exists_linearEquiv_pi_elementaryDivisors`: a module of finite
  length decomposes with its elementary divisors as exponents.
* `length_quotient_pow_maximalIdeal_smul_top_eq_sum_map_min` and
  `nonempty_linearEquiv_iff_forall_length_eq` (same namespace): truncation lengths can be
  computed from the multiset of elementary divisors and classify finite-length modules.
* `nonempty_linearEquiv_pi_quotient_pow_iff_forall_length_eq` (same namespace): a module of finite
  length is `∏ i, R ⧸ 𝔪 ^ e i` exactly when `M ⧸ 𝔪 ^ k M` has length `∑ i, min k (e i)` for
  every `k`.
* `TauCeti.IsDiscreteValuationRing.exists_monotone_linearEquiv_pi_quotient_pow`: the same with `n`
  nondecreasing exponents, padded with zeros, for any `n` at least the number of generators.
* `TauCeti.IsDiscreteValuationRing.elementaryDivisors_add_replicate_eq_of_linearEquiv`: the
  exponents of any decomposition are the elementary divisors padded with zeros.
* `TauCeti.IsDiscreteValuationRing.eq_of_monotone_of_linearEquiv`: these `n` nondecreasing
  exponents are unique, padded zeros included.
* `TauCeti.IsDiscreteValuationRing.nonempty_linearEquiv_iff_elementaryDivisors_eq`: two modules of
  finite length are isomorphic exactly when they have the same elementary divisors.
* `TauCeti.IsDiscreteValuationRing.length_eq_sum_elementaryDivisors`,
  `TauCeti.IsDiscreteValuationRing.card_elementaryDivisors` and
  `TauCeti.IsDiscreteValuationRing.natCard_eq_pow_sum_elementaryDivisors`: length, minimal number
  of generators and cardinality.
* `TauCeti.IsDiscreteValuationRing.elementaryDivisors_eq_zero_of_not_isFiniteLength`: a module that
  is not of finite length has no elementary divisors.
* `TauCeti.IsDiscreteValuationRing.forall_mem_elementaryDivisors_le_one_iff`: the elementary
  divisors are all `1` exactly when `𝔪` kills the module.
* `TauCeti.IsDiscreteValuationRing.spanFinrank_pow_maximalIdeal_smul_top`: for
  `M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, the submodule `𝔪 ^ k M` needs exactly `#{i | k < e i}` generators.
* `TauCeti.IsDiscreteValuationRing.spanFinrank_pow_maximalIdeal_smul_top_le_add_spanFinrank_ker`:
  along a linear map `f : M → N`, `𝔪 ^ k M` needs at most as many generators as `𝔪 ^ k N` and
  `ker f` together.
* `TauCeti.IsDiscreteValuationRing.exists_injective_pi_quotient_pow`: a dominating injection of
  exponents gives an embedding `∏ i, R ⧸ 𝔪 ^ e i → ∏ j, R ⧸ 𝔪 ^ e' j`.
* `TauCeti.IsDiscreteValuationRing.exists_injective_iff_forall_spanFinrank_le`: `N` embeds in `M`
  exactly when every `𝔪 ^ k N` needs at most as many generators as `𝔪 ^ k M`.
* `TauCeti.IsDiscreteValuationRing.exists_injective_of_surjective`: a quotient of a module of finite
  length embeds in it.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, Chapter II, §1.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, §7.
* F. Castella, G. Grossi, J. Lee, C. Skinner, *On the anticyclotomic Iwasawa theory of rational
  elliptic curves at Eisenstein primes*, Invent. Math. 227 (2022), arXiv:2008.02571v2, §3.3.2,
  Lemma 3.3.9.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open Finset _root_.IsLocalRing _root_.Module _root_.Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- For a uniformizer `ϖ`, the product `∏ i, R ⧸ (ϖ ^ e i)` is `∏ i, R ⧸ 𝔪 ^ e i`. -/
noncomputable def _root_.Irreducible.piQuotientSpanPowEquiv {ϖ : R} (hϖ : Irreducible ϖ)
    {ι : Type*} (e : ι → ℕ) :
    (∀ i, R ⧸ Ideal.span {ϖ ^ e i}) ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i :=
  LinearEquiv.piCongrRight fun i ↦ quotEquivOfEq _ _ (hϖ.span_pow_eq_maximalIdeal_pow (e i))

/-- The comparison sends the classes of the `x i` modulo `(ϖ ^ e i)` to their classes modulo
`𝔪 ^ e i`. -/
@[simp]
theorem _root_.Irreducible.piQuotientSpanPowEquiv_mk {ϖ : R} (hϖ : Irreducible ϖ)
    {ι : Type*} (e : ι → ℕ) (x : ι → R) :
    hϖ.piQuotientSpanPowEquiv e (fun i ↦ Ideal.Quotient.mk _ (x i)) =
      fun i ↦ Ideal.Quotient.mk _ (x i) := by
  ext i
  simp only [Irreducible.piQuotientSpanPowEquiv, LinearEquiv.piCongrRight_apply,
    ← Ideal.Quotient.mk_eq_mk, quotEquivOfEq_mk]

/-- The inverse comparison sends the classes of the `x i` modulo `𝔪 ^ e i` to their classes modulo
`(ϖ ^ e i)`. -/
@[simp]
theorem _root_.Irreducible.piQuotientSpanPowEquiv_symm_mk {ϖ : R} (hϖ : Irreducible ϖ)
    {ι : Type*} (e : ι → ℕ) (x : ι → R) :
    (hϖ.piQuotientSpanPowEquiv e).symm (fun i ↦ Ideal.Quotient.mk _ (x i)) =
      fun i ↦ Ideal.Quotient.mk _ (x i) := by
  rw [LinearEquiv.symm_apply_eq, Irreducible.piQuotientSpanPowEquiv_mk]

/-- The quotient of the cyclic module `R ⧸ 𝔪 ^ e` by `𝔪 ^ k` times itself is `R ⧸ 𝔪 ^ min k e`,
so it has length `min k e`. -/
@[simp]
theorem length_quotient_pow_maximalIdeal_quotient_smul_top (e k : ℕ) :
    length R ((R ⧸ maximalIdeal R ^ e) ⧸
        (maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ maximalIdeal R ^ e))) = min k e := by
  have hsup : maximalIdeal R ^ e ⊔ maximalIdeal R ^ k = maximalIdeal R ^ min k e := by
    rcases le_total k e with h | h
    · rw [min_eq_left h, sup_eq_right.mpr (Ideal.pow_le_pow_right h)]
    · rw [min_eq_right h, sup_eq_left.mpr (Ideal.pow_le_pow_right h)]
  rw [Ideal.length_quotient_quotient_smul_top, (quotEquivOfEq _ _ hsup).length_eq,
    _root_.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

variable {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι] {e : ι → ℕ}

variable (e) in
/-- The product `∏ i, R ⧸ 𝔪 ^ e i` has length `∑ i, e i`. -/
theorem length_pi_quotient_pow_maximalIdeal :
    length R (∀ i, R ⧸ maximalIdeal R ^ e i) = (∑ i, e i : ℕ) := by
  rw [length_pi_of_fintype]
  simp [_root_.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

variable (e) in
/-- **Quotients by products of powers of `𝔪`.** The quotient of `∏ i, R ⧸ 𝔪 ^ e i` by the product
of the submodules `𝔪 ^ a i (R ⧸ 𝔪 ^ e i)` has length `∑ i, min (a i) (e i)`. -/
theorem length_quotient_pi_pow_maximalIdeal_smul_top (a : ι → ℕ) :
    length R ((∀ i, R ⧸ maximalIdeal R ^ e i) ⧸ Submodule.pi Set.univ fun i ↦
      (maximalIdeal R ^ a i • ⊤ : Submodule R (R ⧸ maximalIdeal R ^ e i))) =
        ∑ i, min (a i) (e i) := by
  rw [length_quotient_pi]
  simp [length_quotient_pow_maximalIdeal_quotient_smul_top]

/-- **The length of `M ⧸ 𝔪 ^ k M` for a module of type `e`.** If `M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, then
`M ⧸ 𝔪 ^ k M` has length `∑ i, min k (e i)`. -/
theorem length_quotient_pow_maximalIdeal_smul_top (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
    (k : ℕ) :
    length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) = ∑ i, min k (e i) := by
  rw [length_quotient_smul_top_congr f, length_pi_quotient_smul_top]
  simp [length_quotient_pow_maximalIdeal_quotient_smul_top]

/-- **The graded pieces of the `𝔪`-adic filtration of a module of type `e`.** If
`M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, then `𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` has length `#{i | k < e i}`, the number
of exponents exceeding `k`. -/
theorem length_pow_maximalIdeal_smul_top_quotient_smul_top
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (k : ℕ) :
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) =
        #{i | k < e i} := by
  classical
  have h := length_quotient_smul_eq_length_quotient_smul_top_add (maximalIdeal R)
    (maximalIdeal R ^ k • ⊤ : Submodule R M)
  rw [← Submodule.mul_smul, ← pow_succ', length_quotient_pow_maximalIdeal_smul_top f,
    length_quotient_pow_maximalIdeal_smul_top f] at h
  rw [Finset.sum_min_add_one, Nat.cast_add, add_comm] at h
  exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) h).symm

/-- **The graded ranks of a module of type `e`.** If `M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, then the graded
piece `𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` of the `𝔪`-adic filtration is a vector space over the residue
field `R ⧸ 𝔪` of dimension `#{i | k < e i}`, the number of exponents exceeding `k`. -/
theorem finrank_pow_maximalIdeal_smul_top_quotient_smul_top
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (k : ℕ) :
    finrank (R ⧸ maximalIdeal R) (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) =
        #{i | k < e i} := by
  have : Module.Finite R M := Module.Finite.equiv f.symm
  let := Ideal.Quotient.field (maximalIdeal R)
  have hsurj : Function.Surjective (algebraMap R (R ⧸ maximalIdeal R)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  rw [← Nat.cast_inj (R := ℕ∞), ← length_eq_finrank, ← length_eq_of_surjective hsurj,
    length_pow_maximalIdeal_smul_top_quotient_smul_top f]

/-! ### Monotonicity of elementary divisors along injections -/

/-- **The socle and the top of a module of finite length have the same length.** Over a discrete
valuation ring with uniformizer `ϖ`, a module `M` of finite length has `M ⧸ 𝔪 M` and the
`ϖ`-torsion `M[ϖ]` of the same length; for `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` with positive exponents both
count the summands. -/
theorem length_quotient_maximalIdeal_smul_top_eq_length_torsionBy {ϖ : R} (hϖ : Irreducible ϖ)
    (hM : length R M ≠ ⊤) :
    length R (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) = length R (torsionBy R M ϖ) := by
  rw [hϖ.maximalIdeal_eq, ideal_span_singleton_smul]
  exact length_quotSMulTop_eq_length_torsionBy ϖ hM

/-- **The graded pieces of the `𝔪`-adic filtration grow along injections.** If `g : N → M` is
injective and `M` has finite length, then for every `k` the graded piece `𝔪 ^ k N ⧸ 𝔪 ^ (k + 1) N`
is no longer than `𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M`. -/
theorem length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective {N : Type*}
    [AddCommGroup N] [Module R N] {g : N →ₗ[R] M} (hg : Function.Injective g)
    (hM : length R M ≠ ⊤) (k : ℕ) :
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R N) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R N))) ≤
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) := by
  -- Both graded pieces have the length of the `ϖ`-torsion of `𝔪 ^ k N` and of `𝔪 ^ k M`, and `g`
  -- restricts to an injection between these.
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  set X := (maximalIdeal R ^ k • ⊤ : Submodule R M)
  set Y := (maximalIdeal R ^ k • ⊤ : Submodule R N)
  have hYX : ∀ y ∈ Y, g y ∈ X := fun y hy ↦ by
    have : Y.map g ≤ X := by
      rw [map_smul'', Submodule.map_top]
      exact smul_mono_right _ le_top
    exact this ⟨y, hy, rfl⟩
  have hg' : Function.Injective (g.restrict hYX) :=
    (LinearMap.injective_restrict_iff hYX).mpr (by simp [LinearMap.ker_eq_bot.mpr hg])
  have hX : length R X ≠ ⊤ := ne_top_of_le_ne_top hM (length_le_of_injective _ X.injective_subtype)
  have hY : length R Y ≠ ⊤ := ne_top_of_le_ne_top hX (length_le_of_injective _ hg')
  have htors : ∀ y ∈ torsionBy R Y ϖ, g.restrict hYX y ∈ torsionBy R X ϖ := fun y hy ↦ by
    rw [mem_torsionBy_iff] at hy ⊢
    rw [← map_smul, hy, map_zero]
  rw [length_quotient_maximalIdeal_smul_top_eq_length_torsionBy hϖ hY,
    length_quotient_maximalIdeal_smul_top_eq_length_torsionBy hϖ hX]
  exact length_le_of_injective ((g.restrict hYX).restrict htors)
    ((LinearMap.injective_restrict_iff htors).mpr (by simp [LinearMap.ker_eq_bot.mpr hg']))

/-- **Elementary divisors grow along injections: column counts.** Let `N ≃ ∏ i, R ⧸ 𝔪 ^ e i` and
`M ≃ ∏ j, R ⧸ 𝔪 ^ e' j` be finitely generated torsion modules over a discrete valuation ring. If
`N` embeds in `M`, then for every `k` at most as many exponents of `N` as of `M` exceed `k`. -/
theorem card_filter_lt_le_of_injective {N : Type*} [AddCommGroup N] [Module R N] {κ : Type*}
    [Fintype κ] {e' : κ → ℕ} (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
    (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j) {g : N →ₗ[R] M} (hg : Function.Injective g)
    (k : ℕ) : #{i | k < e i} ≤ #{j | k < e' j} := by
  have hM : length R M ≠ ⊤ := by
    rw [fM.length_eq, length_pi_quotient_pow_maximalIdeal]
    exact ENat.natCast_ne_top _
  have h := length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective hg hM k
  rw [length_pow_maximalIdeal_smul_top_quotient_smul_top fN,
    length_pow_maximalIdeal_smul_top_quotient_smul_top fM] at h
  exact_mod_cast h

/-- **Elementary divisors grow along injections.** Let `N ≃ ∏ i, R ⧸ 𝔪 ^ e i` and
`M ≃ ∏ j, R ⧸ 𝔪 ^ e' j` be finitely generated torsion modules over a discrete valuation ring, the
exponents of `N` being positive. If `N` embeds in `M`, then the summands of `N` inject into those of
`M` with no smaller exponents: there is an injection `σ` with `e i ≤ e' (σ i)` for every `i`. -/
theorem exists_injective_forall_le_of_injective {N : Type*} [AddCommGroup N] [Module R N]
    {ι κ : Type*} [Finite ι] [Finite κ] {e : ι → ℕ} {e' : κ → ℕ} (he : ∀ i, 0 < e i)
    (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j)
    {g : N →ₗ[R] M} (hg : Function.Injective g) :
    ∃ σ : ι → κ, Function.Injective σ ∧ ∀ i, e i ≤ e' (σ i) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  exact (Fintype.exists_injective_forall_le_iff_forall_card_le e e').mpr
    (Fintype.card_filter_le_le_add_of_forall_card_filter_lt_le_add (c := 0) he
      (card_filter_lt_le_of_injective fN fM hg))

/-- **Sorted elementary divisors grow along injections.** Let `N ≃ ∏ i < s, R ⧸ 𝔪 ^ d i` and
`M ≃ ∏ j < t, R ⧸ 𝔪 ^ d' j` be finitely generated torsion modules over a discrete valuation ring,
with `d` and `d'` decreasing and `d` positive. If `N` embeds in `M`, then `s ≤ t` and
`d i ≤ d' i` for every `i < s`: every index `i < s` is `< t` and the `i`-th exponents compare. -/
theorem exists_lt_and_le_of_injective {N : Type*} [AddCommGroup N] [Module R N] {s t : ℕ}
    {d : Fin s → ℕ} {d' : Fin t → ℕ} (hd : Antitone d) (hd' : Antitone d') (hpos : ∀ i, 0 < d i)
    (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ d i) (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ d' j)
    {g : N →ₗ[R] M} (hg : Function.Injective g) (i : Fin s) :
    ∃ hi : (i : ℕ) < t, d i ≤ d' ⟨i, hi⟩ :=
  Fin.exists_lt_and_le_of_forall_card_le hd hd'
    (Fintype.card_filter_le_le_add_of_forall_card_filter_lt_le_add (c := 0) hpos
      (card_filter_lt_le_of_injective fN fM hg)) i

/-- **Uniqueness of elementary divisors over a discrete valuation ring.** If the products
`∏ i, R ⧸ 𝔪 ^ e i` and `∏ j, R ⧸ 𝔪 ^ e' j` are isomorphic, all exponents being positive and the
first index type finite, then the exponents agree after a bijection of the index types. -/
theorem exists_equiv_of_linearEquiv_pi_quotient_pow {ι κ : Type*} [Finite ι] {e : ι → ℕ}
    {e' : κ → ℕ} (he : ∀ i, 0 < e i) (he' : ∀ j, 0 < e' j)
    (f : (∀ i, R ⧸ maximalIdeal R ^ e i) ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j) :
    ∃ σ : ι ≃ κ, ∀ i, e i = e' (σ i) := by
  classical
  let := Fintype.ofFinite ι
  have : Finite κ := by
    -- Each factor maps onto `R ⧸ 𝔪`, so an infinite `κ` would give the product infinite length.
    by_contra hκ
    rw [not_finite_iff_infinite] at hκ
    have hsurj : Function.Surjective (LinearMap.pi fun j ↦ (Submodule.factor
        (Ideal.pow_le_self (he' j).ne' : maximalIdeal R ^ e' j ≤ maximalIdeal R)).comp
          (LinearMap.proj j) : (∀ j, R ⧸ maximalIdeal R ^ e' j) →ₗ[R] κ → R ⧸ maximalIdeal R) :=
      fun y ↦ ⟨fun j ↦ Submodule.Quotient.mk (Quotient.out (y j)), funext fun j ↦ by simp⟩
    have hle := length_le_of_surjective _ hsurj
    rw [length_pi, ENat.card_eq_top_of_infinite, Ideal.length_quotient_eq_one, mul_one, top_le_iff,
      ← f.length_eq, length_pi_quotient_pow_maximalIdeal] at hle
    exact ENat.natCast_ne_top _ hle
  let := Fintype.ofFinite κ
  refine Fintype.exists_equiv_of_forall_sum_min_eq he he' fun k ↦ ?_
  have h := length_quotient_pow_maximalIdeal_smul_top (LinearEquiv.refl R _) (e := e) k
  rw [length_quotient_pow_maximalIdeal_smul_top f k] at h
  exact_mod_cast h.symm

end TauCeti.IsDiscreteValuationRing

/-! ### The elementary divisors of a module of finite length -/

namespace TauCeti.IsDiscreteValuationRing

open Finset _root_.IsLocalRing _root_.Module _root_.Submodule

section Def

variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

open Classical in
/-- The **elementary divisors** of a module `M` over a local ring `R` with maximal ideal `𝔪`: the
multiset of the exponents `e i` of a decomposition `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` with positive exponents,
and `0` when there is no such decomposition. Over a discrete valuation ring every module of finite
length has such a decomposition (`exists_linearEquiv_pi_elementaryDivisors`) and its exponents are
determined by `M` up to order (`elementaryDivisors_eq_of_linearEquiv`). -/
noncomputable def elementaryDivisors : Multiset ℕ :=
  if h : ∃ s : Multiset ℕ, ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      univ.val.map e = s ∧ Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) then
    h.choose
  else 0

variable {R M}

/-- **Characterisation of the elementary divisors.** If `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` for some positive
exponents `e`, then the elementary divisors of `M` are the exponents of some such decomposition. -/
theorem elementaryDivisors_spec (h : ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)) :
    ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧ univ.val.map e = elementaryDivisors R M ∧
      Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) := by
  classical
  have h' : ∃ s : Multiset ℕ, ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      univ.val.map e = s ∧ Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) :=
    let ⟨n, e, he, hf⟩ := h
    ⟨_, n, e, he, rfl, hf⟩
  simpa only [elementaryDivisors, h', ↓reduceDIte] using h'.choose_spec

/-- Without a decomposition `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` with positive exponents, `M` has no elementary
divisors. -/
theorem elementaryDivisors_eq_zero_of_not (h : ¬∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)) :
    elementaryDivisors R M = 0 := by
  classical
  rw [elementaryDivisors, dite_eq_right_iff]
  exact fun ⟨_, n, e, he, _, hf⟩ ↦ absurd ⟨n, e, he, hf⟩ h

/-- The elementary divisors are positive. -/
theorem pos_of_mem_elementaryDivisors {a : ℕ} (ha : a ∈ elementaryDivisors R M) : 0 < a := by
  by_cases h : ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
  · obtain ⟨n, e, he, hs, -⟩ := elementaryDivisors_spec h
    rw [← hs] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact he i
  · simp [elementaryDivisors_eq_zero_of_not h] at ha

/-- Isomorphic modules have the same elementary divisors. -/
theorem elementaryDivisors_congr {N : Type*} [AddCommGroup N] [Module R N] (f : M ≃ₗ[R] N) :
    elementaryDivisors R M = elementaryDivisors R N := by
  classical
  have h (s : Multiset ℕ) : (∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      univ.val.map e = s ∧ Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)) ↔
      ∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
      univ.val.map e = s ∧ Nonempty (N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) :=
    exists_congr fun n ↦ exists_congr fun e ↦ and_congr_right' <| and_congr_right' <|
      ⟨fun ⟨g⟩ ↦ ⟨f.symm.trans g⟩, fun ⟨g⟩ ↦ ⟨f.trans g⟩⟩
  simp only [elementaryDivisors, h]

/-- A trivial module has no elementary divisors. -/
@[simp]
theorem elementaryDivisors_eq_zero_of_subsingleton [Subsingleton M] :
    elementaryDivisors R M = 0 := by
  -- `M` is the empty product, and a nonempty product of the nontrivial modules `R ⧸ 𝔪 ^ e i`
  -- cannot be trivial.
  obtain ⟨n, e, he, hs, ⟨f⟩⟩ := elementaryDivisors_spec (R := R) (M := M)
    ⟨0, finZeroElim, finZeroElim, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  rcases n with _ | n
  · simp [← hs]
  · have : Nontrivial (R ⧸ maximalIdeal R ^ e 0) := Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (he 0).ne'))
    obtain ⟨x, hx⟩ := exists_ne (0 : R ⧸ maximalIdeal R ^ e 0)
    exact absurd (congr_fun (f.symm.injective (Subsingleton.elim _ _) :
      Pi.single (M := fun i ↦ R ⧸ maximalIdeal R ^ e i) 0 x = 0) 0) (by simpa using hx)

end Def

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- Two decompositions with positive exponents have the same multiset of exponents. -/
private theorem map_eq_map_of_linearEquiv {n n' : ℕ} {e : Fin n → ℕ} {e' : Fin n' → ℕ}
    (he : ∀ i, 0 < e i) (he' : ∀ i, 0 < e' i) (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
    (f' : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e' i) :
    univ.val.map e = univ.val.map e' := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_linearEquiv_pi_quotient_pow he he' (f.symm.trans f')
  conv_rhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hσ i

/-- **Uniqueness of the elementary divisors.** If `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` for a finite family of
exponents, then the elementary divisors of `M` are the positive exponents `e i`, counted with
multiplicity. -/
theorem elementaryDivisors_eq_of_linearEquiv {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) :
    elementaryDivisors R M = (univ.val.map e).filter (0 < ·) := by
  have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by simp
  obtain ⟨n, e', he', hs, ⟨g⟩⟩ :=
    LinearEquiv.exists_pi_pos R (fun k ↦ R ⧸ maximalIdeal R ^ k) e
  obtain ⟨m, d, hd, hds, ⟨k⟩⟩ := elementaryDivisors_spec ⟨n, e', he', ⟨f.trans g⟩⟩
  rw [← hds, ← hs]
  exact map_eq_map_of_linearEquiv hd he' k (f.trans g)

/-- A module isomorphic to a finite product of residue fields has one elementary
divisor equal to one for each factor. -/
theorem _root_.LinearEquiv.elementaryDivisors_eq_replicate_one
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module R W]
    (f : W ≃ₗ[R] (ι → R ⧸ maximalIdeal R)) :
    elementaryDivisors R W = Multiset.replicate (Fintype.card ι) 1 := by
  let g : W ≃ₗ[R] (∀ _ : ι, R ⧸ maximalIdeal R ^ (1 : ℕ)) :=
    f.trans (LinearEquiv.piCongrRight fun _ ↦
      Submodule.quotEquivOfEq _ _
        (congrArg (fun I : Ideal R ↦ (I : Submodule R R)) (pow_one _).symm))
  rw [elementaryDivisors_eq_of_linearEquiv (e := fun _ ↦ 1) g]
  simp [Multiset.mem_replicate]

/-- **Structure of modules of finite length over a discrete valuation ring.** A module of finite
length is a finite product `∏ i, R ⧸ 𝔪 ^ e i` whose exponents are its elementary divisors. -/
theorem exists_linearEquiv_pi_elementaryDivisors (hM : IsFiniteLength R M) :
    ∃ (n : ℕ) (e : Fin n → ℕ), univ.val.map e = elementaryDivisors R M ∧
      Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) := by
  have : IsNoetherian R M := ((isFiniteLength_iff_isNoetherian_isArtinian).1 hM).1
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, m, e, he, ⟨f⟩⟩ := TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow R M hϖ
  -- The free part vanishes, since `R` does not have finite length.
  obtain rfl : n = 0 := by
    by_contra hn
    exact length_ne_top_iff.2 hM (_root_.IsDiscreteValuationRing.length_eq_top_of_injective
      (f := (f.symm.toLinearMap.comp (LinearMap.inl R _ _)).comp
        (LinearMap.single R (fun _ ↦ R) ⟨0, Nat.pos_of_ne_zero hn⟩))
      (f.symm.injective.comp (LinearMap.inl_injective.comp fun _ _ h ↦ Pi.single_injective _ h)))
  let g : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i := f.trans <| LinearEquiv.uniqueProd.trans <|
    hϖ.piQuotientSpanPowEquiv e
  refine ⟨m, e, ?_, ⟨g⟩⟩
  rw [elementaryDivisors_eq_of_linearEquiv g, eq_comm, Multiset.filter_eq_self]
  simp [he]

/-- The length of a truncation in terms of the intrinsic elementary divisors. -/
theorem length_quotient_pow_maximalIdeal_smul_top_eq_sum_map_min (hM : IsFiniteLength R M) (k : ℕ) :
    length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) =
      ((elementaryDivisors R M).map (min k)).sum := by
  obtain ⟨n, e, he, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [length_quotient_pow_maximalIdeal_smul_top f, ← he, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  rfl

/-- Two finite-length modules over a DVR are isomorphic exactly when all their
maximal-ideal truncations have equal lengths. -/
theorem nonempty_linearEquiv_iff_forall_length_eq {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsFiniteLength R M) (hN : IsFiniteLength R N) :
    Nonempty (M ≃ₗ[R] N) ↔ ∀ k : ℕ,
      length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) =
      length R (N ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R N)) := by
  refine ⟨fun ⟨f⟩ k ↦ length_quotient_smul_top_congr f _, fun h ↦ ?_⟩
  obtain ⟨n, d, hd, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  obtain ⟨m, e, he, ⟨g⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hN
  have hd' (i) : 0 < d i :=
    pos_of_mem_elementaryDivisors (hd ▸ Multiset.mem_map_of_mem d (Finset.mem_univ_val i))
  have he' (i) : 0 < e i :=
    pos_of_mem_elementaryDivisors (he ▸ Multiset.mem_map_of_mem e (Finset.mem_univ_val i))
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_of_forall_sum_min_eq hd' he' fun k ↦ by
    have hk := h k
    rw [length_quotient_pow_maximalIdeal_smul_top f,
      length_quotient_pow_maximalIdeal_smul_top g] at hk
    exact_mod_cast hk
  obtain rfl : d = e ∘ σ := funext hσ
  exact ⟨f.trans <| (LinearEquiv.piCongrLeft R (fun j ↦ R ⧸ maximalIdeal R ^ e j) σ).trans g.symm⟩

/-- **The lengths of the truncations determine the type.** A module `M` of finite length is
isomorphic to `∏ i, R ⧸ 𝔪 ^ e i` exactly when `M ⧸ 𝔪 ^ k M` has length `∑ i, min k (e i)` for every
`k`. Zero exponents are allowed. -/
theorem nonempty_linearEquiv_pi_quotient_pow_iff_forall_length_eq (hM : IsFiniteLength R M)
    {ι : Type*} [Fintype ι] {e : ι → ℕ} :
    Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) ↔
      ∀ k, length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) = (∑ i, min k (e i) : ℕ) := by
  have h : IsFiniteLength R (∀ i, R ⧸ maximalIdeal R ^ e i) :=
    .pi fun i ↦ isFiniteLength_quotient_maximalIdeal_pow (e i)
  rw [nonempty_linearEquiv_iff_forall_length_eq hM h]
  simp only [length_quotient_pow_maximalIdeal_smul_top (LinearEquiv.refl R _) (e := e)]

/-- **The length of a module of finite length** is the sum of its elementary divisors. -/
theorem length_eq_sum_elementaryDivisors (hM : IsFiniteLength R M) :
    length R M = (elementaryDivisors R M).sum := by
  obtain ⟨n, e, he, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [f.length_eq, length_pi_quotient_pow_maximalIdeal, ← he, Finset.sum_eq_multiset_sum]

/-- A module that is not of finite length has no elementary divisors, since every product
`∏ i, R ⧸ 𝔪 ^ e i` has finite length. -/
theorem elementaryDivisors_eq_zero_of_not_isFiniteLength (hM : ¬IsFiniteLength R M) :
    elementaryDivisors R M = 0 := by
  refine elementaryDivisors_eq_zero_of_not fun ⟨_, e, _, ⟨f⟩⟩ ↦
    hM <| Module.length_ne_top_iff.1 ?_
  rw [f.length_eq, length_pi_quotient_pow_maximalIdeal]
  exact ENat.natCast_ne_top _

/-- **The number of elementary divisors** of a module of finite length is its minimal number of
generators, the dimension of `M ⧸ 𝔪 M` over the residue field. -/
theorem card_elementaryDivisors (hM : IsFiniteLength R M) :
    Multiset.card (elementaryDivisors R M) = (⊤ : Submodule R M).spanFinrank := by
  have : IsNoetherian R M := ((isFiniteLength_iff_isNoetherian_isArtinian).1 hM).1
  obtain ⟨n, e, -, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  have h := finrank_pow_maximalIdeal_smul_top_quotient_smul_top f 0
  rw [pow_zero, one_smul] at h
  rw [IsLocalRing.spanFinrank_eq_finrank_quotient _ (Module.Finite.fg_top), h,
    elementaryDivisors_eq_of_linearEquiv f, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, Finset.card_val]
  simp only [Function.comp_def]

/-- **Ordered elementary divisors, padded with zeros.** A module of finite length generated by
`n` elements is `∏ i : Fin n, R ⧸ 𝔪 ^ e i` for a nondecreasing family `e`; its positive entries are
the elementary divisors (`elementaryDivisors_eq_of_linearEquiv`) and the other `n - s` entries are
`0`, where `s` is the minimal number of generators. -/
theorem exists_monotone_linearEquiv_pi_quotient_pow (hM : IsFiniteLength R M) {n : ℕ}
    (hn : (⊤ : Submodule R M).spanFinrank ≤ n) :
    ∃ e : Fin n → ℕ, Monotone e ∧ Nonempty (M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) := by
  obtain ⟨m, d, hd, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  have hm : m ≤ n := by
    rwa [← card_elementaryDivisors hM, ← hd, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at hn
  -- Pad with `n - m` trivial factors `R ⧸ 𝔪 ^ 0`, then sort the exponents.
  let A : Fin m ⊕ Fin (n - m) → ℕ := Sum.elim d 0
  have h0 : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by simp
  -- The padding factors `R ⧸ 𝔪 ^ A (inr t)` are `R ⧸ 𝔪 ^ 0` by definition of `A = Sum.elim d 0`.
  have (t : Fin (n - m)) : Unique (R ⧸ maximalIdeal R ^ A (Sum.inr t)) :=
    @uniqueOfSubsingleton _ h0 0
  let g : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ A i := f.trans <| LinearEquiv.prodUnique.symm.trans
    (LinearEquiv.sumPiEquivProdPi R _ _ fun i ↦ R ⧸ maximalIdeal R ^ A i).symm
  let τ : Fin n ≃ Fin m ⊕ Fin (n - m) := (finSumFinEquiv.trans (finCongr (by omega))).symm
  let σ := Tuple.sort (A ∘ τ)
  exact ⟨A ∘ τ ∘ σ, Tuple.monotone_sort (A ∘ τ),
    ⟨g.trans (LinearEquiv.piCongrLeft R (fun i ↦ R ⧸ maximalIdeal R ^ A i) (σ.trans τ)).symm⟩⟩

/-- **Elementary divisors, padded with zeros.** If `M ≃ ∏ i, R ⧸ 𝔪 ^ e i` for a finite family of
exponents, then the `e i` are the elementary divisors of `M` together with `#ι - s` zeros, where `s`
is the number of elementary divisors. -/
theorem elementaryDivisors_add_replicate_eq_of_linearEquiv {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) :
    elementaryDivisors R M +
      Multiset.replicate (Fintype.card ι - Multiset.card (elementaryDivisors R M)) 0 =
      univ.val.map e := by
  rw [elementaryDivisors_eq_of_linearEquiv f]
  set m := univ.val.map e
  -- The exponents of `e` that are not positive are the `#ι - s` zeros.
  have hc : Fintype.card ι =
      Multiset.card (m.filter (0 < ·)) + Multiset.card (m.filter (¬0 < ·)) := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
    simp [m]
  have hz : m.filter (¬0 < ·) = Multiset.replicate (Multiset.card (m.filter (¬0 < ·))) 0 :=
    Multiset.eq_replicate_card.2 fun b hb ↦ by simpa using (Multiset.mem_filter.1 hb).2
  rw [hc, Nat.add_sub_cancel_left, ← hz, Multiset.filter_add_not]

/-- **Uniqueness of the ordered exponents, padded zeros included.** If
`M ≃ ∏ i : Fin n, R ⧸ 𝔪 ^ e i` and `N ≃ ∏ i : Fin n, R ⧸ 𝔪 ^ e' i` with `e` and `e'`
nondecreasing, and `M` and `N` have the same elementary divisors, for instance because `M = N`,
then `e = e'`. -/
theorem eq_of_monotone_of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    {e e' : Fin n → ℕ} (he : Monotone e) (he' : Monotone e')
    (h : elementaryDivisors R M = elementaryDivisors R N)
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (f' : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e' i) :
    e = e' := by
  have hm : univ.val.map e = univ.val.map e' := by
    rw [← elementaryDivisors_add_replicate_eq_of_linearEquiv f, h,
      ← elementaryDivisors_add_replicate_eq_of_linearEquiv f']
  exact Sym.ofFn_injOn_monotone he he' (Sym.coe_injective (by
    rw [Sym.coe_ofFn, Sym.coe_ofFn, ← Fin.univ_val_map, ← Fin.univ_val_map, hm]))

/-- **Elementary divisors classify the modules of finite length**: two of them are isomorphic
exactly when they have the same elementary divisors. -/
theorem nonempty_linearEquiv_iff_elementaryDivisors_eq {N : Type*} [AddCommGroup N] [Module R N]
    (hM : IsFiniteLength R M) (hN : IsFiniteLength R N) :
    Nonempty (M ≃ₗ[R] N) ↔ elementaryDivisors R M = elementaryDivisors R N := by
  refine ⟨fun ⟨f⟩ ↦ elementaryDivisors_congr f, fun h ↦ ?_⟩
  rw [nonempty_linearEquiv_iff_forall_length_eq hM hN]
  intro k
  rw [length_quotient_pow_maximalIdeal_smul_top_eq_sum_map_min hM,
    length_quotient_pow_maximalIdeal_smul_top_eq_sum_map_min hN, h]

/-- A module of finite length has no elementary divisors exactly when it is trivial. -/
theorem elementaryDivisors_eq_zero_iff (hM : IsFiniteLength R M) :
    elementaryDivisors R M = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ elementaryDivisors_eq_zero_of_subsingleton⟩
  rw [← length_eq_zero_iff (R := R), length_eq_sum_elementaryDivisors hM, h, Multiset.sum_zero,
    Nat.cast_zero]

/-- **The cardinality of a module of finite length.** If the residue field `R ⧸ 𝔪` has `Q`
elements, a module of finite length has `Q ^ (∑ e i)` elements, the sum running over its
elementary divisors. When the residue field is infinite both sides are `0` unless `M` is
trivial. -/
theorem natCard_eq_pow_sum_elementaryDivisors (hM : IsFiniteLength R M) :
    Nat.card M = Nat.card (R ⧸ maximalIdeal R) ^ (elementaryDivisors R M).sum :=
  TauCeti.natCard_eq_pow_of_length_eq (length_eq_sum_elementaryDivisors hM)

/-- The elementary divisors of a module of finite length are all `1` exactly when `𝔪` kills it. -/
theorem forall_mem_elementaryDivisors_le_one_iff (hM : IsFiniteLength R M) :
    (∀ a ∈ elementaryDivisors R M, a ≤ 1) ↔ maximalIdeal R ≤ Module.annihilator R M := by
  obtain ⟨n, e, he, ⟨f⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [f.annihilator_eq, Module.annihilator_pi, ← he]
  simp only [Ideal.annihilator_quotient, le_iInf_iff, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_
  -- `𝔪 ≤ 𝔪 ^ a` exactly when `a ≤ 1`, as the powers of `𝔪` strictly decrease.
  have h := (Ideal.pow_right_strictAnti (maximalIdeal R)
    (_root_.IsDiscreteValuationRing.not_a_field R) (maximalIdeal.isMaximal R).ne_top).le_iff_ge
      (a := 1) (b := e i)
  rw [pow_one] at h
  exact h.symm

/-! ### Embeddings and quotients

The graded counts `#{i | k < e i}` are the numbers of generators of the submodules `𝔪 ^ k M`, and
they decide embeddability: a module `N` of finite length embeds in `M` exactly when, for every `k`,
`𝔪 ^ k N` needs at most as many generators as `𝔪 ^ k M`. Since these counts can only drop along a
surjection, every quotient of a module of finite length embeds in it. -/

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- **The number of generators of `𝔪 ^ k M` for a module of type `e`.** If
`M ≃ ∏ i, R ⧸ 𝔪 ^ e i`, then `𝔪 ^ k M` needs exactly `#{i | k < e i}` generators. -/
theorem spanFinrank_pow_maximalIdeal_smul_top {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (k : ℕ) :
    (maximalIdeal R ^ k • ⊤ : Submodule R M).spanFinrank = #{i | k < e i} := by
  have : Module.Finite R M := Module.Finite.equiv f.symm
  rw [IsLocalRing.spanFinrank_eq_finrank_quotient _ (IsNoetherian.noetherian _),
    finrank_pow_maximalIdeal_smul_top_quotient_smul_top f k]

/-- The submodule `𝔪 ^ k (R ⧸ 𝔪 ^ a)` is cyclic, and it is nonzero exactly when `k < a`. -/
theorem spanFinrank_pow_maximalIdeal_smul_top_quotient (a k : ℕ) :
    (maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ maximalIdeal R ^ a)).spanFinrank =
      if k < a then 1 else 0 := by
  rw [spanFinrank_pow_maximalIdeal_smul_top (e := fun _ : Unit ↦ a)
    (LinearEquiv.funUnique Unit R _).symm k]
  split_ifs <;> simp [*]

/-- **The number of generators of `𝔪 ^ k` of a product** of modules of finite length is the sum
of the numbers for the factors. -/
theorem spanFinrank_pow_maximalIdeal_smul_top_prod (hM : IsFiniteLength R M)
    (hN : IsFiniteLength R N) (k : ℕ) :
    (maximalIdeal R ^ k • ⊤ : Submodule R (M × N)).spanFinrank =
      (maximalIdeal R ^ k • ⊤ : Submodule R M).spanFinrank +
        (maximalIdeal R ^ k • ⊤ : Submodule R N).spanFinrank := by
  obtain ⟨n, e, -, ⟨fM⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  obtain ⟨m, e', -, ⟨fN⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hN
  rw [spanFinrank_pow_maximalIdeal_smul_top (e := Sum.elim e e') ((fM.prodCongr fN).trans
      (LinearEquiv.sumPiEquivProdPi R _ _ fun s ↦ R ⧸ maximalIdeal R ^ Sum.elim e e' s).symm),
    spanFinrank_pow_maximalIdeal_smul_top fM, spanFinrank_pow_maximalIdeal_smul_top fN]
  simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  -- the two sides differ only in the decidability instances of `k < Sum.elim e e' s`
  rfl

/-- **The number of generators of `𝔪 ^ k` grows along injections.** If `N` embeds in a module
`M` of finite length, then for every `k`, `𝔪 ^ k N` needs at most as many generators as
`𝔪 ^ k M`. -/
theorem spanFinrank_pow_maximalIdeal_smul_top_le_of_injective {g : N →ₗ[R] M}
    (hg : Function.Injective g) (hM : IsFiniteLength R M) (k : ℕ) :
    (maximalIdeal R ^ k • ⊤ : Submodule R N).spanFinrank ≤
      (maximalIdeal R ^ k • ⊤ : Submodule R M).spanFinrank := by
  obtain ⟨n, e, -, ⟨fN⟩⟩ := exists_linearEquiv_pi_elementaryDivisors (hM.of_injective hg)
  obtain ⟨m, e', -, ⟨fM⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  rw [spanFinrank_pow_maximalIdeal_smul_top fN, spanFinrank_pow_maximalIdeal_smul_top fM]
  exact card_filter_lt_le_of_injective fN fM hg k

/-- **The number of generators grows along injections.** Over a discrete valuation ring, a module
embedding in a module `M` of finite length needs at most as many generators as `M`. -/
theorem spanFinrank_top_le_of_injective {g : N →ₗ[R] M} (hg : Function.Injective g)
    (hM : IsFiniteLength R M) :
    (⊤ : Submodule R N).spanFinrank ≤ (⊤ : Submodule R M).spanFinrank := by
  simpa only [pow_zero, Ideal.one_eq_top, top_smul] using
    spanFinrank_pow_maximalIdeal_smul_top_le_of_injective hg hM 0

/-- **Generators of `𝔪 ^ k` along a linear map.** For a linear map `f : M → N` between modules
of finite length, `𝔪 ^ k M` needs at most as many generators as `𝔪 ^ k N` and the kernel of `f`
together. -/
theorem spanFinrank_pow_maximalIdeal_smul_top_le_add_spanFinrank_ker (f : M →ₗ[R] N)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength R N) (k : ℕ) :
    (maximalIdeal R ^ k • ⊤ : Submodule R M).spanFinrank ≤
      (maximalIdeal R ^ k • ⊤ : Submodule R N).spanFinrank + (LinearMap.ker f).spanFinrank := by
  have : IsNoetherian R M := ((isFiniteLength_iff_isNoetherian_isArtinian).1 hM).1
  set q := (maximalIdeal R ^ k • ⊤ : Submodule R M)
  refine (spanFinrank_le_spanFinrank_map_add_spanFinrank_inf_ker f
    (IsNoetherian.noetherian _)).trans (add_le_add ?_ ?_)
  · -- the image of `𝔪 ^ k M` is `𝔪 ^ k` of the range of `f`, which embeds in `N`
    have h : q.map f = (maximalIdeal R ^ k • ⊤ : Submodule R (LinearMap.range f)).map
        (LinearMap.range f).subtype := by
      rw [map_smul'', map_smul'', Submodule.map_top, map_subtype_top]
    rw [h, spanFinrank_map_eq_of_injective _ (LinearMap.range f).injective_subtype]
    exact spanFinrank_pow_maximalIdeal_smul_top_le_of_injective
      (LinearMap.range f).injective_subtype hN k
  · -- `q ⊓ ker f` is a submodule of `ker f`, which has finite length
    have h := spanFinrank_top_le_of_injective
      (Submodule.inclusion_injective (inf_le_right : q ⊓ LinearMap.ker f ≤ LinearMap.ker f))
      (hM.of_injective (LinearMap.ker f).injective_subtype)
    rwa [spanFinrank_top, spanFinrank_top] at h

/-- **Cyclic modules embed along their exponents.** For `a ≤ b`, the module `R ⧸ 𝔪 ^ a` embeds in
`R ⧸ 𝔪 ^ b`, by multiplication by `ϖ ^ (b - a)` for a uniformizer `ϖ`. -/
theorem exists_injective_quotient_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    ∃ g : (R ⧸ maximalIdeal R ^ a) →ₗ[R] R ⧸ maximalIdeal R ^ b, Function.Injective g := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  -- `𝔪 ^ a` is the colon ideal `(𝔪 ^ b : ϖ ^ (b - a))`, the domain of multiplication by
  -- `ϖ ^ (b - a)` into `R ⧸ 𝔪 ^ b`
  rw [← TauCeti.IsLocalRing.maximalIdeal_pow_colon_pow hϖ.maximalIdeal_eq hab
    (pow_ne_zero _ hϖ.ne_zero)]
  exact ⟨TauCeti.ColonQuotient.mulColon R _ _, TauCeti.ColonQuotient.mulColon_injective R _ _⟩

/-- **Dominated products embed.** If an injection `σ` of index types satisfies `e i ≤ e' (σ i)`,
then `∏ i, R ⧸ 𝔪 ^ e i` embeds in `∏ j, R ⧸ 𝔪 ^ e' j`, each factor going into the factor of index
`σ i`. This is the converse of `exists_injective_forall_le_of_injective`. -/
theorem exists_injective_pi_quotient_pow {ι κ : Type*} [Finite ι] {e : ι → ℕ} {e' : κ → ℕ}
    {σ : ι → κ} (hσ : Function.Injective σ) (he : ∀ i, e i ≤ e' (σ i)) :
    ∃ g : (∀ i, R ⧸ maximalIdeal R ^ e i) →ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j,
      Function.Injective g := by
  classical
  let := Fintype.ofFinite ι
  choose g hg using fun i ↦ exists_injective_quotient_pow_of_le (R := R) (he i)
  refine ⟨∑ i, (LinearMap.single R (fun j ↦ R ⧸ maximalIdeal R ^ e' j) (σ i)).comp
    ((g i).comp (LinearMap.proj i)), ?_⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [mem_bot]
  funext i
  -- the component of index `σ i` of the image is `g i (x i)`
  have hi := congr_fun hx (σ i)
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i] at hi
  · simpa using hg i (by simpa using hi)
  · intro i' _ hi'
    simp [Pi.single_eq_of_ne (hσ.ne hi').symm]
  · simp

/-- **Embeddings of modules of finite length.** Over a discrete valuation ring, a module `N` of
finite length embeds in a module `M` of finite length exactly when, for every `k`, the submodule
`𝔪 ^ k N` needs at most as many generators as `𝔪 ^ k M`. -/
theorem exists_injective_iff_forall_spanFinrank_le (hN : IsFiniteLength R N)
    (hM : IsFiniteLength R M) :
    (∃ g : N →ₗ[R] M, Function.Injective g) ↔
      ∀ k, (maximalIdeal R ^ k • ⊤ : Submodule R N).spanFinrank ≤
        (maximalIdeal R ^ k • ⊤ : Submodule R M).spanFinrank := by
  refine ⟨fun ⟨g, hg⟩ k ↦ spanFinrank_pow_maximalIdeal_smul_top_le_of_injective hg hM k,
    fun h ↦ ?_⟩
  obtain ⟨n, e, he, ⟨fN⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hN
  obtain ⟨m, e', -, ⟨fM⟩⟩ := exists_linearEquiv_pi_elementaryDivisors hM
  have hpos (i : Fin n) : 0 < e i :=
    pos_of_mem_elementaryDivisors (he ▸ Multiset.mem_map_of_mem e (Finset.mem_univ_val i))
  simp only [spanFinrank_pow_maximalIdeal_smul_top fN, spanFinrank_pow_maximalIdeal_smul_top fM]
    at h
  obtain ⟨σ, hσ, hle⟩ := (Fintype.exists_injective_forall_le_iff_forall_card_le e e').2
    (Fintype.card_filter_le_le_add_of_forall_card_filter_lt_le_add (e' := e') (c := 0) hpos h)
  obtain ⟨g, hg⟩ := exists_injective_pi_quotient_pow (R := R) hσ hle
  exact ⟨fM.symm.toLinearMap ∘ₗ g ∘ₗ fN.toLinearMap, fM.symm.injective.comp (hg.comp fN.injective)⟩

/-- **Quotients embed.** Over a discrete valuation ring, every quotient `N` of a module `M` of
finite length embeds in `M`. -/
theorem exists_injective_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hM : IsFiniteLength R M) : ∃ g : N →ₗ[R] M, Function.Injective g := by
  have : IsNoetherian R M := ((isFiniteLength_iff_isNoetherian_isArtinian).1 hM).1
  refine (exists_injective_iff_forall_spanFinrank_le (R := R) (hM.of_surjective hf) hM).2
    fun k ↦ ?_
  -- `𝔪 ^ k N` is the image of `𝔪 ^ k M`
  rw [← LinearMap.range_eq_top.2 hf, LinearMap.range_eq_map, ← map_smul'']
  exact spanFinrank_map_le_of_fg f (IsNoetherian.noetherian _)

end TauCeti.IsDiscreteValuationRing
