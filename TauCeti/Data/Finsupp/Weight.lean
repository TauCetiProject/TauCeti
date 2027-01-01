/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Algebra.Order.Ring.Int
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.MapDomain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Weights of finitely supported functions

If every variable occurring in a monomial `f : σ →₀ ℕ` has weight at most `c`, then the weight
of `f` is at most `degree f • c`. With `c = -1` over `ℤ`, this says that a monomial all of whose
variables have negative weight has weight at most minus its total degree, which is how
negatively graded variables bound the degree of elements of powers of the ideal of the
variables.

The weight of a multiset multiplicity function is the sum of the weights of its entries.

The degree is homogeneous for scalar multiplication (`Finsupp.degree_smul`), and a positive
function has positive degree (`Finsupp.degree_pos`).

Weights also respect scaling of the weight vector and decompose into contributions before, at,
and after a chosen coordinate in a linear order. These identities support comparisons between
lexicographic order and weighted degree.

On a product `ι × κ` of blocks indexed by `ι`, the weight given by the indicator of block `b`
sums the coefficients in that block. For natural-valued exponents, this is the degree in block `b`.
All the blocks of the second factor of `ι × κ` are read off at once from the vector-valued weight
`Pi.single l 1 : κ → R` of the coordinates in block `l`.
More generally, for a block map `b : σ → τ`, the indicator weight of the fibre over `h` is the value
at `h` of the pushforward `Finsupp.mapDomain b`.

Reindexing by an index equivalence identifies the weight fibres for the pulled-back weights.
For nonzero natural weights, a finite degree sublevel gives a finite weight fibre, even when
the full variable type is infinite.

## Main results

* `Finsupp.weight_update_zero_add_smul`: omit one coordinate from the
  weight and recover the total by adding it back.
* `Equiv.finsuppWeightEquiv`: reindexing is a bijection between the corresponding weight fibres.
* `Finsupp.finite_weight_lt_and_forall_le_one_iff`: for nonnegative weights, when a strict weight
  sublevel with multiplicities at most one on a set of indices is finite.
* `Finsupp.finite_weight_lt_iff`: for positive weights in an Archimedean monoid, a strict weight
  sublevel is finite exactly when finitely many indices have weight below the cutoff.
* `Finsupp.finite_of_nat_weight_le_of_finite_le`: nonzero natural weights with a finite sublevel
  have finitely many exponent vectors of at most the given weight.
* `Finsupp.finite_of_nat_weight_eq_of_finite_le`: nonzero natural weights with a finite sublevel
  have finite fibres of the given weight.

* `Finsupp.weight_toFinsupp`: multiset multiplicities recover the sum of entry weights.
* `Finsupp.prod_pow_eq_pow_degree`: `∏ a ^ tᵢ = a ^ degree t`.
* `Finsupp.prod_pow_eq_prod_sigma`, `Finsupp.sum_nsmul_eq_sum_sigma`: expanding `s.prod (f · ^ ·)`
  (resp. `s.sum (· • f ·)`) over `s.support.sigma fun i ↦ Finset.range (s i)`.
* `Finsupp.card_sigma_range_eq_degree`: `#(s.support.sigma fun i ↦ Finset.range (s i)) = s.degree`.
* `Finsupp.card_support_le_degree`: a monomial involves at most as many variables as its degree.
* `Finsupp.degree_optionElim`: extending by `y` at `none` adds `y` to the degree.
* `Finsupp.degree_add_add_eq_of_add_eq`: `(β + ν).degree + μ.degree = β.degree + ρ.degree`
  when `ν + μ = ρ`.
* `Finsupp.degree_eq_zero_add_tail`, `Finsupp.degree_tail_of_apply_zero`,
  `Finsupp.unique_single_degree`: `degree α = α 0 + degree α.tail`, vanishing at `0` preserves
  degree under `tail`, and in one variable `γ = single default γ.degree`.
* `Finsupp.eq_of_comp_succAbove_eq_of_degree_eq`, `Finsupp.degree_equivFunOnFinite_symm_insertNth`:
  a function on `Fin (n + 1)` with values in a right-cancellative additive commutative monoid is
  determined by its degree and its values away from `i`, and inserting the value `x` at `i` adds `x`
  to the degree.
* `Finsupp.mapDomain_apply_eq_degree`: pushed forward to a type with a single element,
  a finitely supported function takes its degree as value.
* `Finsupp.prod_pow_sumElim`: splitting variables splits the weighted product into two factors.
* `Finsupp.prod_pow_optionElim`, `Finsupp.sum_nsmul_optionElim`: extending by `n` at `none`
  splits off the factor `c none ^ n` from the weighted product `∏ c i ^ (f.optionElim n) i`, and
  the summand `n • c none` from the weighted sum.
* `Finsupp.pow_degree_le_pow_degree_optionElim`: `a ^ degree f ≤ b ^ degree (f.optionElim m)`
  for `0 ≤ a ≤ b` and `1 ≤ b`.
* `Finsupp.weight_le_degree_nsmul`: if `w s ≤ c` for all `s`, then `weight w f ≤ degree f • c`.
* `Finsupp.weight_le_degree_nsmul_of_mem_support`: the same bound, assuming `w s ≤ c` only for
  the variables `s` occurring in `f`.
* `Finsupp.weight_le_degree_nsmul_of_monotone`: for monotone weights `w`, if every variable
  occurring in `f` is at most `i`, then `weight w f ≤ degree f • w i`.
* `Finsupp.weight_mono_of_nonneg`: if `∀ s, 0 ≤ w s`, then `weight w : (σ →₀ ℕ) → M` is
  monotone.
* `Finsupp.weight_nonneg`: if `∀ s, 0 ≤ w s`, then `0 ≤ weight w f` for every `f : σ →₀ ℕ`.
* `Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt`: split a weight at a coordinate.
* `Finsupp.weight_smul_left`, `Finsupp.weight_neg`: scaling or negating the weight vector does
  the same to the weight.
* `Finsupp.weight_add_const`: translating the weight vector `c` by `m` adds `degree w • m` to
  the weight of `w`.
* `Finsupp.weight_eq_linearCombination`: the weight of `u` for `w` is `linearCombination R w u`.
* `Finsupp.weight_eq_sum_of_support_subset`, `Finsupp.weight_eq_finsum`: the weight of `u` as a
  sum over a finite set containing the support of `u`, and as a `finsum` over all indices.
* `Finsupp.weight_comp`: the weight of `u` for the weights `f ∘ w` is `f (weight w u)`, for an
  additive map `f`.
* `Finsupp.weight_lt_weight_of_toLex_lt`: for integer weights `y ≥ 0` with `B * y j < y i`
  whenever `i < j`, the weight `weight y` is strictly monotone for the lexicographic order on
  exponent vectors of a fixed degree at most `B`.
* `Finsupp.weight_ite_eq_mapDomain_apply`: the indicator weight of a fibre of `b : σ → τ` is the
  corresponding value of `Finsupp.mapDomain b`.
* `Finsupp.weight_ite_fst_eq_sum`: the indicator weight of a block sums its coefficients; for
  natural-valued exponents, this is the degree in that block.
* `Finsupp.weight_ite_sigma_snd_eq_sum`: the same for the blocks `⟨i, l⟩` of the coordinates
  `⟨i, (a, l)⟩` of a sigma type of products.
* `Finsupp.weight_pi_single_snd_apply`: the same for the blocks of the second factor, read off
  componentwise from the vector-valued weight `Pi.single l 1` of the coordinates in block `l`.
* `Finsupp.weight_ite_sumElim_eq_add_mapDomain_apply`: for the block map `Sum.elim id b` on
  `τ ⊕ σ`, the indicator weight of block `h` of `a.sumElim e` is `a h + e.mapDomain b h`.
* `Finsupp.natCast_weight_eq_of_support_subset`: on monomials supported in a finite set `s`, the
  weight `weight w` agrees with any additive functional on `s → ℤ` taking the value `w i` on the
  `i`-th coordinate vector.
* `Finset.mem_finsuppAntidiag_iff_degree`: the members of `s.finsuppAntidiag n` are the functions
  of degree `n` supported in `s`.
* `Finsupp.finite_degree_eq`, `Finsupp.finite_degree_le`: in finitely many variables there are
  finitely many exponent vectors of each degree, and of degree at most `n`.
* `Finsupp.fintypeDegreeEq`: for a fintype of variables with decidable equality, the exponent
  vectors of degree `n` form a fintype, enumerated by `Finset.finsuppAntidiag`.
* `Finsupp.ncard_setOf_degree_eq`: in `d` variables there are `d.multichoose n` exponent vectors
  of degree `n`.
* `Finsupp.ncard_setOf_support_subset_degree_eq`: there are `T.ncard.multichoose n` exponent
  vectors of degree `n` supported in a finite set `T`.
* `Finsupp.card_degree_le_eq_choose`: there are `(m + d choose d)` exponent vectors of degree at
  most `m` in `d` variables.
* `Finsupp.weight_vecCons_one`, `Finsupp.injOn_weight_vecCons_one`: the weight `![1, B]` sends
  `μ : Fin 2 →₀ ℕ` to `μ 0 + B * μ 1`, and is injective on the exponents with `μ 0 < B`.
* `Finsupp.single_mod_add_single_div`: for `μ 0 < B`, division with remainder by `B` recovers `μ`
  from `μ 0 + B * μ 1`.
* `Finsupp.injOn_weight_pow`: uniqueness of base-`B` digits; the weight `i ↦ B ^ i` on `Fin m`,
  `d ↦ ∑ i, d i * B ^ i`, is injective on the exponent vectors with entries `< B`.
* `Finsupp.finite_natCast_weight_eq`: for positive natural weights in finitely many variables,
  each integer weight fibre is finite.
* `Finsupp.shiftedWeightEqEquivSigma`: pairs of a label and an exponent vector of a given shifted
  weight split by their label into weight fibres.
* `Finsupp.finite_weightedStrip`: the weighted strip `{μ | μ 0 < B ∧ weight ![1, B] μ < N}` is
  finite. Polynomials in `Z = X 0` and `W = X 1` supported on it have `Z`-degree below `B`, which
  is the condition under which the power substitution `Z ↦ X, W ↦ X ^ B` is injective.
-/

public section

namespace Equiv

section FinsuppWeight

variable {σ τ A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]

/-- Reindexing is a bijection between the corresponding weight fibres. -/
def finsuppWeightEquiv (e : σ ≃ τ) (w : τ → M) (j : M) :
    {d : σ →₀ A // Finsupp.weight (w ∘ e) d = j} ≃ {d : τ →₀ A // Finsupp.weight w d = j} :=
  Equiv.subtypeEquiv (Finsupp.equivCongrLeft e) fun d ↦ by
    simp only [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.weight_mapDomain]

/-- The underlying exponent function is reindexed by the canonical Finsupp map. -/
@[simp] theorem finsuppWeightEquiv_apply (e : σ ≃ τ) (w : τ → M) (j : M)
    (d : {d : σ →₀ A // Finsupp.weight (w ∘ e) d = j}) :
    (finsuppWeightEquiv e w j d).val = Finsupp.equivMapDomain e d.val := by
  simp only [finsuppWeightEquiv, Equiv.subtypeEquiv_apply, Finsupp.equivCongrLeft_apply]


end FinsuppWeight

end Equiv

namespace Finsupp

/-- Adding back the omitted coordinate recovers the total weight. -/
theorem weight_update_zero_add_smul {σ R M : Type*} [DecidableEq σ] [Semiring R] [AddCommMonoid M]
    [Module R M] (w : σ → M) (i : σ) (u : σ →₀ R) :
    weight (Function.update w i 0) u + u i • w i = weight w u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, add_apply, add_smul, add_add_add_comm, hu, hv]
  | single j n =>
    by_cases h : j = i
    · subst j
      simp [weight_single]
    · simp [weight_single, single_eq_of_ne (Ne.symm h), h]


/-- Adding the `j`-coordinate to the `i`-coordinate changes the weight as if `w i` were added
to `w j`. -/
theorem weight_add_single_apply_eq_weight_update {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (d : σ →₀ ℕ) (i j : σ) :
    weight w (d + single i (d j)) = weight (Function.update w j (w i + w j)) d := by
  have hw : Function.update w j (w i + w j) = w + Pi.single j (w i) := by
    ext k
    by_cases hk : k = j <;> simp [hk, add_comm]
  rw [map_add, weight_single, hw, ← weight_single_index]
  simp [weight_apply, Finsupp.sum, Finset.sum_add_distrib]

/-- The weight of the multiplicity function of a multiset is the sum of its entry weights. -/
@[simp]
theorem weight_toFinsupp {σ M : Type*} [DecidableEq σ] [AddCommMonoid M]
    (w : σ → M) (s : Multiset σ) :
    weight w s.toFinsupp = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, map_add, weight_single]
    simpa using congrArg (w i + ·) ih

/-- For block weights (each variable has weight at most `1` for every `k`, and has a block `k` such
that its weights for all other `k'` are `0`), a monomial of multidegree at most `D + E` splits as
the product of a monomial of multidegree at most `D` and one of multidegree at most `E`. -/
theorem exists_add_eq_of_weight_le_add {σ κ : Type*} {w : κ → σ → ℕ} (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) {D E : κ → ℕ} {u : σ →₀ ℕ}
    (hu : ∀ k, Finsupp.weight (w k) u ≤ D k + E k) :
    ∃ u₁ u₂ : σ →₀ ℕ, u₁ + u₂ = u ∧ (∀ k, Finsupp.weight (w k) u₁ ≤ D k) ∧
      ∀ k, Finsupp.weight (w k) u₂ ≤ E k := by
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective u
  induction s using Multiset.induction_on generalizing D E with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons i s ih =>
    simp only [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      Finsupp.weight_single, smul_eq_mul, one_mul] at hu ⊢
    obtain ⟨u₁, u₂, hu₁₂, h₁, h₂⟩ := ih fun k ↦ (Nat.le_add_left _ _).trans (hu k)
    obtain ⟨k₀, hk₀⟩ := hw i
    have hw' (k : κ) (u : σ →₀ ℕ) :
        Finsupp.weight (w k) (Finsupp.single i 1 + u) = w k i + Finsupp.weight (w k) u := by
      simp [Finsupp.weight_single]
    -- The new variable only counts in the block `k₀`, where one of the two halves has room.
    by_cases hD : Finsupp.weight (w k₀) u₁ < D k₀
    · refine ⟨Finsupp.single i 1 + u₁, u₂, by rw [← hu₁₂, add_assoc], fun k ↦ ?_, h₂⟩
      rw [hw']
      obtain rfl | hk := eq_or_ne k k₀
      · have := hw₁ k i; omega
      · simpa [hk₀ k hk] using h₁ k
    · refine ⟨u₁, Finsupp.single i 1 + u₂, by rw [← hu₁₂, add_left_comm], h₁, fun k ↦ ?_⟩
      rw [hw']
      obtain rfl | hk := eq_or_ne k k₀
      · have := hw₁ k i; have := hu k; rw [← hu₁₂, map_add] at this; omega
      · simpa [hk₀ k hk] using h₂ k

/-- A product of powers of one fixed element `a`, with exponents given by `t`, is `a` raised to
the degree of `t`. It is a simp lemma, so that `simp` turns Mathlib's `MvPowerSeries.coeff_rescale`
for a constant family into the total-degree form
`coeff t (rescale (fun _ ↦ c) f) = c ^ t.degree * coeff t f`. -/
@[simp]
theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n ↦ a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]

/-- Expanding a product of powers `s.prod (fun i e ↦ f i ^ e)` as a product over the sigma finset
`s.support.sigma fun i ↦ Finset.range (s i)` repeats each factor `f i` exactly `s i` times. -/
@[to_additive
  /-- Expanding a sum of multiples `s.sum (fun i e ↦ e • f i)` as a sum over the sigma finset
  `s.support.sigma fun i ↦ Finset.range (s i)` repeats each term `f i` exactly `s i` times. -/]
theorem prod_pow_eq_prod_sigma {σ M : Type*} [CommMonoid M] (s : σ →₀ ℕ) (f : σ → M) :
    (s.prod fun i e ↦ f i ^ e) =
      ∏ q ∈ s.support.sigma (fun i ↦ Finset.range (s i)), f q.1 := by
  simp [Finset.prod_sigma, Finsupp.prod]

/-- The cardinality of the sigma finset `s.support.sigma fun i ↦ Finset.range (s i)` is the degree
of `s`. This is not a `simp` lemma: `Finset.card_sigma` and `Finset.card_range` already simplify
the left-hand side to `∑ i ∈ s.support, s i`, so tagging it would leave it out of simp-normal
form. -/
theorem card_sigma_range_eq_degree {σ : Type*} (s : σ →₀ ℕ) :
    (s.support.sigma fun i ↦ Finset.range (s i)).card = s.degree := by
  rw [Finset.card_sigma, degree_apply]
  simp_rw [Finset.card_range]

/-- Dividing a monomial `v` by a variable `X q` occurring in it lowers its degree by one. -/
theorem degree_tsub_single_add_one {σ : Type*} {v : σ →₀ ℕ} {q : σ} (hq : v q ≠ 0) :
    (v - single q 1).degree + 1 = v.degree := by
  rw [degree_eq_weight_one (R := ℕ)]
  exact weight_sub_single_add hq

/-- The number of variables occurring in a monomial `s` is at most its degree, since each of them
occurs with a positive exponent. -/
theorem card_support_le_degree {σ : Type*} (s : σ →₀ ℕ) : s.support.card ≤ s.degree := by
  simpa [degree_apply] using Finset.card_nsmul_le_sum s.support s 1 fun i hi =>
    Nat.one_le_iff_ne_zero.mpr (by simpa using hi)

/-- Extending `f` to `Option σ` by the value `y` at `none` adds `y` to the degree. -/
@[simp]
theorem degree_optionElim {σ R : Type*} [AddCommMonoid R] (f : σ →₀ R) (y : R) :
    (f.optionElim y).degree = y + f.degree := by
  have h (g : Option σ →₀ R) : g.degree = g.sum fun _ e ↦ e := degree_apply g
  rw [h, sum_option_index _ _ (fun _ ↦ rfl) fun _ _ _ ↦ rfl, optionElim_apply_none,
    some_optionElim, degree_apply, Finsupp.sum]

/-- The degrees of the two parenthesizations of `β + ν + μ` agree, with `ν + μ` written `ρ`. -/
theorem degree_add_add_eq_of_add_eq {σ R : Type*} [AddCommMonoid R] (β : σ →₀ R)
    {ν μ ρ : σ →₀ R} (h : ν + μ = ρ) : (β + ν).degree + μ.degree = β.degree + ρ.degree := by
  rw [← h, map_add, map_add, add_assoc]

/-- The degree of a finitely supported function on `Fin (n + 1)` splits into its head at `0`
plus the degree of its tail. -/
theorem degree_eq_zero_add_tail {n : ℕ} {M : Type*} [AddCommMonoid M] (γ : Fin (n + 1) →₀ M) :
    γ.degree = γ 0 + γ.tail.degree := by
  conv_lhs => rw [← cons_tail γ]
  simpa only [degree_apply, Finsupp.sum] using Finsupp.sum_cons n γ.tail (γ 0)

/-- If `α : Fin (n + 1) →₀ M` vanishes at coordinate `0`, then `α.tail` has the same degree as
`α`. -/
theorem degree_tail_of_apply_zero {n : ℕ} {M : Type*} [AddCommMonoid M] {α : Fin (n + 1) →₀ M}
    (hα : α 0 = 0) : α.tail.degree = α.degree := by rw [degree_eq_zero_add_tail α, hα, zero_add]

/-- A finitely supported function on `Fin (n + 1)` with values in a right-cancellative additive
commutative monoid is determined by its degree and its values away from `i`. -/
theorem eq_of_comp_succAbove_eq_of_degree_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    [IsRightCancelAdd M] (i : Fin (n + 1)) {a b : Fin (n + 1) →₀ M}
    (h : equivFunOnFinite.symm (a ∘ i.succAbove) = equivFunOnFinite.symm (b ∘ i.succAbove))
    (hd : a.degree = b.degree) : a = b := by
  have h' (j : Fin n) : a (i.succAbove j) = b (i.succAbove j) :=
    congrFun (equivFunOnFinite.symm.injective h) j
  simp only [degree_eq_sum, Fin.sum_univ_succAbove _ i, h', add_left_inj] at hd
  ext j
  exact Fin.succAboveCases i hd h' j

/-- Inserting the value `x` at `i` into a finitely supported function on `Fin n` adds `x` to its
degree. -/
theorem degree_equivFunOnFinite_symm_insertNth {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin (n + 1)) (x : M) (b : Fin n →₀ M) :
    (equivFunOnFinite.symm (i.insertNth x b : Fin (n + 1) → M)).degree = x + b.degree := by
  simp [degree_eq_sum, Fin.sum_insertNth]

/-- In a single variable, any finitely supported function equals `single default γ.degree`. -/
theorem unique_single_degree {σ M : Type*} [Unique σ] [AddCommMonoid M] (γ : σ →₀ M) :
    γ = single default γ.degree := by
  have h := congrArg degree (unique_single γ)
  rw [degree_single] at h
  rw [h]
  exact unique_single γ

/-- Pushed forward to a type with a single element, a finitely supported function takes its
degree as value. -/
theorem mapDomain_apply_eq_degree {σ τ M : Type*} [Unique τ] [AddCommMonoid M]
    (f : σ → τ) (e : σ →₀ M) (a : τ) : e.mapDomain f a = e.degree := by
  rw [Unique.eq_default a, ← degree_mapDomain f e, degree_eq_sum, Fintype.sum_unique]

/-- The weighted product of `f.optionElim n` splits off the factor `c none ^ n`. This is the
form of Mathlib's `Finsupp.prod_option_index` used to separate one variable from the monomial
weights of multivariate series. -/
@[to_additive /-- The weighted sum of `f.optionElim n` splits off the summand `n • c none`. -/]
theorem prod_pow_optionElim {α N : Type*} [CommMonoid N] (c : Option α → N) (n : ℕ)
    (f : α →₀ ℕ) :
    (f.optionElim n).prod (c · ^ ·) = c none ^ n * f.prod (fun i k ↦ c (Option.some i) ^ k) := by
  rw [prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    optionElim_apply_none, some_optionElim]

/-- The weighted product on a disjoint union of variables is the product of the weights
on each set of variables. -/
theorem prod_pow_sumElim {α β N : Type*} [CommMonoid N] (a : α →₀ ℕ) (b : β →₀ ℕ)
    (c : α → N) (d : β → N) :
    (a.sumElim b).prod (Sum.elim c d · ^ ·) = a.prod (c · ^ ·) * b.prod (d · ^ ·) := by
  simp only [prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

/-- A weighted product on disjoint variables, multiplied by `x`, can be evaluated with the
inner weight first and the outer weight last. -/
theorem mul_prod_pow_sumElim {α β N : Type*} [CommMonoid N] (x : N)
    (a : α →₀ ℕ) (b : β →₀ ℕ) (c : α → N) (d : β → N) :
    x * (a.sumElim b).prod (Sum.elim c d · ^ ·) =
      x * b.prod (d · ^ ·) * a.prod (c · ^ ·) := by
  rw [prod_pow_sumElim, mul_comm (a.prod (c · ^ ·)) (b.prod (d · ^ ·)), ← mul_assoc]

/-- For `0 ≤ a ≤ b` and `1 ≤ b`, the power `a ^ degree f` is bounded by the power
`b ^ degree (f.optionElim m)`, for any value `m` at `none`. -/
theorem pow_degree_le_pow_degree_optionElim {σ R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b) (f : σ →₀ ℕ) (m : ℕ) :
    a ^ f.degree ≤ b ^ (f.optionElim m).degree := by
  rw [degree_optionElim, pow_add]
  exact (pow_le_pow_left₀ ha hab _).trans (le_mul_of_one_le_left (pow_nonneg (ha.trans hab) _)
    (one_le_pow₀ hb))

end Finsupp

namespace Finsupp

variable {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]

/-- If every variable occurring in `f` has weight at most `c`, then the weight of `f` is at most
its degree times `c`. -/
theorem weight_le_degree_nsmul_of_mem_support (f : σ →₀ ℕ) {w : σ → M} {c : M}
    (hw : ∀ s ∈ f.support, w s ≤ c) : weight w f ≤ degree f • c := by
  rw [weight_apply, degree_apply, Finsupp.sum, ← Finset.sum_nsmul_assoc]
  gcongr with s hs
  exact hw s hs

/-- If every variable has weight at most `c`, then the weight of `f` is at most its degree times
`c`. -/
theorem weight_le_degree_nsmul (f : σ →₀ ℕ) {w : σ → M} {c : M} (hw : ∀ s, w s ≤ c) :
    weight w f ≤ degree f • c :=
  weight_le_degree_nsmul_of_mem_support f fun s _ ↦ hw s

/-- If the weights `w` are monotone and every variable occurring in `f` is at most `i`, then the
weight of `f` is at most its degree times `w i`. -/
theorem weight_le_degree_nsmul_of_monotone [Preorder σ] (f : σ →₀ ℕ) {w : σ → M}
    (hw : Monotone w) {i : σ} (hf : ∀ s ∈ f.support, s ≤ i) : weight w f ≤ degree f • w i :=
  weight_le_degree_nsmul_of_mem_support f fun s hs ↦ hw (hf s hs)

/-- A weight with nonnegative coordinates is monotone on `σ →₀ ℕ`. -/
theorem weight_mono_of_nonneg {w : σ → M} (hw : ∀ s, 0 ≤ w s) :
    Monotone (weight w : (σ →₀ ℕ) → M) := fun f g hfg ↦ by
  classical
  -- `Finsupp.sum_le_sum_index` expects `IsOrderedAddMonoid M`, derived here from `AddLeftMono M`.
  have := IsOrderedAddMonoid.of_addLeftMono (α := M)
  rw [weight_apply, weight_apply]
  exact sum_le_sum_index hfg (fun s _ _ _ ↦ nsmul_le_nsmul_left (hw s)) fun _ _ ↦ zero_nsmul _

/-- A weight with nonnegative coordinates takes nonnegative values on `σ →₀ ℕ`. -/
theorem weight_nonneg {w : σ → M} (hw : ∀ s, 0 ≤ w s) (f : σ →₀ ℕ) :
    0 ≤ weight w f := by
  simpa using weight_mono_of_nonneg hw (zero_le (a := f))

end Finsupp

namespace Finsupp

variable {σ M : Type*}

/-- The `c`-weight of a finitely supported function `w` splits into the weights before `i`, at
`i`, and after `i`. -/
theorem weight_filter_lt_add_smul_add_weight_filter_gt [LinearOrder σ] {R : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (c : σ → M) (w : σ →₀ R) (i : σ) :
    weight c (w.filter (· < i)) + w i • c i + weight c (w.filter (i < ·)) = weight c w := by
  conv_rhs => rw [← filter_lt_add_single_add_filter_gt w i]
  rw [map_add, map_add, weight_single]

/-- Scaling the weight vector scales the weight. -/
theorem weight_smul_left {R S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul S M] [SMulCommClass R S M] (s : S) (c : σ → M) (w : σ →₀ R) :
    weight (s • c) w = s • weight c w := by
  simp only [weight_apply, smul_sum, Pi.smul_apply]
  exact sum_congr fun _ _ ↦ smul_comm _ s _

/-- Negating the weight vector negates the weight of a finitely supported function. -/
@[simp] theorem weight_neg {R : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (f : σ →₀ R) (c : σ → M) : weight (-c) f = -weight c f := by
  simpa only [neg_smul, one_smul] using weight_smul_left (-1 : ℤ) c f

/-- Translating the weight vector `c` by `m` adds `degree w • m` to the weight of `w`. -/
@[simp]
theorem weight_add_const {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (c : σ → M)
    (m : M) (w : σ →₀ R) : weight (fun i ↦ c i + m) w = weight c w + w.degree • m := by
  simp [weight_apply, degree_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib,
    Finset.sum_smul]

/-- The weight of `u` for the weights `w` is the linear combination `∑ i, u i • w i`. This holds by
definition: Mathlib defines `weight w` as `linearCombination R w` viewed as an additive map. -/
theorem weight_eq_linearCombination {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (w : σ → M) (u : σ →₀ R) : weight w u = linearCombination R w u :=
  rfl

/-- The weight of `u` for the weights `w` is the sum of `u i • w i` over any finite set containing
the support of `u`. -/
theorem weight_eq_sum_of_support_subset {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (w : σ → M) {u : σ →₀ R} {s : Finset σ} (h : u.support ⊆ s) :
    weight w u = ∑ i ∈ s, u i • w i := by
  rw [weight_apply, sum_of_support_subset u h (fun i c ↦ c • w i) fun _ _ ↦ zero_smul _ _]

/-- The weight of `u` for the weights `w` is the finitely supported sum of `u i • w i` over all
indices `i`. -/
theorem weight_eq_finsum {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (w : σ → M) (u : σ →₀ R) : weight w u = ∑ᶠ i, u i • w i := by
  rw [weight_eq_sum_of_support_subset w subset_rfl, finsum_eq_sum_of_support_subset]
  exact fun i hi ↦ mem_support_iff.mpr fun h ↦ hi (by simp only [h, zero_smul])

/-- The weight of `u` for the weights `f ∘ w` is the image under `f` of the weight of `u` for
`w`. -/
@[simp]
theorem weight_comp {D : Type*} [AddCommMonoid M] [AddCommMonoid D] (f : M →+ D) (w : σ → M)
    (u : σ →₀ ℕ) : weight (f ∘ w) u = f (weight w u) := by
  simp [weight_apply, map_finsuppSum]

end Finsupp

namespace Finsupp

/-- A weight on a product of finite types can be summed over each block first. -/
theorem weight_prod_eq_sum {κ ι R M : Type*} [Fintype κ] [Fintype ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (n : κ × ι →₀ R) (w : κ × ι → M) :
    weight w n = ∑ h, ∑ i, n (h, i) • w (h, i) := by
  rw [weight_eq_sum, Fintype.sum_prod_type]

/-- The indicator weight of the fibre of `b` over `h` is the value at `h` of the pushforward of
`e` along `b`, that is, the sum of the coefficients of `e` at the indices lying over `h`. -/
theorem weight_ite_eq_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (e : σ →₀ R) (h : τ) :
    weight (fun j ↦ if b j = h then (1 : R) else 0) e = e.mapDomain b h := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, mapDomain_add, add_apply]
  | single j n => by_cases hj : b j = h <;> simp [weight_single, mapDomain_single, hj]

/-- The indicator weight of block `b` of a finitely supported function on `ι × κ` is the sum of
its coefficients in block `b`. -/
theorem weight_ite_fst_eq_sum {ι κ R : Type*} [Fintype κ] [DecidableEq ι] [Semiring R]
    (e : ι × κ →₀ R) (b : ι) :
    weight (fun p : ι × κ ↦ if p.1 = b then (1 : R) else 0) e = ∑ l, e (b, l) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_apply, Finset.sum_add_distrib]
  | single p n =>
    obtain ⟨h, l⟩ := p
    by_cases hb : h = b
    · subst hb
      classical
      simp [Finsupp.weight_single, Finsupp.single_apply]
    · simp [Finsupp.weight_single, hb]

/-- The indicator weight of the coordinates of `Σ i, α i × β i` lying over `⟨i, l⟩` in
`Σ i, β i` is the sum of the coefficients at `⟨i, (a, l)⟩` over `a : α i`; for natural-valued
exponents, this is the degree in block `l` at index `i`. -/
theorem weight_ite_sigma_snd_eq_sum {ι R : Type*} {α β : ι → Type*}
    [DecidableEq (Σ i, β i)] [Semiring R] (e : (Σ i, α i × β i) →₀ R) (i : ι)
    [Fintype (α i)] (l : β i) :
    weight (fun p : Σ i, α i × β i ↦
        if (⟨p.1, p.2.2⟩ : Σ i, β i) = ⟨i, l⟩ then (1 : R) else 0) e = ∑ a, e ⟨i, (a, l)⟩ := by
  classical
  rw [weight_ite_eq_mapDomain_apply (fun p : Σ i, α i × β i ↦ (⟨p.1, p.2.2⟩ : Σ i, β i)),
    mapDomain_apply, Finsupp.sum]
  simp_rw [single_apply]
  rw [← Finset.sum_filter]
  let g : α i ↪ Σ i, α i × β i := ⟨fun a ↦ ⟨i, (a, l)⟩, fun a b h ↦ by simpa using h⟩
  -- Reindex the sum over `α i` as a sum over the image of `g` in the sigma type.
  have hmap : ∑ x ∈ Finset.univ.map g, e x = ∑ a, e ⟨i, (a, l)⟩ := Finset.sum_map _ g ⇑e
  rw [← hmap]
  refine Finset.sum_subset ?_ fun x hx hnx ↦ ?_
  · rintro ⟨j, a, b⟩ hx
    simp only [Finset.mem_filter, Sigma.mk.inj_iff] at hx
    obtain ⟨-, rfl, hb⟩ := hx
    obtain rfl := eq_of_heq hb
    exact Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact not_not.1 fun h ↦ hnx (Finset.mem_filter.2 ⟨mem_support_iff.2 h, rfl⟩)

/-- For the vector-valued weight `Pi.single l 1` of the coordinate `(a, l)` of `ι × κ`, recording
its block `l` of the second factor, the component at `l` of the weight of `e` is the sum of the
coefficients of `e` in block `l`; for natural-valued exponents, this is the degree in that block. -/
theorem weight_pi_single_snd_apply {ι κ R : Type*} [Fintype ι] [DecidableEq κ] [Semiring R]
    (e : ι × κ →₀ R) (l : κ) :
    weight (fun p : ι × κ ↦ (Pi.single p.2 1 : κ → R)) e l = ∑ a, e (a, l) := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg, add_apply,
      Finset.sum_add_distrib]
  | single p n =>
    obtain ⟨b, h⟩ := p
    by_cases hl : h = l
    · subst hl
      classical
      simp [Finsupp.weight_single, Finsupp.single_apply]
    · simp [Finsupp.weight_single, Ne.symm hl]

end Finsupp

namespace Finsupp

/-- On `τ ⊕ σ`, with the block map `Sum.elim id b` that puts the coordinate `.inl h` into block
`h`, the indicator weight of block `h` of `a.sumElim e` is `a h + e.mapDomain b h`. -/
theorem weight_ite_sumElim_eq_add_mapDomain_apply {σ τ R : Type*} [DecidableEq τ] [Semiring R]
    (b : σ → τ) (a : τ →₀ R) (e : σ →₀ R) (h : τ) :
    weight (fun v ↦ if Sum.elim id b v = h then (1 : R) else 0) (a.sumElim e) =
      a h + e.mapDomain b h := by
  rw [weight_ite_eq_mapDomain_apply, sumElim_eq_add, mapDomain_add, ← mapDomain_comp,
    ← mapDomain_comp]
  simp

end Finsupp

namespace Finsupp

/-- If an additive functional `μ` on the integer vectors indexed by a finite set `s` takes the
value `w i` on the `i`-th coordinate vector, then `μ` agrees with the weight `weight w` on every
monomial supported in `s`. -/
theorem natCast_weight_eq_of_support_subset {σ : Type*} [DecidableEq σ] {s : Finset σ}
    (μ : (s → ℤ) →+ ℤ) {w : σ → ℕ} (hμ : ∀ i : s, μ (Pi.single i 1) = w i) {a : σ →₀ ℕ}
    (ha : a.support ⊆ s) : (weight w a : ℤ) = μ fun i ↦ (a i : ℤ) := by
  rw [weight_apply, Finsupp.sum_of_support_subset a ha _ (by simp), Nat.cast_sum,
    ← Finset.sum_coe_sort s]
  conv_rhs => rw [← Finset.univ_sum_single fun i : s ↦ (a i : ℤ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (Pi.single i (a i : ℤ) : s → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul', Nat.smul_one_eq_cast]
  rw [hc, map_nsmul, hμ]
  simp

end Finsupp

namespace Finset

/-- The members of `s.finsuppAntidiag n` are the functions of degree `n` supported in `s`. -/
theorem mem_finsuppAntidiag_iff_degree {ι μ : Type*} [DecidableEq ι] [AddCommMonoid μ]
    [HasAntidiagonal μ] [DecidableEq μ] {s : Finset ι} {n : μ} {f : ι →₀ μ} :
    f ∈ s.finsuppAntidiag n ↔ f.degree = n ∧ f.support ⊆ s := by
  simp only [mem_finsuppAntidiag', Finsupp.sum, Finsupp.degree_apply]

end Finset

namespace Finsupp

/-- In finitely many variables there are finitely many exponent vectors of each degree. -/
instance finite_degree_eq {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree = n} :=
  (finite_of_degree_eq n).to_subtype

/-- In finitely many variables there are finitely many exponent vectors of degree at most `n`. -/
instance finite_degree_le {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree ≤ n} :=
  (finite_of_degree_le n).to_subtype

/-- For a fintype of variables with decidable equality, the exponent vectors of degree `n` form a
fintype, enumerated by `Finset.finsuppAntidiag`. -/
instance fintypeDegreeEq {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    Fintype {s : σ →₀ ℕ // s.degree = n} :=
  Fintype.ofFinset (p := {s : σ →₀ ℕ | s.degree = n}) ((Finset.univ : Finset σ).finsuppAntidiag n)
    fun s ↦ by simp [Finset.mem_finsuppAntidiag, degree_eq_sum]

/-- There are `T.ncard.multichoose n` exponent vectors of degree `n` supported in a finite set `T`
of variables. -/
theorem ncard_setOf_support_subset_degree_eq {σ : Type*} (T : Set σ) [Finite T] (n : ℕ) :
    {s : σ →₀ ℕ | ↑s.support ⊆ T ∧ s.degree = n}.ncard = T.ncard.multichoose n := by
  classical
  have h : {s : σ →₀ ℕ | ↑s.support ⊆ T ∧ s.degree = n} =
      (T.toFinite.toFinset.finsuppAntidiag n : Set (σ →₀ ℕ)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_finsuppAntidiag', degree_apply,
      Finsupp.sum, ← Finset.coe_subset, Set.Finite.coe_toFinset, and_comm]
  rw [h, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_multichoose,
    Set.ncard_eq_toFinset_card T T.toFinite]

/-- In `d = card σ` variables there are `d.multichoose n` exponent vectors of degree `n`. -/
theorem ncard_setOf_degree_eq {σ : Type*} [Fintype σ] (n : ℕ) :
    {s : σ →₀ ℕ | s.degree = n}.ncard = (Fintype.card σ).multichoose n := by
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    ncard_setOf_support_subset_degree_eq (Set.univ : Set σ) n

/-- The number of degree-`d` exponent vectors outside a homogeneous finset is the total
number of degree-`d` vectors minus the size of that finset. -/
theorem ncard_setOf_degree_eq_sdiff {σ : Type*} [Fintype σ] {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ u ∈ A, u.degree = d) :
    ({u : σ →₀ ℕ | u.degree = d} \ (A : Set (σ →₀ ℕ))).ncard =
      (Fintype.card σ).multichoose d - A.card := by
  rw [Set.ncard_sdiff' (fun u hu ↦ hA u hu) (finite_of_degree_eq d),
    ncard_setOf_degree_eq, Set.ncard_coe_finset]

/-- For a fintype of variables with decidable equality, the exponent vectors of degree at most `n`
form a fintype, enumerated degree by degree by `Finset.finsuppAntidiag`. -/
instance fintypeDegreeLe {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) :
    Fintype {s : σ →₀ ℕ // s.degree ≤ n} :=
  Fintype.ofFinset (p := {s : σ →₀ ℕ | s.degree ≤ n})
    ((Finset.range (n + 1)).biUnion fun m ↦ (Finset.univ : Finset σ).finsuppAntidiag m)
    fun s ↦ by simp [Finset.mem_finsuppAntidiag, degree_eq_sum]

/-- There are `(m + d choose d)` exponent vectors of degree at most `m` in `d = card σ`
variables. -/
theorem card_degree_le_eq_choose (σ : Type*) [Fintype σ] (m : ℕ) :
    Nat.card {s : σ →₀ ℕ // s.degree ≤ m} = (m + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  have hset : {s : σ →₀ ℕ | s.degree ≤ m} =
      ↑((Finset.range (m + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)) := by
    ext s
    simp [Finset.mem_finsuppAntidiag, degree_eq_sum]
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

end Finsupp

namespace Finsupp

/-- The weight `![1, B]` sends the exponent `μ` of `Z ^ μ 0 W ^ μ 1` to `μ 0 + B * μ 1`. -/
theorem weight_vecCons_one (B : ℕ) (μ : Fin 2 →₀ ℕ) : weight ![1, B] μ = μ 0 + B * μ 1 := by
  simp [weight_apply, Finsupp.sum_fintype, mul_comm]

/-- The weight `![1, B]` is injective on the exponents `μ` with `μ 0 < B`: `μ 0` and `μ 1` are the
remainder and the quotient of `μ 0 + B * μ 1` on division by `B`. -/
theorem injOn_weight_vecCons_one (B : ℕ) :
    Set.InjOn (weight ![1, B]) {μ : Fin 2 →₀ ℕ | μ 0 < B} := by
  intro μ hμ ν hν h
  simp only [Set.mem_ofPred_eq] at hμ hν
  rw [weight_vecCons_one, weight_vecCons_one] at h
  have hB : 0 < B := (Nat.zero_le _).trans_lt hμ
  have h0 : μ 0 = ν 0 := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hμ, Nat.mod_eq_of_lt hν] using
      congrArg (· % B) h
  have h1 : μ 1 = ν 1 := by
    simpa [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hμ, Nat.div_eq_of_lt hν] using
      congrArg (· / B) h
  exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

/-- Division with remainder by `B` recovers an exponent `μ` with `μ 0 < B` from its weight
`μ 0 + B * μ 1`: the remainder is `μ 0` and the quotient is `μ 1`. -/
theorem single_mod_add_single_div {B : ℕ} {μ : Fin 2 →₀ ℕ} (hμ : μ 0 < B) :
    single 0 ((μ 0 + B * μ 1) % B) + single 1 ((μ 0 + B * μ 1) / B) = μ := by
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [Nat.mod_eq_of_lt hμ]
  · simp [Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt hμ), Nat.div_eq_of_lt hμ]

/-- **Uniqueness of base-`B` digits.** The base-`B` weight `d ↦ ∑ i, d i * B ^ i` of exponent
vectors in `m` variables is injective on the vectors all of whose entries are `< B`. For `B ≤ 1`
this box has at most one element. -/
theorem injOn_weight_pow (m B : ℕ) :
    Set.InjOn (weight fun i : Fin m ↦ B ^ (i : ℕ)) {d | ∀ i, d i < B} := by
  have key (d : Fin m →₀ ℕ) (hd : ∀ i, d i < B) :
      weight (fun i : Fin m ↦ B ^ (i : ℕ)) d =
        finFunctionFinEquiv fun i ↦ (⟨d i, hd i⟩ : Fin B) := by
    simp [weight_eq_sum]
  intro d hd d' hd' h
  have := finFunctionFinEquiv.injective (Fin.ext ((key d hd).symm.trans (h.trans (key d' hd'))))
  exact Finsupp.ext fun i ↦ congrArg Fin.val (congrFun this i)

/-- The weighted strip `{μ | μ 0 < B ∧ weight ![1, B] μ < N}` of two-variable exponents is
finite. It is empty when `B = 0`; otherwise both weights are nonzero. -/
theorem finite_weightedStrip (B N : ℕ) :
    {μ : Fin 2 →₀ ℕ | μ 0 < B ∧ weight ![1, B] μ < N}.Finite := by
  rcases B.eq_zero_or_pos with rfl | hB
  · simp
  · exact (finite_of_nat_weight_lt ![1, B] (Fin.forall_fin_two.2 ⟨one_ne_zero, hB.ne'⟩) N).subset
      fun _ h ↦ h.2

private theorem finite_weight_mem_and_forall_le_one_iff {ι M : Type*} [AddCommMonoid M]
    [Preorder M] [AddLeftMono M] {w : ι → M} {H : Set ι} {S : Set M}
    (hS : IsLowerSet S) (hw : ∀ i, 0 ≤ w i) :
    {f : ι →₀ ℕ | weight w f ∈ S ∧ ∀ i ∈ H, f i ≤ 1}.Finite ↔
      {i | w i ∈ S}.Finite ∧ ∀ i ∉ H, ∃ n : ℕ, n • w i ∉ S := by
  classical
  constructor
  · intro hf
    constructor
    · refine (hf.preimage (single_left_injective one_ne_zero).injOn).subset ?_
      intro i hi
      refine ⟨by simpa [weight_single] using hi, fun j _ ↦ ?_⟩
      rw [single_apply]
      split <;> simp
    · intro i hi
      by_contra! h
      apply Set.infinite_range_of_injective (single_injective (M := ℕ) i)
      refine hf.subset ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨by simpa [weight_single] using h n, fun j hj ↦ ?_⟩
      simp [single_eq_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
  · rintro ⟨hs, hn⟩
    have bound (i : ι) : ∃ n : ℕ, ∀ f : ι →₀ ℕ, weight w f ∈ S → (∀ j ∈ H, f j ≤ 1) →
        f i ≤ n := by
      by_cases hi : i ∈ H
      · exact ⟨1, fun _ _ h ↦ h i hi⟩
      obtain ⟨n, h⟩ := hn i hi
      refine ⟨n, fun f hf _ ↦ le_of_not_gt fun hlt ↦ h ?_⟩
      rw [← weight_single]
      exact hS (weight_mono_of_nonneg hw (single_le_iff.mpr hlt.le)) hf
    choose b hb using bound
    refine (hs.toFinset.finsupp fun i ↦ Finset.Iic (b i)).finite_toSet.subset ?_
    rintro f ⟨hf, ha⟩
    refine Finset.mem_finsupp_iff.mpr ⟨fun i hi ↦ ?_, fun i _ ↦ Finset.mem_Iic.mpr (hb i f hf ha)⟩
    have hle : single i 1 ≤ f := single_one_le_iff.mpr hi
    simpa [weight_single] using hS (weight_mono_of_nonneg hw hle) hf

/-- For nonnegative weights, a strict weight sublevel with multiplicity at most one on `H` is
finite exactly when only finitely many indices occur below the cutoff and each index outside `H`
has a multiple that is not below the cutoff. The latter condition also detects infinitesimal
weights.

In embedded contact homology the indices are embedded Reeb orbits, the weights are their actions,
and `H` consists of the hyperbolic orbits, whose multiplicity in an admissible orbit set is at most
one. -/
theorem finite_weight_lt_and_forall_le_one_iff {ι M : Type*} [AddCommMonoid M]
    [Preorder M] [AddLeftMono M] {w : ι → M} {L : M} {H : Set ι} (hw : ∀ i, 0 ≤ w i) :
    {f : ι →₀ ℕ | weight w f < L ∧ ∀ i ∈ H, f i ≤ 1}.Finite ↔
      {i | w i < L}.Finite ∧ ∀ i ∉ H, ∃ n : ℕ, ¬ n • w i < L := by
  exact finite_weight_mem_and_forall_le_one_iff (S := Set.Iio L) (IsLowerSet.Iio L) hw

/-- For positive weights in an Archimedean monoid, there are finitely many multiplicity functions
of weight below a cutoff exactly when there are finitely many indices below it. -/
theorem finite_weight_lt_iff {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [AddLeftMono M] [Archimedean M] {w : ι → M} {L : M} (hw : ∀ i, 0 < w i) :
    {f : ι →₀ ℕ | weight w f < L}.Finite ↔ {i | w i < L}.Finite := by
  have h (i : ι) : ∃ n : ℕ, ¬ n • w i < L := by
    obtain ⟨n, hn⟩ := Archimedean.arch L (hw i)
    exact ⟨n, hn.not_gt⟩
  simpa [h] using finite_weight_lt_and_forall_le_one_iff (H := ∅) (L := L) (fun i ↦ (hw i).le)

/-- For positive weights in a strictly ordered Archimedean monoid, the multiplicity
functions of weight at most `L` are finite iff the indices of weight at most `L` are. -/
theorem finite_weight_le_iff {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [AddLeftStrictMono M] [Archimedean M] {w : ι → M} {L : M} (hw : ∀ i, 0 < w i) :
    {f : ι →₀ ℕ | weight w f ≤ L}.Finite ↔ {i | w i ≤ L}.Finite := by
  have := addLeftMono_of_addLeftStrictMono M
  have h (i : ι) : ∃ n : ℕ, ¬ n • w i ≤ L := by
    obtain ⟨n, hn⟩ := exists_lt_nsmul (hw i) L
    exact ⟨n, hn.not_ge⟩
  simpa [h] using finite_weight_mem_and_forall_le_one_iff (H := ∅) (S := Set.Iic L)
    (IsLowerSet.Iic L) (fun i ↦ (hw i).le)

/-- Nonzero natural weights with a finite sublevel set at `n` admit only finitely many exponent
vectors of weight at most `n`, even in infinitely many variables. -/
theorem finite_of_nat_weight_le_of_finite_le {σ : Type*} (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    {d : σ →₀ ℕ | weight w d ≤ n}.Finite := by
  simpa only [Nat.lt_succ_iff] using
    (finite_weight_lt_iff (L := n + 1) fun x ↦ Nat.pos_of_ne_zero (hw x)).mpr
      (by simpa only [Nat.lt_succ_iff] using hfin)

/-- Nonzero natural weights with a finite sublevel set at degree n have a finite exponent fibre. -/
theorem finite_of_nat_weight_eq_of_finite_le {σ : Type*} (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    {d : σ →₀ ℕ | weight w d = n}.Finite :=
  (finite_of_nat_weight_le_of_finite_le w hw n hfin).subset fun _ h ↦ h.le

end Finsupp

section LexWeight

open Finset

variable {σ : Type*}

/-- Let `a, b` be integers, `b` nonnegative, with equal sums over a finite set `s`, agreeing
below `j ∈ s`, with `a j < b j`. Then the sum of the `a i` with `j < i` is at least `1`. -/
private theorem one_le_sum_ite_lt [LinearOrder σ] {s : Finset σ} {j : σ} (hjs : j ∈ s)
    {a b : σ → ℤ} (hb : ∀ i, 0 ≤ b i) (h_eq : ∀ i < j, a i = b i) (h_j : a j < b j)
    (h_sum : ∑ i ∈ s, a i = ∑ i ∈ s, b i) : 1 ≤ ∑ i ∈ s, if j < i then a i else 0 := by
  have h : ∑ i ∈ s, ((if i = j then 1 else 0) - if j < i then a i else 0) ≤
      ∑ i ∈ s, (b i - a i) := by
    refine sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.ne, h.not_gt, h_eq i h]
    · simp only [lt_irrefl, ite_true, ite_false]
      lia
    · simp only [h, h.ne', ite_true, ite_false]
      linarith [hb i]
  rw [sum_sub_distrib, sum_sub_distrib, h_sum, sub_self] at h
  simp only [sum_ite_eq', hjs, ite_true] at h
  lia

/-- Let `y` be nonnegative integers with `B * y j < y i` whenever `i < j`, and let `a, b` be
nonnegative integers on a finite set `s` with equal sums at most `B`, agreeing below `j ∈ s`,
with `a j < b j`. Then `∑ a i * y i < ∑ b i * y i`. -/
private theorem sum_mul_lt_sum_mul [LinearOrder σ] {B : ℕ} {y : σ → ℤ} (hy : ∀ i, 0 ≤ y i)
    (h_gap : ∀ i j, i < j → B * y j < y i) {s : Finset σ} {j : σ} (hjs : j ∈ s)
    {a b : σ → ℤ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h_eq : ∀ i < j, a i = b i)
    (h_j : a j < b j) (h_sum : ∑ i ∈ s, a i = ∑ i ∈ s, b i) (hB : ∑ i ∈ s, a i ≤ B) :
    ∑ i ∈ s, a i * y i < ∑ i ∈ s, b i * y i := by
  -- `F i` is `a i` for `i > j` and `0` otherwise.
  set F : σ → ℤ := fun i ↦ if j < i then a i else 0
  have h_one : 1 ≤ ∑ i ∈ s, F i := one_le_sum_ite_lt hjs hb h_eq h_j h_sum
  -- The difference of the sums is at least `y j - ∑ F i * y i`.
  have h_diff : y j - ∑ i ∈ s, F i * y i ≤ ∑ i ∈ s, (b i - a i) * y i := by
    rw [show y j = ∑ i ∈ s, (if i = j then y j else 0) by simp [hjs], ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F, h.ne, h.not_gt, h_eq i h]
    · simp only [F, lt_irrefl, ite_true, ite_false]
      nlinarith [hy i]
    · simp only [F, h, h.ne', ite_true, ite_false]
      nlinarith [hy i, hb i]
  have h_le : ∑ i ∈ s, F i ≤ B :=
    (sum_le_sum fun i _ ↦ by by_cases h : j < i <;> simp [F, h, ha i]).trans hB
  -- Each term `F i * y i` is at most `F i * (y j - 1) / B`.
  have h_term : (B : ℤ) * ∑ i ∈ s, F i * y i ≤ (∑ i ∈ s, F i) * (y j - 1) := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h : j < i
    · simp only [F, h, ite_true]
      nlinarith [h_gap j i h, ha i]
    · simp [F, h]
  have h_small : ∑ i ∈ s, F i * y i < y j := by
    refine lt_of_mul_lt_mul_left ?_ (show (0 : ℤ) ≤ B by lia)
    nlinarith [mul_le_mul_of_nonneg_right h_le (hy j)]
  simp only [sub_mul, sum_sub_distrib] at h_diff
  linarith

namespace Finsupp

/-- Let `y` be nonnegative integers with `B * y j < y i` whenever `i < j`. If `α, β : σ →₀ ℕ`
have the same degree at most `B` and `toLex α < toLex β`, then the weight of `α` with respect
to `y` is less than that of `β`. -/
theorem weight_lt_weight_of_toLex_lt [LinearOrder σ] {B : ℕ} {y : σ → ℤ} (hy : ∀ i, 0 ≤ y i)
    (h_gap : ∀ i j, i < j → B * y j < y i) {α β : σ →₀ ℕ} (h_deg : α.degree = β.degree)
    (hB : β.degree ≤ B) (h_lt : toLex α < toLex β) : weight y α < weight y β := by
  obtain ⟨j, h_eq, h_j⟩ := Lex.lt_iff.1 h_lt
  simp only [ofLex_toLex] at h_eq h_j
  classical
  -- Write all sums over `s = supp α ∪ supp β`.
  set s := α.support ∪ β.support
  have hjs : j ∈ s := mem_union_right _ (mem_support_iff.2 (by lia))
  have h_weight (γ : σ →₀ ℕ) (hγ : γ.support ⊆ s) : weight y γ = ∑ i ∈ s, (γ i : ℤ) * y i := by
    rw [weight_apply, sum_of_support_subset _ hγ _ (by simp)]
    simp
  have h_degree (γ : σ →₀ ℕ) (hγ : γ.support ⊆ s) : (γ.degree : ℤ) = ∑ i ∈ s, (γ i : ℤ) := by
    rw [degree_apply, sum_subset hγ (by simp_all), Nat.cast_sum]
  rw [h_weight α subset_union_left, h_weight β subset_union_right]
  refine sum_mul_lt_sum_mul hy h_gap hjs (fun i ↦ (α i).cast_nonneg)
    (fun i ↦ (β i).cast_nonneg) (fun i hi ↦ by rw [h_eq i hi]) (by exact_mod_cast h_j) ?_ ?_
  · rw [← h_degree α subset_union_left, ← h_degree β subset_union_right, h_deg]
  · rw [← h_degree α subset_union_left]
    exact_mod_cast h_deg ▸ hB

end Finsupp

end LexWeight

namespace Finsupp

/-- For positive natural weights, weight one is a single factor of weight one. -/
theorem weight_eq_one_iff_of_pos {σ : Type*} (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    {d : σ →₀ ℕ} : weight w d = 1 ↔ ∃ i, w i = 1 ∧ d = single i 1 := by
  classical
  constructor
  · intro hd
    let : NonTorsionWeight ℕ w := nonTorsionWeight_of ℕ w (fun i ↦ (hw i).ne')
    have hne : d ≠ 0 := by intro h; simp [h] at hd
    obtain ⟨i, hi⟩ := ne_iff.mp hne
    have hwi : w i = 1 := Nat.le_antisymm ((le_weight_of_ne_zero' w hi).trans_eq hd) (hw i)
    have hs := weight_sub_single_add (w := w) hi
    rw [hd, hwi] at hs
    have hz : weight w (d - single i 1) = 0 := by omega
    have hsub := (weight_eq_zero_iff_eq_zero w).mp hz
    refine ⟨i, hwi, ?_⟩
    have he := sub_add_single_one_cancel hi
    rw [hsub, zero_add] at he
    exact he.symm
  · rintro ⟨i, hi, rfl⟩
    simp only [weight_single, one_smul, hi]

end Finsupp

namespace Finsupp

section Count

variable {σ β : Type*} [Finite σ]

/-- In finitely many variables, the exponent vectors of a given integer weight are finite in number
when all weights are positive: the integer-degree form of `Finsupp.finite_of_nat_weight_eq`. -/
theorem finite_natCast_weight_eq (w : σ → ℕ) (hw : ∀ r, 0 < w r) (d : ℤ) :
    Finite {a : σ →₀ ℕ // (weight w a : ℤ) = d} :=
  Set.Finite.to_subtype (s := {a | (weight w a : ℤ) = d})
    ((finite_of_nat_weight_eq w (fun r ↦ (hw r).ne') d.toNat).subset
      fun a ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; omega)

/-- Pairs `(j, a)` of a label and an exponent vector of shifted weighted degree `d` split by their
label into exponent vectors of weight `d - s j`. -/
def shiftedWeightEqEquivSigma (s : β → ℤ) (w : β → σ → ℕ) (d : ℤ) :
    {x : β × (σ →₀ ℕ) // s x.1 + weight (w x.1) x.2 = d} ≃
      Σ j, {a : σ →₀ ℕ // (weight (w j) a : ℤ) = d - s j} :=
  (Equiv.subtypeProdEquivSigmaSubtype
    fun j (a : σ →₀ ℕ) ↦ s j + weight (w j) a = d).trans
      (Equiv.sigmaCongrRight fun j ↦ Equiv.subtypeEquivRight
        (q := fun a ↦ (weight (w j) a : ℤ) = d - s j) fun a ↦ by omega)

omit [Finite σ] in
/-- The label of `shiftedWeightEqEquivSigma` is the label of the pair. -/
@[simp]
theorem shiftedWeightEqEquivSigma_apply_fst (s : β → ℤ) (w : β → σ → ℕ) (d : ℤ)
    (x : {x : β × (σ →₀ ℕ) // s x.1 + weight (w x.1) x.2 = d}) :
    (shiftedWeightEqEquivSigma s w d x).1 = x.val.1 := by
  unfold shiftedWeightEqEquivSigma; rfl

omit [Finite σ] in
/-- The exponent vector of `shiftedWeightEqEquivSigma` is the exponent vector of the pair. -/
@[simp]
theorem coe_shiftedWeightEqEquivSigma_apply_snd (s : β → ℤ) (w : β → σ → ℕ) (d : ℤ)
    (x : {x : β × (σ →₀ ℕ) // s x.1 + weight (w x.1) x.2 = d}) :
    ((shiftedWeightEqEquivSigma s w d x).2 : σ →₀ ℕ) = x.val.2 := by
  unfold shiftedWeightEqEquivSigma; rfl

omit [Finite σ] in
/-- The inverse of `shiftedWeightEqEquivSigma` reassembles the label and exponent vector. -/
@[simp]
theorem coe_shiftedWeightEqEquivSigma_symm_apply (s : β → ℤ) (w : β → σ → ℕ) (d : ℤ)
    (j : β) (a : {a : σ →₀ ℕ // (weight (w j) a : ℤ) = d - s j}) :
    ((shiftedWeightEqEquivSigma s w d).symm ⟨j, a⟩ : β × (σ →₀ ℕ)) = (j, a.val) := by
  unfold shiftedWeightEqEquivSigma; rfl

end Count

end Finsupp

namespace Finsupp

/-- The degree is homogeneous: `degree (c • f) = c • degree f`. -/
@[simp]
theorem degree_smul {σ S R : Type*} [AddCommMonoid R] [DistribSMul S R] (c : S) (f : σ →₀ R) :
    (c • f).degree = c • f.degree := by
  rw [degree_apply, degree_apply, Finset.smul_sum,
    Finset.sum_subset support_smul fun j _ hj ↦ notMem_support_iff.1 hj]
  simp

/-- Applying an additive map to each coefficient commutes with total degree. -/
@[simp] theorem degree_mapRange {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (x : ι →₀ A) :
    (mapRange f (map_zero f) x).degree = f x.degree := by
  -- Unfold degree to the sum of coefficients to use the mapRange summation formula.
  change (mapRange f (map_zero f) x).sum (fun _ b ↦ b) = f (x.sum fun _ a ↦ a)
  rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl), map_finsuppSum]

/-- A positive finitely supported function has positive degree. -/
theorem degree_pos {σ R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f : σ →₀ R} (hf : 0 < f) : 0 < f.degree := by
  obtain ⟨hle, i, hi⟩ := Finsupp.lt_def.1 hf
  rw [degree_apply]
  exact (Finset.sum_pos_iff_of_nonneg fun j _ ↦ hle j).2 ⟨i, mem_support_iff.2 hi.ne', hi⟩

end Finsupp
