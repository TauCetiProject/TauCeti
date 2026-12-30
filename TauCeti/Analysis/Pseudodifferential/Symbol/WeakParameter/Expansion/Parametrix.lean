/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Basic
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# The truncated parametrices of an expansion in the weakly parametric calculus

Let `p` be a symbol of order `d`, parameter-elliptic on an open set `R` of reciprocal spectral
parameters `r = 1 / λ`, and `aₗ` symbols of orders `d - (l + 1)`, so that `p + a₀ + a₁ + ⋯` is an
expansion such as that of a classical symbol with principal part `p`. The formal right and left
parametrices `qⱼ` of the expansion `(1 - r p, -r a₀, -r a₁, …)`
(`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`,
`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`) invert only the leading term
`1 - r p` and take the lower-order terms into account through the recursion. This file proves that
they are parametrices of the symbol `1 - r (p + a₀ + a₁ + ⋯)`.

* **The formal equations.** At every `r ∈ R` the `qⱼ(r)` solve the formal composition equations
  of the expansion: the composition terms `sharpTerm (1 - r p) qⱼ(r) k` with `j + k = N` and
  `-r sharpTerm aₗ qⱼ(r) k` with `j + (l + 1) + k = N` add up to the identity for `N = 0` and to
  `0` for `N ≥ 1`
  (`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms`).
* **The truncated parametrices.** Let `N, K ≥ 1`, and let `c` be a symbol with coefficient
  `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` for a symbol `e` of order `d - min N K`, for instance the
  remainder of the expansion after `K - 1` lower-order terms. Then the truncation
  `Bₙ = ∑_{j < N} qⱼ` satisfies `∑_{k < K} sharpTerm c Bₙ(r) k = 1 + r σ(r)`, with `σ` weakly
  parameter-dependent of frequency order `d - min N K`
  (`exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add`). The
  formal equations make the terms of total degree below `min N K` add up to the identity; the
  other composition terms with `1 - r p` and with the `aₗ`, those with the `aₗ` for `l ≥ K - 1`
  that `c` does not contain, and those with `e`, are all `r` times symbols of frequency order at
  most `d - min N K`. In the right parametrix these symbols are composition terms of the
  expansion with the decaying `qⱼ`, so `σ` decays in the parameter: `r σ(r)` is a weakly
  parameter-dependent symbol of frequency order `-min N K`, bounded for large `r` too.
  `exists_sum_coefficient_sharpTerm_expansionSum_eq_add` is the same identity for the right
  parametrix, stated through the symbol `p + a₀ + ⋯ + a_{K-2} + e`
  (`TauCeti.Symbol.expansionSum`).
* **The full parametrices.** An asymptotic sum `b ∼ ∑ⱼ qⱼ` satisfies
  `∑_{k < K} sharpTerm c b(r) k = 1 + ρ(r) + r σ(r)` with `ρ` of frequency order `-K` and `σ` of
  frequency order `d - K`; this is
`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_expansionRightNormalizedResolventTerms`.

The remainders are stated with the factor `r` in front, since `c` itself grows like `‖r‖`. The left
parametrix satisfies the same identities with the factors of the compositions exchanged. These are
the counterparts for expansions of the parametrix identities of `1 - r p`
(`exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add`).

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9.
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-- The symbol `p + a₀ + ⋯ + a_{K-2} + e` of order `d`: the principal part, the first `K - 1`
lower-order terms and the remainder of an expansion `p + a₀ + a₁ + ⋯`. -/
def Symbol.expansionSum {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {d : ℝ}
    (p : Symbol n V V d) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) : Symbol n V V d :=
  p + ∑ l ∈ range (K - 1), Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (a l) +
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) e

@[simp]
theorem Symbol.coefficient_expansionSum {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {d : ℝ} (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) (q : CoordinateSpace n × CoordinateSpace n) :
    (p.expansionSum a K e).coefficient q =
      p.coefficient q + ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q := by
  simp [expansionSum, Symbol.coefficient_sum]

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}

/-- The coefficient of a composition term only depends on its index, through an equation of
indices; the order of the term depends on the index, so a rewrite of the index alone is not
type correct. -/
private theorem coefficient_sharpTerm_congr_index {m m' : ℝ} (b : WeakParameterSymbol n R V V d m')
    (c : WeakParameterSymbol n R V V d m) {k k' : ℕ} (h : k = k') :
    (b.sharpTerm c k).coefficient = (b.sharpTerm c k').coefficient := by
  subst h
  rfl


/-! ### The formal right parametrix of an expansion -/

section Right

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-- `(1 - r p) (r (1 - r p)⁻¹) X = r X`: the identity behind the recursion of the right
parametrix. -/
private theorem coefficient_resolvent_comp_sub_eq {r : ℂ} (hr : r ∈ R)
    (q : CoordinateSpace n × CoordinateSpace n) (X : V →L[ℂ] V) :
    (1 ∘L (resolvent p hp).coefficient q r) ∘L X -
      r • ((p.coefficient q ∘L (resolvent p hp).coefficient q r) ∘L X) = r • X := by
  rw [← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.sub_comp,
    comp_coefficient_resolvent q hr, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

/-- **The formal right parametrix of an expansion.** For a parameter-elliptic symbol `p` and a
parameter `r ∈ R`, the values `qⱼ(r)` of the terms
`qⱼ = expansionRightNormalizedResolventTerms p hp a j` solve the formal composition equations with
the expansion `(1 - r p, -r a₀, -r a₁, …)`, of the orders `d, d - 1, d - 2, …`: the sum of the
composition terms `sharpTerm (1 - r p) qⱼ(r) k` with `j + k = N` and
`-r sharpTerm aₗ qⱼ(r) k` with `j + (l + 1) + k = N` is the identity for `N = 0` and vanishes for
`N ≥ 1`. Here `1 - r p` contributes through the constant symbol `1` and through `p`. -/
theorem sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms {r : ℂ} (hr : r ∈ R)
    (N : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ j ∈ range (N + 1),
        (((Symbol.const (1 : V →L[ℂ] V)).sharpTerm
            ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) (N - j)).coefficient q -
          r • ((p.sharpTerm ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
              (N - j)).coefficient q +
            ∑ l ∈ range (N - j), ((a l).sharpTerm
              ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
                (N - j - 1 - l)).coefficient q)) =
      if N = 0 then ContinuousLinearMap.id ℂ V else 0 := by
  rcases N with _ | N
  · have h := comp_coefficient_normalizedResolvent (hp := hp) q hr
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp] at h
    simpa [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const] using h
  rw [sum_range_succ, Nat.sub_self]
  -- The last term is `(1 - r p) qₙ₊₁(r) = r X`, with `X` the sum composed with the resolvent.
  have hlast : (((Symbol.const (1 : V →L[ℂ] V)).sharpTerm
      ((expansionRightNormalizedResolventTerms p hp a (N + 1)).toSymbol hr) 0).coefficient q -
      r • ((p.sharpTerm ((expansionRightNormalizedResolventTerms p hp a (N + 1)).toSymbol hr)
        0).coefficient q + ∑ l ∈ range 0, ((a l).sharpTerm
          ((expansionRightNormalizedResolventTerms p hp a (N + 1)).toSymbol hr)
            (0 - 1 - l)).coefficient q)) =
      r • ∑ j ∈ range (N + 1),
        (((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N - j - l)).coefficient q r) := by
    simp only [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const, coefficient_toSymbol,
      range_zero, sum_empty, add_zero, coefficient_expansionRightNormalizedResolventTerms_succ]
    exact coefficient_resolvent_comp_sub_eq hr q _
  rw [hlast]
  -- The other terms are `-r` times the summands of `X`.
  have hterm : ∀ j ∈ range (N + 1),
      ((Symbol.const (1 : V →L[ℂ] V)).sharpTerm
          ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
            (N + 1 - j)).coefficient q -
        r • ((p.sharpTerm ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
            (N + 1 - j)).coefficient q +
          ∑ l ∈ range (N + 1 - j), ((a l).sharpTerm
            ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
              (N + 1 - j - 1 - l)).coefficient q) =
      -(r • (((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N - j - l)).coefficient q r)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, N + 1 - j = k + 1 := ⟨N - j, by grind⟩
    have hl : ∀ l, N + 1 - j - 1 - l = N - j - l := fun l ↦ by omega
    rw [hk, Symbol.const_sharpTerm_succ, Symbol.coefficient_zero, Pi.zero_apply, zero_sub, ← hk]
    simp only [← coefficient_ofSymbol_sharpTerm (hr := hr)]
    congr 3
    exact sum_congr rfl fun l _ ↦
      congrFun (congrFun (coefficient_sharpTerm_congr_index _ _ (hl l)) q) r
  rw [sum_congr rfl hterm, sum_neg_distrib, ← smul_sum, neg_add_cancel]
  simp

/-! ### The truncated right parametrix of an expansion -/

/-- The orders of the summands of the remainder terms with the lower-order terms `aₗ`. -/
private theorem expansionRightRemainder_order_le (j u : ℕ) (l : Fin (u + 1)) :
    d - (((l : ℕ) + 1 : ℕ) : ℝ) + -((j : ℕ) : ℝ) - ((u - l : ℕ) : ℝ) ≤
      d - ((j + (u + 1) : ℕ) : ℝ) := by
  have hl := l.isLt
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- The weakly parameter-dependent symbols `σⱼᵤ` of frequency order `d - (j + u)` such that the
formal composition terms of total degree `j + u` of the expansion `(1 - r p, -r a₀, -r a₁, …)` with
the term `qⱼ(r)` of its formal right parametrix are `r σⱼᵤ(r)` for `j + u ≥ 1`:
`-(sharpTerm p qⱼ u + ∑_{l < u} sharpTerm aₗ qⱼ (u - 1 - l))` for `u ≥ 1`, and for `u = 0` the sum
`expansionRightSharpTermSum` that the recursion composes with the resolvent to obtain `qⱼ`. -/
private def expansionRightRemainderTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) :
    (j u : ℕ) → WeakParameterSymbol n R V V d (d - ((j + u : ℕ) : ℝ))
  | j, u + 1 => -(inclusion (le_of_eq (by push_cast; ring)) le_rfl
      ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
        (expansionRightNormalizedResolventTerms p hp a j) (u + 1)) +
      ∑ l : Fin (u + 1), inclusion (expansionRightRemainder_order_le j u l) le_rfl
        ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
          (expansionRightNormalizedResolventTerms p hp a j) (u - l)))
  | j + 1, 0 => inclusion (le_of_eq (by simp)) le_rfl
      (expansionRightSharpTermSum p a j fun i ↦ expansionRightNormalizedResolventTerms p hp a i)
  | 0, 0 => 0

/-- The symbols `σⱼᵤ` decay in the parameter, since the terms `qⱼ` do. -/
private theorem hasParameterDecay_expansionRightRemainderTerms (j u : ℕ) :
    (expansionRightRemainderTerms p hp a j u).HasParameterDecay := by
  rcases u with _ | u
  · rcases j with _ | j
    · simpa [expansionRightRemainderTerms] using hasParameterDecay_zero
    · rw [expansionRightRemainderTerms]
      exact (hasParameterDecay_expansionRightSharpTermSum p a j fun i ↦
        hasParameterDecay_expansionRightNormalizedResolventTerms hp a i).inclusion _
  · rw [expansionRightRemainderTerms]
    have hq := hasParameterDecay_expansionRightNormalizedResolventTerms hp a j
    exact ((hq.sharpTerm_right _ _).inclusion _ |>.add
      (HasParameterDecay.sum _ fun l _ ↦ (hq.sharpTerm_right _ _).inclusion _)).neg

/-- For `j + u ≥ 1`, the formal composition terms of total degree `j + u` of the expansion
`(1 - r p, -r a₀, -r a₁, …)` with `qⱼ(r)` add up to `r σⱼᵤ(r)`. -/
private theorem sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms_eq_smul {r : ℂ}
    (hr : r ∈ R) {j u : ℕ} (hju : j + u ≠ 0) (q : CoordinateSpace n × CoordinateSpace n) :
    ((Symbol.const (1 : V →L[ℂ] V)).sharpTerm
        ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) u).coefficient q -
      r • ((p.sharpTerm ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
          u).coefficient q +
        ∑ l ∈ range u, ((a l).sharpTerm
          ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
            (u - 1 - l)).coefficient q) =
      r • (expansionRightRemainderTerms p hp a j u).coefficient q r := by
  rcases u with _ | u
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hju)
    simp only [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const, coefficient_toSymbol,
      range_zero, sum_empty, add_zero, coefficient_expansionRightNormalizedResolventTerms_succ]
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      coefficient_resolvent_comp_sub_eq hr]
    simp only [expansionRightRemainderTerms, coefficient_inclusion,
      coefficient_expansionRightSharpTermSum]
  · rw [Symbol.const_sharpTerm_succ, Symbol.coefficient_zero, Pi.zero_apply, zero_sub]
    simp only [← coefficient_ofSymbol_sharpTerm (hr := hr),
      expansionRightRemainderTerms, coefficient_neg, coefficient_add, coefficient_inclusion,
      coefficient_sum, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, smul_neg]
    congr 3
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun l ↦ ?_
    exact congrFun (congrFun (coefficient_sharpTerm_congr_index _ _ (by omega)) q) r

variable (p hp a) in
/-- The sum `Bₙ = ∑_{j < N} qⱼ` of the first `N` terms of the formal right parametrix of the
expansion `1 - r (p + a₀ + a₁ + ⋯)`, a weakly parameter-dependent symbol of frequency order `0`. -/
def expansionRightNormalizedResolventParametrix (N : ℕ) : WeakParameterSymbol n R V V d 0 :=
  ∑ j ∈ range N, inclusion (neg_nonpos.2 (Nat.cast_nonneg j)) le_rfl
    (expansionRightNormalizedResolventTerms p hp a j)

@[simp]
theorem coefficient_expansionRightNormalizedResolventParametrix (N : ℕ) :
    (expansionRightNormalizedResolventParametrix p hp a N).coefficient =
      ∑ j ∈ range N, (expansionRightNormalizedResolventTerms p hp a j).coefficient := by
  simp [expansionRightNormalizedResolventParametrix, coefficient_sum]

/-- **The truncated parametrix of a one-term expansion.** Without lower-order terms, the truncated
right parametrix of the expansion `1 - r (p + 0 + 0 + ⋯)` is that of `1 - r p`. -/
@[simp]
theorem expansionRightNormalizedResolventParametrix_zero_right (N : ℕ) :
    expansionRightNormalizedResolventParametrix p hp (fun _ ↦ 0) N =
      rightNormalizedResolventParametrix p hp N := by
  refine coefficient_injective ?_
  rw [coefficient_expansionRightNormalizedResolventParametrix,
    expansionRightNormalizedResolventTerms_zero_right,
    coefficient_rightNormalizedResolventParametrix]

/-- The truncation `Bₙ = ∑_{j < N} qⱼ` of the formal right parametrix of an expansion decays in the
parameter. -/
theorem hasParameterDecay_expansionRightNormalizedResolventParametrix (N : ℕ) :
    (expansionRightNormalizedResolventParametrix p hp a N).HasParameterDecay :=
  HasParameterDecay.sum _ fun j _ ↦
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a j).inclusion _

/-- At a parameter `r ∈ R`, the composition terms of a symbol `c` with the value of the truncated
right parametrix of an expansion are the sums of those with the values of its terms. -/
theorem coefficient_sharpTerm_expansionRightNormalizedResolventParametrix {μ : ℝ} {r : ℂ}
    (hr : r ∈ R) (c : Symbol n V V μ) (N k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    (c.sharpTerm ((expansionRightNormalizedResolventParametrix p hp a N).toSymbol hr)
        k).coefficient q =
      ∑ j ∈ range N, (c.sharpTerm
        ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q := by
  rw [Symbol.coefficient_sharpTerm_eq_sum_right (range N) (fun _ ↦ 1)
    (fun j ↦ (expansionRightNormalizedResolventTerms p hp a j).toSymbol hr)
    (funext fun q ↦ by simp) c k]
  simp

omit [CompleteSpace V] in
/-- The composition terms of a symbol `c` with coefficient `1 - r (p + ∑_{l < L} aₗ + e)` with any
symbol `b` split into those of the constant `1`, of `p`, of the `aₗ` and of `e`. -/
private theorem coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add {μ μ' μ₁ : ℝ} {r : ℂ}
    {L : ℕ} {e : Symbol n V V μ₁} {c : Symbol n V V μ}
    (hc : c.coefficient = fun q ↦ 1 - r • (p.coefficient q +
      ∑ l ∈ range L, (a l).coefficient q + e.coefficient q))
    (b : Symbol n V V μ') (k : ℕ) :
    (c.sharpTerm b k).coefficient = ((Symbol.const (1 : V →L[ℂ] V)).sharpTerm b k).coefficient -
      r • ((p.sharpTerm b k).coefficient + ∑ l ∈ range L, ((a l).sharpTerm b k).coefficient +
        (e.sharpTerm b k).coefficient) := by
  have hd : d ≤ max d μ₁ := le_max_left _ _
  have hl : ∀ l : ℕ, d - ((l + 1 : ℕ) : ℝ) ≤ max d μ₁ := fun l ↦ by
    have : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [le_max_left d μ₁]
  -- The sum `S = ∑_{l < L} aₗ`, `X = p + S + e` and `c = 1 + (-r) X`, as symbols of a common order.
  set S : Symbol n V V (max d μ₁) := ∑ l ∈ range L, Symbol.inclusion (hl l) (a l)
  set X : Symbol n V V (max d μ₁) :=
    Symbol.inclusion hd p + S + Symbol.inclusion (le_max_right _ _) e
  have hcX : c.coefficient =
      (Symbol.const (1 : V →L[ℂ] V)).coefficient + ((-r) • X).coefficient := by
    funext q
    simp [hc, X, S, Symbol.coefficient_sum, Symbol.coefficient_const, sub_eq_add_neg]
    abel
  have hS : (S.sharpTerm b k).coefficient = ∑ l ∈ range L, ((a l).sharpTerm b k).coefficient := by
    rw [Symbol.coefficient_sharpTerm_eq_sum_left (range L) (fun _ ↦ 1) a
      (by simp [S, Symbol.coefficient_sum]) b k]
    simp
  have hX : (X.sharpTerm b k).coefficient = (p.sharpTerm b k).coefficient +
      ∑ l ∈ range L, ((a l).sharpTerm b k).coefficient + (e.sharpTerm b k).coefficient := by
    rw [Symbol.coefficient_sharpTerm_eq_add_left (a₁ := Symbol.inclusion hd p + S) (a₂ := e)
        (by simp [X]) b k,
      Symbol.coefficient_sharpTerm_eq_add_left (a₁ := p) (a₂ := S) (by simp) b k, hS]
  rw [Symbol.coefficient_sharpTerm_eq_add_left hcX, Symbol.coefficient_smul_sharpTerm, hX]
  simp [sub_eq_add_neg]
  abel

/-- The orders of the composition terms of the lower-order terms `aₗ` with `qⱼ` left over in the
truncated right parametrix: their total degree is at least `K + 1`. -/
private theorem expansionRight_lower_order_le (N j l i : ℕ) {K : ℕ} :
    d - ((l + 1 : ℕ) : ℝ) + -((j : ℕ) : ℝ) - ((K - l + i : ℕ) : ℝ) ≤
      d - ((min N (K + 1) : ℕ) : ℝ) := by
  have h : ((min N (K + 1) : ℕ) : ℝ) ≤ (((l + 1) + j + (K - l + i) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : min N (K + 1) ≤ (l + 1) + j + (K - l + i))
  push_cast at h ⊢
  linarith

/-- The orders of the composition terms of a symbol `e` of order `d - M` with `qⱼ`. -/
private theorem expansionRight_remainder_order_le {M : ℝ} (j k : ℕ) :
    d - M + -((j : ℕ) : ℝ) - ((k : ℕ) : ℝ) ≤ d - M := by
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **The truncated right parametrix of an expansion.** Let `p` be parameter-elliptic on `R`, let
`aₗ` be symbols of orders `d - (l + 1)`, and `N, K ≥ 1`. For every symbol `e` of order
`d - min N K`, there is a weakly parameter-dependent symbol `σ` of frequency order `d - min N K`
such that at every parameter `r ∈ R` the first `K` composition terms of any symbol `c` with
coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` with the value `Bₙ(r)` of the sum
`Bₙ = ∑_{j < N} qⱼ` of the first `N` terms of the formal right parametrix of the expansion add up
to the identity plus `r σ(r)`:

`∑_{k < K} sharpTerm c Bₙ(r) k = 1 + r σ(r)`.

For a symbol `p + a₀ + a₁ + ⋯` with this asymptotic expansion, such as a classical symbol with
`p` its principal part, `e` is the remainder after `K - 1` lower-order terms. The remainder is
stated with the factor `r` in front, since `c` itself grows like `‖r‖`. The symbol `σ` decays in
the parameter (`TauCeti.WeakParameterSymbol.HasParameterDecay`), so that `r σ(r)` is a weakly
parameter-dependent symbol of frequency order `-min N K`, bounded for all `r ∈ R`. -/
theorem exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ))) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)), σ.HasParameterDecay ∧
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (c.sharpTerm
              ((expansionRightNormalizedResolventParametrix p hp a N).toSymbol hr)
                k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  set σ₁ := remainderTermSum (expansionRightRemainderTerms p hp a) N K
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  -- The lower-order terms of the composition missing from the formal equations, and those of `e`.
  set σA : WeakParameterSymbol n R V V d (d - ((min N K.succ : ℕ) : ℝ)) :=
    ∑ j ∈ range N, ∑ l ∈ range K, ∑ i ∈ range (K + 1 - (K - l)),
      inclusion (expansionRight_lower_order_le N j l i) le_rfl
      ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
        (expansionRightNormalizedResolventTerms p hp a j) (K - l + i))
  set σE : WeakParameterSymbol n R V V d (d - ((min N K.succ : ℕ) : ℝ)) :=
    ∑ j ∈ range N, ∑ k ∈ range (K + 1), inclusion (expansionRight_remainder_order_le j k) le_rfl
      ((ofSymbol e : WeakParameterSymbol n R V V d _).sharpTerm
        (expansionRightNormalizedResolventTerms p hp a j) k)
  have hq := hasParameterDecay_expansionRightNormalizedResolventTerms hp a
  refine ⟨σ₁ - σA - σE, ?_, fun {μ} {r} hr {c} hc q ↦ ?_⟩
  · refine ((HasParameterDecay.remainderTermSum hasParameterDecay_expansionRightRemainderTerms N
      (K + 1)).sub (HasParameterDecay.sum _ fun j _ ↦ HasParameterDecay.sum _ fun l _ ↦
        HasParameterDecay.sum _ fun i _ ↦ ((hq j).sharpTerm_right _ _).inclusion _)).sub
      (HasParameterDecay.sum _ fun j _ ↦ HasParameterDecay.sum _ fun k _ ↦
        ((hq j).sharpTerm_right _ _).inclusion _)
  rw [Nat.succ_sub_one] at hc
  -- Abbreviations for the composition terms with `qⱼ(r)`.
  set C := fun j k ↦ ((Symbol.const (1 : V →L[ℂ] V)).sharpTerm
    ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q
  set P := fun j k ↦ (p.sharpTerm
    ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q
  set A := fun j l k ↦ ((a l).sharpTerm
    ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q
  set E := fun j k ↦ (e.sharpTerm
    ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q
  -- The formal composition terms `g j k` of the expansion, and the comparison with those of `c`.
  set g := fun j k ↦ C j k - r • (P j k + ∑ l ∈ range k, A j l (k - 1 - l))
  have hsplit (j k : ℕ) : (c.sharpTerm
      ((expansionRightNormalizedResolventTerms p hp a j).toSymbol hr) k).coefficient q =
      g j k + r • (∑ l ∈ range k, A j l (k - 1 - l) - ∑ l ∈ range K, A j l k - E j k) := by
    rw [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add hc]
    simp only [g, C, P, A, E, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_sub, smul_add]
    abel
  have hg : ∑ k ∈ range (K + 1), ∑ j ∈ range N, g j k =
      ContinuousLinearMap.id ℂ V + r • σ₁.coefficient q r :=
    sum_range_sum_range_eq_id_add_smul hN hK _ q
      (fun L ↦ sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms hr L q)
      fun _ _ hju ↦
        sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms_eq_smul hr hju q
  have hrest : ∑ k ∈ range (K + 1), ∑ j ∈ range N,
      (∑ l ∈ range k, A j l (k - 1 - l) - ∑ l ∈ range K, A j l k - E j k) =
        -σA.coefficient q r - σE.coefficient q r := by
    rw [Nat.sum_range_sum_range_sub_sum_range_sub_eq A E]
    simp only [σA, σE, A, E, coefficient_sum, coefficient_inclusion, Finset.sum_apply,
      coefficient_ofSymbol_sharpTerm (hr := hr)]
  simp_rw [coefficient_sharpTerm_expansionRightNormalizedResolventParametrix hr, hsplit]
  rw [sum_congr rfl fun k _ ↦ sum_add_distrib, sum_add_distrib, hg]
  simp_rw [← smul_sum]
  rw [hrest]
  simp only [coefficient_sub, Pi.sub_apply, smul_sub, smul_neg]
  abel

/-- The symbol identity of the truncated right parametrix of the expansion, for the symbols with
coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` written through `TauCeti.Symbol.expansionSum`. -/
theorem exists_sum_coefficient_sharpTerm_expansionSum_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ))) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)), σ.HasParameterDecay ∧
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.expansionSum a K e).coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (c.sharpTerm
              ((expansionRightNormalizedResolventParametrix p hp a N).toSymbol hr)
                k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  obtain ⟨σ, hσd, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hN hK e
  refine ⟨σ, hσd, fun hr _ hc ↦ hσ hr ?_⟩
  simpa only [Symbol.coefficient_expansionSum] using hc

/-- **A right parametrix of an expansion in the weakly parametric calculus.** Let `p` be
parameter-elliptic on `R`, let `aₗ` be symbols of orders `d - (l + 1)`, and let `b` be an
asymptotic sum of the terms `qⱼ` of the formal right parametrix of `1 - r (p + a₀ + a₁ + ⋯)`, a
weakly parameter-dependent symbol of frequency order `0`. For every `K ≥ 1` and every symbol `e` of
order `d - K` there are weakly parameter-dependent symbols `ρ` of frequency order `-K` and `σ` of
frequency order `d - K` such that at every parameter `r ∈ R` the first `K` composition terms of any
symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` with `b(r)` add up to

`∑_{k < K} sharpTerm c b(r) k = 1 + ρ(r) + r σ(r)`. -/
theorem
  exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_expansionRightNormalizedResolventTerms
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionRightNormalizedResolventTerms p hp a)) {K : ℕ} (hK : K ≠ 0)
    (e : Symbol n V V (d - (K : ℝ))) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ)))
      (σ : WeakParameterSymbol n R V V d (d - (K : ℝ))),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (c.sharpTerm (b.toSymbol hr) k).coefficient q =
            ContinuousLinearMap.id ℂ V + ρ.coefficient q r + r • σ.coefficient q r := by
  obtain ⟨w, hw⟩ := isAsymptoticSum_iff.1 hb K
  obtain ⟨σ, -, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hK hK (Symbol.inclusion (by simp) e)
  have hle (k : ℕ) {m : ℝ} (hm : m ≤ d) : m + -(K : ℝ) - (k : ℝ) ≤ d - K := by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hla (l : ℕ) : d - ((l + 1 : ℕ) : ℝ) ≤ d := by
    linarith [(Nat.cast_nonneg (l + 1) : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ))]
  have hle' : d - (K : ℝ) ≤ d := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  -- The composition terms of `p + a₀ + ⋯ + a_{K-2} + e` with the remainder `w`.
  obtain ⟨σ', hσ'⟩ := exists_sum_add_eq_id_add_add_smul w σ fun k ↦
    inclusion (hle k le_rfl) le_rfl ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm w k) +
      ∑ l ∈ range (K - 1), inclusion (hle k (hla l)) le_rfl
        ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm w k) +
      inclusion (hle k hle') le_rfl
        ((ofSymbol e : WeakParameterSymbol n R V V d _).sharpTerm w k)
  refine ⟨w, σ', fun {μ} {r} hr {c} hc q ↦ ?_⟩
  have hc' : c.coefficient = fun q ↦ 1 - r • (p.coefficient q +
      ∑ l ∈ range (K - 1), (a l).coefficient q +
        (Symbol.inclusion (by simp) e : Symbol n V V (d - ((min K K : ℕ) : ℝ))).coefficient q) := by
    simpa using hc
  have hbw : (b.toSymbol hr).coefficient =
      ((expansionRightNormalizedResolventParametrix p hp a K).toSymbol hr).coefficient +
        (w.toSymbol hr).coefficient := by
    funext q
    simp [← hw]
  simp_rw [Symbol.coefficient_sharpTerm_eq_add_right hbw, Pi.add_apply]
  refine hσ' q (hσ hr hc' q) ?_
  -- The composition terms of `c` with `w(r)`: the constant `1` only contributes `w(r)`.
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  simp only [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add hc, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, Finset.sum_apply, sum_sub_distrib, ← smul_sum]
  rw [sum_range_succ', Symbol.coefficient_sharpTerm_zero]
  simp only [Symbol.const_sharpTerm_succ, Symbol.coefficient_zero, Pi.zero_apply, sum_const_zero,
    zero_add, Symbol.coefficient_const, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    coefficient_toSymbol]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [coefficient_add, coefficient_inclusion, coefficient_sum, Pi.add_apply,
    Finset.sum_apply, ← coefficient_ofSymbol_sharpTerm (hr := hr)]

end Right

/-! ### The formal left parametrix of an expansion -/

section Left

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-- `X (r (1 - r p)⁻¹) (1 - r p) = r X`: the identity behind the recursion of the left
parametrix. -/
private theorem comp_coefficient_resolvent_comp_sub_eq {r : ℂ} (hr : r ∈ R)
    (q : CoordinateSpace n × CoordinateSpace n) (X : V →L[ℂ] V) :
    (X ∘L (resolvent p hp).coefficient q r) ∘L 1 -
      r • ((X ∘L (resolvent p hp).coefficient q r) ∘L p.coefficient q) = r • X := by
  rw [← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc, coefficient_resolvent_comp q hr,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- **The formal left parametrix of an expansion.** For a parameter-elliptic symbol `p` and a
parameter `r ∈ R`, the values `qⱼ(r)` of the terms
`qⱼ = expansionLeftNormalizedResolventTerms p hp a j` solve the formal composition equations with
the expansion `(1 - r p, -r a₀, -r a₁, …)`, of the orders `d, d - 1, d - 2, …`: the sum of the
composition terms `sharpTerm qⱼ(r) (1 - r p) k` with `j + k = N` and
`-r sharpTerm qⱼ(r) aₗ k` with `j + (l + 1) + k = N` is the identity for `N = 0` and vanishes for
`N ≥ 1`. Here `1 - r p` contributes through the constant symbol `1` and through `p`. -/
theorem sum_coefficient_sharpTerm_expansionLeftNormalizedResolventTerms {r : ℂ} (hr : r ∈ R)
    (N : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ j ∈ range (N + 1),
        ((((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
            (Symbol.const (1 : V →L[ℂ] V)) (N - j)).coefficient q -
          r • ((((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm p
              (N - j)).coefficient q +
            ∑ l ∈ range (N - j), (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol
              hr).sharpTerm (a l) (N - j - 1 - l)).coefficient q)) =
      if N = 0 then ContinuousLinearMap.id ℂ V else 0 := by
  rcases N with _ | N
  · have h := coefficient_normalizedResolvent_comp (hp := hp) q hr
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul] at h
    simpa [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const] using h
  rw [sum_range_succ, Nat.sub_self]
  -- The last term is `qₙ₊₁(r) (1 - r p) = r X`, with `X` the sum composed with the resolvent.
  have hlast : (((expansionLeftNormalizedResolventTerms p hp a (N + 1)).toSymbol hr).sharpTerm
      (Symbol.const (1 : V →L[ℂ] V)) 0).coefficient q -
      r • ((((expansionLeftNormalizedResolventTerms p hp a (N + 1)).toSymbol hr).sharpTerm p
        0).coefficient q + ∑ l ∈ range 0,
          (((expansionLeftNormalizedResolventTerms p hp a (N + 1)).toSymbol hr).sharpTerm (a l)
            (0 - 1 - l)).coefficient q) =
      r • ∑ j ∈ range (N + 1),
        (((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)).coefficient q r) := by
    simp only [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const, coefficient_toSymbol,
      range_zero, sum_empty, add_zero, coefficient_expansionLeftNormalizedResolventTerms_succ]
    exact comp_coefficient_resolvent_comp_sub_eq hr q _
  rw [hlast]
  -- The other terms are `-r` times the summands of `X`.
  have hterm : ∀ j ∈ range (N + 1),
      (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
          (Symbol.const (1 : V →L[ℂ] V)) (N + 1 - j)).coefficient q -
        r • ((((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm p
            (N + 1 - j)).coefficient q +
          ∑ l ∈ range (N + 1 - j), (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol
            hr).sharpTerm (a l) (N + 1 - j - 1 - l)).coefficient q) =
      -(r • (((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)).coefficient q r)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, N + 1 - j = k + 1 := ⟨N - j, by grind⟩
    have hl : ∀ l, N + 1 - j - 1 - l = N - j - l := fun l ↦ by omega
    rw [hk, Symbol.sharpTerm_const_succ, Symbol.coefficient_zero, Pi.zero_apply, zero_sub, ← hk]
    simp only [← coefficient_sharpTerm_ofSymbol (hr := hr)]
    congr 3
    exact sum_congr rfl fun l _ ↦
      congrFun (congrFun (coefficient_sharpTerm_congr_index _ _ (hl l)) q) r
  rw [sum_congr rfl hterm, sum_neg_distrib, ← smul_sum, neg_add_cancel]
  simp

/-! ### The truncated left parametrix of an expansion -/

/-- The orders of the summands of the remainder terms with the lower-order terms `aₗ`. -/
private theorem expansionLeftRemainder_order_le (j u : ℕ) (l : Fin (u + 1)) :
    -((j : ℕ) : ℝ) + (d - (((l : ℕ) + 1 : ℕ) : ℝ)) - ((u - l : ℕ) : ℝ) ≤
      d - ((j + (u + 1) : ℕ) : ℝ) := by
  have hl := l.isLt
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- The weakly parameter-dependent symbols `σⱼᵤ` of frequency order `d - (j + u)` such that the
formal composition terms of total degree `j + u` of the term `qⱼ(r)` of the formal left parametrix
with the expansion `(1 - r p, -r a₀, -r a₁, …)` are `r σⱼᵤ(r)` for `j + u ≥ 1`:
`-(sharpTerm qⱼ p u + ∑_{l < u} sharpTerm qⱼ aₗ (u - 1 - l))` for `u ≥ 1`, and for `u = 0` the sum
`expansionLeftSharpTermSum` that the recursion composes with the resolvent to obtain `qⱼ`. -/
private def expansionLeftRemainderTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) :
    (j u : ℕ) → WeakParameterSymbol n R V V d (d - ((j + u : ℕ) : ℝ))
  | j, u + 1 => -(inclusion (le_of_eq (by push_cast; ring)) le_rfl
      ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
        (ofSymbol p : WeakParameterSymbol n R V V d d) (u + 1)) +
      ∑ l : Fin (u + 1), inclusion (expansionLeftRemainder_order_le j u l) le_rfl
        ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
          (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (u - l)))
  | j + 1, 0 => inclusion (le_of_eq (by simp)) le_rfl
      (expansionLeftSharpTermSum p a j fun i ↦ expansionLeftNormalizedResolventTerms p hp a i)
  | 0, 0 => 0

/-- For `j + u ≥ 1`, the formal composition terms of total degree `j + u` of `qⱼ(r)` with the
expansion `(1 - r p, -r a₀, -r a₁, …)` add up to `r σⱼᵤ(r)`. -/
private theorem sum_coefficient_sharpTerm_expansionLeftNormalizedResolventTerms_eq_smul {r : ℂ}
    (hr : r ∈ R) {j u : ℕ} (hju : j + u ≠ 0) (q : CoordinateSpace n × CoordinateSpace n) :
    (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
        (Symbol.const (1 : V →L[ℂ] V)) u).coefficient q -
      r • ((((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm p
          u).coefficient q +
        ∑ l ∈ range u, (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
          (a l) (u - 1 - l)).coefficient q) =
      r • (expansionLeftRemainderTerms p hp a j u).coefficient q r := by
  rcases u with _ | u
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hju)
    simp only [Symbol.coefficient_sharpTerm_zero, Symbol.coefficient_const, coefficient_toSymbol,
      range_zero, sum_empty, add_zero, coefficient_expansionLeftNormalizedResolventTerms_succ]
    rw [comp_coefficient_resolvent_comp_sub_eq hr]
    simp only [expansionLeftRemainderTerms, coefficient_inclusion,
      coefficient_expansionLeftSharpTermSum]
  · rw [Symbol.sharpTerm_const_succ, Symbol.coefficient_zero, Pi.zero_apply, zero_sub]
    simp only [← coefficient_sharpTerm_ofSymbol (hr := hr),
      expansionLeftRemainderTerms, coefficient_neg, coefficient_add, coefficient_inclusion,
      coefficient_sum, Pi.neg_apply, Pi.add_apply, Finset.sum_apply, smul_neg]
    congr 3
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_congr _ _ fun l ↦ ?_
    exact congrFun (congrFun (coefficient_sharpTerm_congr_index _ _ (by omega)) q) r

variable (p hp a) in
/-- The sum `Bₙ = ∑_{j < N} qⱼ` of the first `N` terms of the formal left parametrix of the
expansion `1 - r (p + a₀ + a₁ + ⋯)`, a weakly parameter-dependent symbol of frequency order `0`. -/
def expansionLeftNormalizedResolventParametrix (N : ℕ) : WeakParameterSymbol n R V V d 0 :=
  ∑ j ∈ range N, inclusion (neg_nonpos.2 (Nat.cast_nonneg j)) le_rfl
    (expansionLeftNormalizedResolventTerms p hp a j)

@[simp]
theorem coefficient_expansionLeftNormalizedResolventParametrix (N : ℕ) :
    (expansionLeftNormalizedResolventParametrix p hp a N).coefficient =
      ∑ j ∈ range N, (expansionLeftNormalizedResolventTerms p hp a j).coefficient := by
  simp [expansionLeftNormalizedResolventParametrix, coefficient_sum]

/-- **The truncated left parametrix of a one-term expansion.** Without lower-order terms, the
truncated left parametrix of the expansion `1 - r (p + 0 + 0 + ⋯)` is that of `1 - r p`. -/
@[simp]
theorem expansionLeftNormalizedResolventParametrix_zero_right (N : ℕ) :
    expansionLeftNormalizedResolventParametrix p hp (fun _ ↦ 0) N =
      leftNormalizedResolventParametrix p hp N := by
  refine coefficient_injective ?_
  rw [coefficient_expansionLeftNormalizedResolventParametrix,
    expansionLeftNormalizedResolventTerms_zero_right,
    coefficient_leftNormalizedResolventParametrix]

/-- The truncation `Bₙ = ∑_{j < N} qⱼ` of the formal left parametrix of an expansion decays in the
parameter. -/
theorem hasParameterDecay_expansionLeftNormalizedResolventParametrix (N : ℕ) :
    (expansionLeftNormalizedResolventParametrix p hp a N).HasParameterDecay :=
  HasParameterDecay.sum _ fun j _ ↦
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a j).inclusion _

/-- At a parameter `r ∈ R`, the composition terms of the value of the truncated left parametrix
of an expansion with a symbol `c` are the sums of those of the values of its terms. -/
theorem coefficient_sharpTerm_expansionLeftNormalizedResolventParametrix {μ : ℝ} {r : ℂ}
    (hr : r ∈ R) (c : Symbol n V V μ) (N k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    (((expansionLeftNormalizedResolventParametrix p hp a N).toSymbol hr).sharpTerm c
        k).coefficient q =
      ∑ j ∈ range N, (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm c
        k).coefficient q := by
  rw [Symbol.coefficient_sharpTerm_eq_sum_left (range N) (fun _ ↦ 1)
    (fun j ↦ (expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr)
    (funext fun q ↦ by simp) c k]
  simp

omit [CompleteSpace V] in
/-- The composition terms of any symbol `b` with a symbol `c` with coefficient
`1 - r (p + ∑_{l < L} aₗ + e)` split into those with the constant `1`, with `p`, with the `aₗ` and
with `e`. -/
private theorem coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add_right {μ μ' μ₁ : ℝ}
    {r : ℂ} {L : ℕ} {e : Symbol n V V μ₁} {c : Symbol n V V μ}
    (hc : c.coefficient = fun q ↦ 1 - r • (p.coefficient q +
      ∑ l ∈ range L, (a l).coefficient q + e.coefficient q))
    (b : Symbol n V V μ') (k : ℕ) :
    (b.sharpTerm c k).coefficient = (b.sharpTerm (Symbol.const (1 : V →L[ℂ] V)) k).coefficient -
      r • ((b.sharpTerm p k).coefficient + ∑ l ∈ range L, (b.sharpTerm (a l) k).coefficient +
        (b.sharpTerm e k).coefficient) := by
  have hd : d ≤ max d μ₁ := le_max_left _ _
  have hl : ∀ l : ℕ, d - ((l + 1 : ℕ) : ℝ) ≤ max d μ₁ := fun l ↦ by
    have : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [le_max_left d μ₁]
  set S : Symbol n V V (max d μ₁) := ∑ l ∈ range L, Symbol.inclusion (hl l) (a l)
  set X : Symbol n V V (max d μ₁) :=
    Symbol.inclusion hd p + S + Symbol.inclusion (le_max_right _ _) e
  have hcX : c.coefficient =
      (Symbol.const (1 : V →L[ℂ] V)).coefficient + ((-r) • X).coefficient := by
    funext q
    simp [hc, X, S, Symbol.coefficient_sum, Symbol.coefficient_const, sub_eq_add_neg]
    abel
  have hS : (b.sharpTerm S k).coefficient = ∑ l ∈ range L, (b.sharpTerm (a l) k).coefficient := by
    rw [Symbol.coefficient_sharpTerm_eq_sum_right (range L) (fun _ ↦ 1) a
      (by simp [S, Symbol.coefficient_sum]) b k]
    simp
  have hX : (b.sharpTerm X k).coefficient = (b.sharpTerm p k).coefficient +
      ∑ l ∈ range L, (b.sharpTerm (a l) k).coefficient + (b.sharpTerm e k).coefficient := by
    rw [Symbol.coefficient_sharpTerm_eq_add_right (b₁ := Symbol.inclusion hd p + S) (b₂ := e)
        (by simp [X]) b k,
      Symbol.coefficient_sharpTerm_eq_add_right (b₁ := p) (b₂ := S) (by simp) b k, hS]
  rw [Symbol.coefficient_sharpTerm_eq_add_right hcX, Symbol.coefficient_sharpTerm_smul, hX]
  simp [sub_eq_add_neg]
  abel

/-- The orders of the composition terms of `qⱼ` with the lower-order terms `aₗ` left over in the
truncated left parametrix: their total degree is at least `K + 1`. -/
private theorem expansionLeft_lower_order_le (N j l i : ℕ) {K : ℕ} :
    -((j : ℕ) : ℝ) + (d - ((l + 1 : ℕ) : ℝ)) - ((K - l + i : ℕ) : ℝ) ≤
      d - ((min N (K + 1) : ℕ) : ℝ) := by
  linarith [expansionRight_lower_order_le (d := d) N j l i (K := K)]

/-- The orders of the composition terms of `qⱼ` with a symbol `e` of order `d - M`. -/
private theorem expansionLeft_remainder_order_le {M : ℝ} (j k : ℕ) :
    -((j : ℕ) : ℝ) + (d - M) - ((k : ℕ) : ℝ) ≤ d - M := by
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **The truncated left parametrix of an expansion.** Let `p` be parameter-elliptic on `R`, let
`aₗ` be symbols of orders `d - (l + 1)`, and `N, K ≥ 1`. For every symbol `e` of order
`d - min N K`, there is a weakly parameter-dependent symbol `σ` of frequency order `d - min N K`
such that at every parameter `r ∈ R` the first `K` composition terms of the value `Bₙ(r)` of the
sum `Bₙ = ∑_{j < N} qⱼ` of the first `N` terms of the formal left parametrix of the expansion with
any symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` add up to the identity plus
`r σ(r)`:

`∑_{k < K} sharpTerm Bₙ(r) c k = 1 + r σ(r)`. -/
theorem exists_sum_coefficient_sharpTerm_expansionLeftNormalizedResolventParametrix_eq_add
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ))) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (((expansionLeftNormalizedResolventParametrix p hp a N).toSymbol
              hr).sharpTerm c k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  set σ₁ := remainderTermSum (expansionLeftRemainderTerms p hp a) N K
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  -- The lower-order terms of the composition missing from the formal equations, and those of `e`.
  set σA : WeakParameterSymbol n R V V d (d - ((min N K.succ : ℕ) : ℝ)) :=
    ∑ j ∈ range N, ∑ l ∈ range K, ∑ i ∈ range (K + 1 - (K - l)),
      inclusion (expansionLeft_lower_order_le N j l i) le_rfl
      ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
        (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (K - l + i))
  set σE : WeakParameterSymbol n R V V d (d - ((min N K.succ : ℕ) : ℝ)) :=
    ∑ j ∈ range N, ∑ k ∈ range (K + 1), inclusion (expansionLeft_remainder_order_le j k) le_rfl
      ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
        (ofSymbol e : WeakParameterSymbol n R V V d _) k)
  refine ⟨σ₁ - σA - σE, fun {μ} {r} hr {c} hc q ↦ ?_⟩
  rw [Nat.succ_sub_one] at hc
  -- Abbreviations for the composition terms of `qⱼ(r)`.
  set C := fun j k ↦ (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
    (Symbol.const (1 : V →L[ℂ] V)) k).coefficient q
  set P := fun j k ↦ (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
    p k).coefficient q
  set A := fun j l k ↦ (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
    (a l) k).coefficient q
  set E := fun j k ↦ (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol hr).sharpTerm
    e k).coefficient q
  -- The formal composition terms `g j k` with the expansion, compared with those with `c`.
  set g := fun j k ↦ C j k - r • (P j k + ∑ l ∈ range k, A j l (k - 1 - l))
  have hsplit (j k : ℕ) : (((expansionLeftNormalizedResolventTerms p hp a j).toSymbol
      hr).sharpTerm c k).coefficient q =
      g j k + r • (∑ l ∈ range k, A j l (k - 1 - l) - ∑ l ∈ range K, A j l k - E j k) := by
    rw [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add_right hc]
    simp only [g, C, P, A, E, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_sub, smul_add]
    abel
  have hg : ∑ k ∈ range (K + 1), ∑ j ∈ range N, g j k =
      ContinuousLinearMap.id ℂ V + r • σ₁.coefficient q r :=
    sum_range_sum_range_eq_id_add_smul hN hK _ q
      (fun L ↦ sum_coefficient_sharpTerm_expansionLeftNormalizedResolventTerms hr L q)
      fun _ _ hju ↦
        sum_coefficient_sharpTerm_expansionLeftNormalizedResolventTerms_eq_smul hr hju q
  have hrest : ∑ k ∈ range (K + 1), ∑ j ∈ range N,
      (∑ l ∈ range k, A j l (k - 1 - l) - ∑ l ∈ range K, A j l k - E j k) =
        -σA.coefficient q r - σE.coefficient q r := by
    rw [Nat.sum_range_sum_range_sub_sum_range_sub_eq A E]
    simp only [σA, σE, A, E, coefficient_sum, coefficient_inclusion, Finset.sum_apply,
      coefficient_sharpTerm_ofSymbol (hr := hr)]
  simp_rw [coefficient_sharpTerm_expansionLeftNormalizedResolventParametrix hr, hsplit]
  rw [sum_congr rfl fun k _ ↦ sum_add_distrib, sum_add_distrib, hg]
  simp_rw [← smul_sum]
  rw [hrest]
  simp only [coefficient_sub, Pi.sub_apply, smul_sub, smul_neg]
  abel

/-- **A left parametrix of an expansion in the weakly parametric calculus.** Let `p` be
parameter-elliptic on `R`, let `aₗ` be symbols of orders `d - (l + 1)`, and let `b` be an
asymptotic sum of the terms `qⱼ` of the formal left parametrix of `1 - r (p + a₀ + a₁ + ⋯)`, a
weakly parameter-dependent symbol of frequency order `0`. For every `K ≥ 1` and every symbol `e` of
order `d - K` there are weakly parameter-dependent symbols `ρ` of frequency order `-K` and `σ` of
frequency order `d - K` such that at every parameter `r ∈ R` the first `K` composition terms of
`b(r)` with any symbol `c` with coefficient `1 - r (p + a₀ + ⋯ + a_{K-2} + e)` add up to

`∑_{k < K} sharpTerm b(r) c k = 1 + ρ(r) + r σ(r)`. -/
theorem
  exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_expansionLeftNormalizedResolventTerms
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (expansionLeftNormalizedResolventTerms p hp a)) {K : ℕ} (hK : K ≠ 0)
    (e : Symbol n V V (d - (K : ℝ))) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ)))
      (σ : WeakParameterSymbol n R V V d (d - (K : ℝ))),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, ((b.toSymbol hr).sharpTerm c k).coefficient q =
            ContinuousLinearMap.id ℂ V + ρ.coefficient q r + r • σ.coefficient q r := by
  obtain ⟨w, hw⟩ := isAsymptoticSum_iff.1 hb K
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionLeftNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hK hK (Symbol.inclusion (by simp) e)
  have hle (k : ℕ) {m : ℝ} (hm : m ≤ d) : -(K : ℝ) + m - (k : ℝ) ≤ d - K := by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hla (l : ℕ) : d - ((l + 1 : ℕ) : ℝ) ≤ d := by
    linarith [(Nat.cast_nonneg (l + 1) : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ))]
  have hle' : d - (K : ℝ) ≤ d := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  -- The composition terms of the remainder `w` with `p + a₀ + ⋯ + a_{K-2} + e`.
  obtain ⟨σ', hσ'⟩ := exists_sum_add_eq_id_add_add_smul w σ fun k ↦
    inclusion (hle k le_rfl) le_rfl (w.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k) +
      ∑ l ∈ range (K - 1), inclusion (hle k (hla l)) le_rfl
        (w.sharpTerm (ofSymbol (a l) : WeakParameterSymbol n R V V d _) k) +
      inclusion (hle k hle') le_rfl
        (w.sharpTerm (ofSymbol e : WeakParameterSymbol n R V V d _) k)
  refine ⟨w, σ', fun {μ} {r} hr {c} hc q ↦ ?_⟩
  have hc' : c.coefficient = fun q ↦ 1 - r • (p.coefficient q +
      ∑ l ∈ range (K - 1), (a l).coefficient q +
        (Symbol.inclusion (by simp) e : Symbol n V V (d - ((min K K : ℕ) : ℝ))).coefficient q) := by
    simpa using hc
  have hbw : (b.toSymbol hr).coefficient =
      ((expansionLeftNormalizedResolventParametrix p hp a K).toSymbol hr).coefficient +
        (w.toSymbol hr).coefficient := by
    funext q
    simp [← hw]
  simp_rw [Symbol.coefficient_sharpTerm_eq_add_left hbw, Pi.add_apply]
  refine hσ' q (hσ hr hc' q) ?_
  -- The composition terms of `w(r)` with `c`: the constant `1` only contributes `w(r)`.
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  simp only [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_add_right hc, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, Finset.sum_apply, sum_sub_distrib, ← smul_sum]
  rw [sum_range_succ', Symbol.coefficient_sharpTerm_zero]
  simp only [Symbol.sharpTerm_const_succ, Symbol.coefficient_zero, Pi.zero_apply, sum_const_zero,
    zero_add, Symbol.coefficient_const, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    coefficient_toSymbol]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [coefficient_add, coefficient_inclusion, coefficient_sum, Pi.add_apply,
    Finset.sum_apply, ← coefficient_sharpTerm_ofSymbol (hr := hr)]

end Left

end WeakParameterSymbol

end TauCeti
