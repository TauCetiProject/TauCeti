/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Truncated parametrices of symbols elliptic with parameter

Let `a((x, ξ), z)` be a strongly parameter-dependent symbol of order `m` (`TauCeti.ParameterSymbol`)
which is elliptic with parameter, with no polynomial condition in the frequency. Its formal left
and right parametrices `bⱼ` (`TauCeti.ParameterSymbol.leftInverseTerms`,
`TauCeti.ParameterSymbol.rightInverseTerms`), with `bⱼ` of order `-m - j` and `b₀ = a⁻¹`, solve the
formal composition equations order by order. This file shows that their truncations
`Bₙ = ∑_{j < N} bⱼ` (`TauCeti.ParameterSymbol.leftParametrix`,
`TauCeti.ParameterSymbol.rightParametrix`) invert `a` up to order `-min N K` in the first `K`
terms of the composition expansion:

`∑_{k < K} sharpTerm Bₙ a k = 1 + r` and `∑_{k < K} sharpTerm a Bₙ k = 1 + r'`

for parameter-dependent symbols `r`, `r'` of order `-min N K`
(`TauCeti.ParameterSymbol.exists_sum_coefficient_sharpTerm_leftParametrix_eq_add`,
`TauCeti.ParameterSymbol.exists_sum_coefficient_sharpTerm_rightParametrix_eq_add`). By the formal
composition equations, the terms `sharpTerm bⱼ a k` with `j + k < min N K` add up to the identity;
the remaining ones, with `j < N`, `k < K` and `j + k ≥ min N K`, have order `-(j + k) ≤ -min N K`
and make up the remainder. Since `z` counts as two frequency orders, the remainder decays like
`(1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (-min N K)`, also as `z → ∞` at a fixed frequency.

At every spectral parameter `z ∈ Λ` the parameter-dependent composition terms are the composition
terms of the ordinary symbols (`TauCeti.ParameterSymbol.toSymbol_sharpTerm`), so these are
parametrix identities in the ordinary symbol calculus whose remainders `r(z)` have order
`-min N K` uniformly in `z`. For the symbol of `A - z`, with `A` an elliptic operator of order
`2`, the right parametrix is the symbol-level approximation of the resolvent `(A - z)⁻¹` that
enters the contour integrals defining the complex powers of `A`. If `a` has frequency degree less
than `d`, the composition expansion of `a` with the right parametrix terminates after the terms
`k < d`, and for `N ≥ 1` the identity `∑_{k < d} sharpTerm a Bₙ k = 1 + rₙ` with an explicit
remainder of order `-N` is `TauCeti.ParameterSymbol.sum_coefficient_sharpTerm_rightParametrix`.

The same holds for an expansion `e ∼ ∑ᵢ eᵢ`, with `eᵢ` of order `m - i` and `e₀` elliptic with
parameter, in place of the single symbol `a`. The truncation `Bₙ = ∑_{j < N} qⱼ`
(`TauCeti.ParameterSymbol.expansionRightParametrix`) of its formal right inverse
(`TauCeti.ParameterSymbol.expansionRightInverseTerms`) satisfies

`∑_{i < I} ∑_{k < K} sharpTerm eᵢ Bₙ k = 1 + r`

for a parameter-dependent symbol `r` of order `-min (min I K) N`
(`TauCeti.ParameterSymbol.exists_sum_sum_coefficient_sharpTerm_expansionRightParametrix_eq_add`).
An asymptotic sum `B` of all the `qⱼ` differs from `Bₙ` by a symbol of order `-m - N`, also after
composition on the left with a fixed symbol
(`TauCeti.ParameterSymbol.exists_comp_eq_comp_expansionRightParametrix_add`).
For the cut-off expansion of the symbol of `A - z`, whose leading term is modified near
`(ξ, z) = (0, 0)` to be elliptic with parameter on a neighbourhood of the closed negative real
axis, `Bₙ` is the truncation of Seeley's resolvent parametrix. The composition terms used here are
additive in the left factor (`TauCeti.ParameterSymbol.coefficient_sharpTerm_eq_add_left`,
`TauCeti.ParameterSymbol.coefficient_sharpTerm_eq_sum_left`), as for ordinary symbols.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9 and §11.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Finset TopologicalSpace

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : Opens ℂ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}

/-- At every spectral parameter, the composition terms of parameter-dependent symbols are the
composition terms `TauCeti.Symbol.sharpTerm` of their symbols at that parameter. Outside `Λ`
both sides vanish. -/
@[simp]
theorem toSymbol_sharpTerm (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m)
    (k : ℕ) (z : ℂ) :
    (b.sharpTerm a k).toSymbol z = (b.toSymbol z).sharpTerm (a.toSymbol z) k := by
  ext1
  funext ⟨x, ξ⟩
  by_cases hz : z ∈ Λ
  · rw [coefficient_toSymbol, coefficient_sharpTerm b a k x ξ hz, Symbol.coefficient_sharpTerm]
    simp [mixedDeriv_def]
  · simp [Symbol.coefficient_sharpTerm, toSymbol_of_notMem _ hz, mixedDeriv_def, ← Pi.zero_def]

/-- The orders of the composition terms in the remainders of the truncated parametrices: for a
symbol `a` of order `m` and a parametrix term `bⱼ` of order `-m - j`, the terms `sharpTerm a bⱼ k`
and `sharpTerm bⱼ a k` have order `-(j + k)`, which is at most `-L` for `k = L - j + l`. -/
theorem sharpTerm_inverseTerms_order_le (L j l : ℕ) :
    m + (-m - j) - ((L - j + l : ℕ) : ℝ) ≤ -(L : ℝ) := by
  have : (L : ℝ) ≤ j + ((L - j + l : ℕ) : ℝ) := by
    exact_mod_cast (by omega : L ≤ j + (L - j + l))
  linarith

/-- The composition terms are additive in the first symbol, for symbols of possibly different
orders: if `a₀ = a₁ + a₂` coefficientwise, then
`sharpTerm a₀ b k = sharpTerm a₁ b k + sharpTerm a₂ b k` coefficientwise. -/
theorem coefficient_sharpTerm_eq_add_left {μ₁ μ₂ : ℝ} {a₀ : ParameterSymbol n Λ W U m'}
    {a₁ : ParameterSymbol n Λ W U μ₁} {a₂ : ParameterSymbol n Λ W U μ₂}
    (h : a₀.coefficient = a₁.coefficient + a₂.coefficient) (b : ParameterSymbol n Λ V W m)
    (k : ℕ) :
    (a₀.sharpTerm b k).coefficient =
      (a₁.sharpTerm b k).coefficient + (a₂.sharpTerm b k).coefficient := by
  funext ⟨⟨x, ξ⟩, z⟩
  have h' := congrFun (Symbol.coefficient_sharpTerm_eq_add_left (a₀ := a₀.toSymbol z)
    (a₁ := a₁.toSymbol z) (a₂ := a₂.toSymbol z)
    (funext fun q => by simp only [coefficient_toSymbol, h, Pi.add_apply]) (b.toSymbol z) k)
    (x, ξ)
  simpa only [← toSymbol_sharpTerm, coefficient_toSymbol, Pi.add_apply] using h'

/-- The composition terms are linear in the first symbol, for symbols of possibly different
orders: if `a₀ = ∑ᵢ cᵢ aᵢ` coefficientwise, then `sharpTerm a₀ b k = ∑ᵢ cᵢ sharpTerm aᵢ b k`
coefficientwise. -/
theorem coefficient_sharpTerm_eq_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ) {μ : ι → ℝ}
    (a : (i : ι) → ParameterSymbol n Λ W U (μ i)) {a₀ : ParameterSymbol n Λ W U m'}
    (h : a₀.coefficient = ∑ i ∈ s, c i • (a i).coefficient) (b : ParameterSymbol n Λ V W m)
    (k : ℕ) :
    (a₀.sharpTerm b k).coefficient = ∑ i ∈ s, c i • ((a i).sharpTerm b k).coefficient := by
  funext ⟨⟨x, ξ⟩, z⟩
  have h' := congrFun (Symbol.coefficient_sharpTerm_eq_sum_left s c (fun i => (a i).toSymbol z)
    (a₀ := a₀.toSymbol z)
    (funext fun q => by simp only [coefficient_toSymbol, h, Finset.sum_apply, Pi.smul_apply])
    (b.toSymbol z) k) (x, ξ)
  simpa only [← toSymbol_sharpTerm, coefficient_toSymbol, Finset.sum_apply, Pi.smul_apply]
    using h'

variable [CompleteSpace V] {a : ParameterSymbol n Λ V W m}

/-! ### The truncated left parametrix -/

variable (a) in
/-- The sum `∑_{j < N} bⱼ` of the first `N` terms of the formal left parametrix of a symbol `a`
of order `m` elliptic with parameter, a parameter-dependent symbol of order `-m`. -/
def leftParametrix (ha : a.IsElliptic) (N : ℕ) : ParameterSymbol n Λ W V (-m) :=
  ∑ j ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg j)) (a.leftInverseTerms ha j)

@[simp]
theorem leftParametrix_zero (ha : a.IsElliptic) : a.leftParametrix ha 0 = 0 := by
  simp [leftParametrix]

theorem leftParametrix_succ (ha : a.IsElliptic) (N : ℕ) :
    a.leftParametrix ha (N + 1) = a.leftParametrix ha N +
      inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.leftInverseTerms ha N) := by
  simp [leftParametrix, sum_range_succ]

@[simp]
theorem coefficient_leftParametrix (ha : a.IsElliptic) (N : ℕ) :
    (a.leftParametrix ha N).coefficient = ∑ j ∈ range N, (a.leftInverseTerms ha j).coefficient := by
  simp [leftParametrix, coefficient_sum]

/-- The truncated left parametrix with at least one term is the inverse symbol up to a symbol of
order `-m - 1`. -/
theorem exists_coefficient_leftParametrix_eq_inverse_add (ha : a.IsElliptic) (N : ℕ) :
    ∃ d : ParameterSymbol n Λ W V (-m - 1),
      (a.leftParametrix ha (N + 1)).coefficient = (a.inverse ha).coefficient + d.coefficient := by
  refine ⟨∑ j ∈ range N, inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    (a.leftInverseTerms ha (j + 1)), ?_⟩
  funext p
  simp [Finset.sum_range_succ', add_comm]

/-- The composition terms of the truncated left parametrix with `a` are the sums of those of its
terms. -/
theorem coefficient_sharpTerm_leftParametrix (ha : a.IsElliptic) (N k : ℕ)
    (x ξ : CoordinateSpace n) (z : ℂ) :
    ((a.leftParametrix ha N).sharpTerm a k).coefficient ((x, ξ), z) =
      ∑ j ∈ range N, ((a.leftInverseTerms ha j).sharpTerm a k).coefficient ((x, ξ), z) := by
  have h := Symbol.coefficient_sharpTerm_eq_sum_left (range N) (fun _ => 1)
    (fun j => (a.leftInverseTerms ha j).toSymbol z) (a₀ := (a.leftParametrix ha N).toSymbol z)
    (funext fun q => by simp [coefficient_leftParametrix]) (a.toSymbol z) k
  calc ((a.leftParametrix ha N).sharpTerm a k).coefficient ((x, ξ), z)
      = (((a.leftParametrix ha N).toSymbol z).sharpTerm (a.toSymbol z) k).coefficient (x, ξ) := by
        rw [← toSymbol_sharpTerm _ _ _ z, coefficient_toSymbol]
    _ = _ := by
        rw [h, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, one_smul, ← toSymbol_sharpTerm _ _ _ z, coefficient_toSymbol]

/-- **The truncated left parametrix with parameter.** Let `a` be elliptic with parameter. The
first `K` composition terms of the sum `Bₙ = ∑_{j < N} bⱼ` of the first `N` terms of its formal
left parametrix with `a` add up to the identity plus a parameter-dependent symbol `r` of order
`-min N K`: `∑_{k < K} sharpTerm Bₙ a k = 1 + r`. At a spectral parameter `z ∈ Λ` this is an
identity of ordinary symbols by `TauCeti.ParameterSymbol.toSymbol_sharpTerm`. -/
theorem exists_sum_coefficient_sharpTerm_leftParametrix_eq_add (ha : a.IsElliptic) (N K : ℕ) :
    ∃ r : ParameterSymbol n Λ V V (-(min N K : ℕ)), ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range K, ((a.leftParametrix ha N).sharpTerm a k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ V + r.coefficient ((x, ξ), z) := by
  rcases Nat.eq_zero_or_pos (min N K) with h | h
  · refine ⟨inclusion (by simp [h]) (-ofSpatial (fun _ => ContinuousLinearMap.id ℂ V)
      contDiff_const), fun x ξ z hz => ?_⟩
    simp_rw [coefficient_sharpTerm_leftParametrix ha N _ x ξ z]
    rcases Nat.min_eq_zero_iff.1 h with rfl | rfl <;> simp [hz]
  -- The terms `sharpTerm bⱼ a k` with `j + k ≥ min N K`, of order `-(j + k) ≤ -min N K`.
  refine ⟨∑ j ∈ range N, ∑ l ∈ range (K - (min N K - j)),
    inclusion (by linarith [sharpTerm_inverseTerms_order_le (m := m) (min N K) j l])
    ((a.leftInverseTerms ha j).sharpTerm a (min N K - j + l)), fun x ξ z hz => ?_⟩
  simp_rw [coefficient_sharpTerm_leftParametrix ha N _ x ξ z]
  rw [sum_comm, Nat.sum_range_sum_range_eq_add _ (min_le_left N K) (min_le_right N K),
    Nat.sum_range_sum_range_sub_eq (g := fun j k =>
      ((a.leftInverseTerms ha j).sharpTerm a k).coefficient ((x, ξ), z))
      (fun L => sum_coefficient_sharpTerm_leftInverseTerms ha L x ξ hz) h.ne']
  simp [coefficient_sum]

/-! ### The truncated right parametrix -/

variable (a) in
/-- The sum `∑_{j < N} bⱼ` of the first `N` terms of the formal right parametrix of a symbol `a`
of order `m` elliptic with parameter, a parameter-dependent symbol of order `-m`. -/
def rightParametrix (ha : a.IsElliptic) (N : ℕ) : ParameterSymbol n Λ W V (-m) :=
  ∑ j ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg j)) (a.rightInverseTerms ha j)

@[simp]
theorem rightParametrix_zero (ha : a.IsElliptic) : a.rightParametrix ha 0 = 0 := by
  simp [rightParametrix]

theorem rightParametrix_succ (ha : a.IsElliptic) (N : ℕ) :
    a.rightParametrix ha (N + 1) = a.rightParametrix ha N +
      inclusion (sub_le_self _ (Nat.cast_nonneg N)) (a.rightInverseTerms ha N) := by
  simp [rightParametrix, sum_range_succ]

@[simp]
theorem coefficient_rightParametrix (ha : a.IsElliptic) (N : ℕ) :
    (a.rightParametrix ha N).coefficient =
      ∑ j ∈ range N, (a.rightInverseTerms ha j).coefficient := by
  simp [rightParametrix, coefficient_sum]

/-- The truncated right parametrix with at least one term is the inverse symbol up to a symbol of
order `-m - 1`. -/
theorem exists_coefficient_rightParametrix_eq_inverse_add (ha : a.IsElliptic) (N : ℕ) :
    ∃ d : ParameterSymbol n Λ W V (-m - 1),
      (a.rightParametrix ha (N + 1)).coefficient = (a.inverse ha).coefficient + d.coefficient := by
  refine ⟨∑ j ∈ range N, inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    (a.rightInverseTerms ha (j + 1)), ?_⟩
  funext p
  simp [Finset.sum_range_succ', add_comm]

/-- The composition terms of `a` with the truncated right parametrix are the sums of those with
its terms. -/
theorem coefficient_sharpTerm_rightParametrix (ha : a.IsElliptic) (N k : ℕ)
    (x ξ : CoordinateSpace n) (z : ℂ) :
    (a.sharpTerm (a.rightParametrix ha N) k).coefficient ((x, ξ), z) =
      ∑ j ∈ range N, (a.sharpTerm (a.rightInverseTerms ha j) k).coefficient ((x, ξ), z) := by
  have h := Symbol.coefficient_sharpTerm_eq_sum_right (range N) (fun _ => 1)
    (fun j => (a.rightInverseTerms ha j).toSymbol z) (b₀ := (a.rightParametrix ha N).toSymbol z)
    (funext fun q => by simp [coefficient_rightParametrix]) (a.toSymbol z) k
  calc (a.sharpTerm (a.rightParametrix ha N) k).coefficient ((x, ξ), z)
      = ((a.toSymbol z).sharpTerm ((a.rightParametrix ha N).toSymbol z) k).coefficient (x, ξ) := by
        rw [← toSymbol_sharpTerm _ _ _ z, coefficient_toSymbol]
    _ = _ := by
        rw [h, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, one_smul, ← toSymbol_sharpTerm _ _ _ z, coefficient_toSymbol]

/-- **The truncated right parametrix with parameter.** Let `a` be elliptic with parameter. The
first `K` composition terms of `a` with the sum `Bₙ = ∑_{j < N} bⱼ` of the first `N` terms of its
formal right parametrix add up to the identity plus a parameter-dependent symbol `r` of order
`-min N K`: `∑_{k < K} sharpTerm a Bₙ k = 1 + r`. At a spectral parameter `z ∈ Λ` this is an
identity of ordinary symbols by `TauCeti.ParameterSymbol.toSymbol_sharpTerm`. -/
theorem exists_sum_coefficient_sharpTerm_rightParametrix_eq_add (ha : a.IsElliptic) (N K : ℕ) :
    ∃ r : ParameterSymbol n Λ W W (-(min N K : ℕ)), ∀ (x ξ : CoordinateSpace n) {z : ℂ}, z ∈ Λ →
      ∑ k ∈ range K, (a.sharpTerm (a.rightParametrix ha N) k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z) := by
  rcases Nat.eq_zero_or_pos (min N K) with h | h
  · refine ⟨inclusion (by simp [h]) (-ofSpatial (fun _ => ContinuousLinearMap.id ℂ W)
      contDiff_const), fun x ξ z hz => ?_⟩
    simp_rw [coefficient_sharpTerm_rightParametrix ha N _ x ξ z]
    rcases Nat.min_eq_zero_iff.1 h with rfl | rfl <;> simp [hz]
  -- The terms `sharpTerm a bⱼ k` with `j + k ≥ min N K`, of order `-(j + k) ≤ -min N K`.
  refine ⟨∑ j ∈ range N, ∑ l ∈ range (K - (min N K - j)),
    inclusion (sharpTerm_inverseTerms_order_le (min N K) j l)
    (a.sharpTerm (a.rightInverseTerms ha j) (min N K - j + l)), fun x ξ z hz => ?_⟩
  simp_rw [coefficient_sharpTerm_rightParametrix ha N _ x ξ z]
  rw [sum_comm, Nat.sum_range_sum_range_eq_add _ (min_le_left N K) (min_le_right N K),
    Nat.sum_range_sum_range_sub_eq (g := fun j k =>
      (a.sharpTerm (a.rightInverseTerms ha j) k).coefficient ((x, ξ), z))
      (fun L => sum_coefficient_sharpTerm_rightInverseTerms ha L x ξ hz) h.ne']
  simp [coefficient_sum]

/-! ### The truncated right parametrix of an expansion -/

section Expansion

variable (e : (i : ℕ) → ParameterSymbol n Λ V W (m - i)) (he : (e 0).IsElliptic)

/-- The sum `∑_{j < N} qⱼ` of the first `N` terms of the formal right inverse
(`TauCeti.ParameterSymbol.expansionRightInverseTerms`) of an expansion `e ∼ ∑ᵢ eᵢ`, with `eᵢ` of
order `m - i` and `e₀` elliptic with parameter, a parameter-dependent symbol of order `-m`. For the
cut-off expansion of the symbol of `P - z`, with `P` a differential operator of order `2`, these
are the truncations of Seeley's resolvent parametrix. -/
def expansionRightParametrix (N : ℕ) : ParameterSymbol n Λ W V (-m) :=
  ∑ j ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg j)) (expansionRightInverseTerms e he j)

@[simp]
theorem coefficient_expansionRightParametrix (N : ℕ) :
    (expansionRightParametrix e he N).coefficient =
      ∑ j ∈ range N, (expansionRightInverseTerms e he j).coefficient := by
  simp [expansionRightParametrix, coefficient_sum]

/-- The composition terms of a symbol with the truncated right parametrix of an expansion are the
sums of those with its terms. -/
theorem coefficient_sharpTerm_expansionRightParametrix {μ : ℝ} (c : ParameterSymbol n Λ V W μ)
    (N k : ℕ) :
    (c.sharpTerm (expansionRightParametrix e he N) k).coefficient =
      ∑ j ∈ range N, (c.sharpTerm (expansionRightInverseTerms e he j) k).coefficient := by
  funext ⟨⟨x, ξ⟩, z⟩
  have h := congrFun (Symbol.coefficient_sharpTerm_eq_sum_right (range N) (fun _ => 1)
    (fun j => (expansionRightInverseTerms e he j).toSymbol z)
    (b₀ := (expansionRightParametrix e he N).toSymbol z)
    (funext fun q => by simp [coefficient_toSymbol, Finset.sum_apply]) (c.toSymbol z) k) (x, ξ)
  simpa only [← toSymbol_sharpTerm, coefficient_toSymbol, Finset.sum_apply, Pi.smul_apply,
    one_smul] using h

omit [CompleteSpace V] in
/-- The terms of the formal composition `sharpTerms q p` below `N` are the composition terms
`sharpTerm qᵢ pⱼ k` with `i + j + k < N`, summed over the box `i, j, k < N`. -/
private theorem sum_range_coefficient_sharpTerms {m'' : ℝ}
    (q : (i : ℕ) → ParameterSymbol n Λ W U (m' - i))
    (p : (j : ℕ) → ParameterSymbol n Λ V W (m'' - j)) (N : ℕ)
    (y : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    ∑ L ∈ range N, (sharpTerms q p L).coefficient y =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
        if i + j + k < N then ((q i).sharpTerm (p j) k).coefficient y else 0 := by
  set T : ℕ → ℕ → ℕ → V →L[ℂ] U := fun i j k => ((q i).sharpTerm (p j) k).coefficient y
  simp_rw [coefficient_sharpTerms]
  -- Extend the ranges of `i` and `j` in the term `c_L` to `N`.
  have hext (L : ℕ) (hL : L ∈ range N) :
      ∑ i ∈ range (L + 1), ∑ j ∈ range (L + 1),
          (if i + j ≤ L then T i j (L - (i + j)) else 0) =
        ∑ i ∈ range N, ∑ j ∈ range N, if i + j ≤ L then T i j (L - (i + j)) else 0 := by
    have hLN : L + 1 ≤ N := Finset.mem_range.1 hL
    rw [Finset.sum_subset (Finset.range_mono hLN) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => ite_eq_right (by simp at hi; omega)]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_subset (Finset.range_mono hLN) fun j _ hj => ite_eq_right (by simp at hj; omega)
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Substitute `L = i + j + k`.
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h₁ : {L ∈ range N | i + j ≤ L} = Ico (i + j) N := by ext L; simp; omega
  have h₂ : {k ∈ range N | i + j + k < N} = range (N - (i + j)) := by ext k; simp; omega
  rw [h₁, h₂, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel_left]

/-- The order of the composition term `sharpTerm eᵢ qⱼ k` of a term of order `m - i` of an
expansion with a term of order `-m - j` of its formal inverse is `-(i + j + k)`, at most `-N`
when `N ≤ i + j + k`. -/
theorem sharpTerm_expansionInverseTerms_order_le {N i j k : ℕ} (h : N ≤ i + j + k) :
    m - i + (-m - j) - k ≤ -(N : ℝ) := by
  have : (N : ℝ) ≤ i + j + k := by exact_mod_cast h
  linarith

/-- The composition terms `sharpTerm eᵢ qⱼ k` of the terms of an expansion with the terms of its
formal right inverse, over `i < I`, `j < N`, `k < K` and `i + j + k < L` for
`L = min (min I K) N`, add up to the identity for `L ≠ 0`, by the formal composition equations. -/
private theorem sum_sum_sum_coefficient_sharpTerm_expansionRightInverseTerms_of_lt (I K N : ℕ)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K,
      (if i + j + k < min (min I K) N then
        ((e i).sharpTerm (expansionRightInverseTerms e he j) k).coefficient ((x, ξ), z) else 0) =
      if min (min I K) N = 0 then 0 else ContinuousLinearMap.id ℂ W := by
  set L := min (min I K) N
  set T : ℕ → ℕ → ℕ → W →L[ℂ] W := fun i j k =>
    ((e i).sharpTerm (expansionRightInverseTerms e he j) k).coefficient ((x, ξ), z)
  -- These terms lie in the box `i, j, k < L`.
  calc ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, (if i + j + k < L then T i j k else 0)
      = ∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L,
          (if i + j + k < L then T i j k else 0) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : L ≤ I)) fun i _ hi =>
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
            ite_eq_right (by simp at hi; omega)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_subset (Finset.range_mono (by omega : L ≤ N)) fun j _ hj =>
          Finset.sum_eq_zero fun k _ => ite_eq_right (by simp at hj; omega)]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_subset
          (Finset.range_mono (by omega : L ≤ K)) fun k _ hk =>
            ite_eq_right (by simp at hk; omega)).symm
    _ = ∑ L' ∈ range L, (sharpTerms e (expansionRightInverseTerms e he) L').coefficient
          ((x, ξ), z) := (sum_range_coefficient_sharpTerms _ _ L _).symm
    _ = if L = 0 then 0 else ContinuousLinearMap.id ℂ W := by
        rcases Nat.eq_zero_or_pos L with h0 | hpos
        · simp [h0]
        obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hL', Finset.sum_range_succ']
        simp [coefficient_sharpTerms_expansionRightInverseTerms_zero e he x ξ hz]

/-- **The truncated right parametrix of an expansion.** Let `e ∼ ∑ᵢ eᵢ` be an expansion, with
`eᵢ` of order `m - i` and `e₀` elliptic with parameter. The composition terms `sharpTerm eᵢ Bₙ k`
with `i < I` and `k < K` of the terms of `e` with the sum `Bₙ = ∑_{j < N} qⱼ` of the first `N`
terms of its formal right inverse add up to the identity plus a parameter-dependent symbol `r` of
order `-L`, `L = min (min I K) N`: by the formal composition equations, the terms
`sharpTerm eᵢ qⱼ k` with `i + j + k < L` add up to the identity (for `L ≠ 0`), and the others have
order `-(i + j + k) ≤ -L`. -/
theorem exists_sum_sum_coefficient_sharpTerm_expansionRightParametrix_eq_add (I K N : ℕ) :
    ∃ r : ParameterSymbol n Λ W W (-(min (min I K) N : ℕ)), ∀ (x ξ : CoordinateSpace n) {z : ℂ},
      z ∈ Λ → ∑ i ∈ range I, ∑ k ∈ range K,
          ((e i).sharpTerm (expansionRightParametrix e he N) k).coefficient ((x, ξ), z) =
        ContinuousLinearMap.id ℂ W + r.coefficient ((x, ξ), z) := by
  set L := min (min I K) N with hL
  -- For `L = 0` the identity is part of the remainder, a symbol of order `0`.
  refine ⟨(∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, if h : L ≤ i + j + k then
    inclusion (sharpTerm_expansionInverseTerms_order_le h)
      ((e i).sharpTerm (expansionRightInverseTerms e he j) k) else 0) -
    if h : L = 0 then inclusion (by simp [h])
      (ofSpatial (fun _ => ContinuousLinearMap.id ℂ W) contDiff_const) else 0,
    fun x ξ z hz => ?_⟩
  set T : ℕ → ℕ → ℕ → W →L[ℂ] W := fun i j k =>
    ((e i).sharpTerm (expansionRightInverseTerms e he j) k).coefficient ((x, ξ), z)
  have hsum : ∑ i ∈ range I, ∑ k ∈ range K,
      ((e i).sharpTerm (expansionRightParametrix e he N) k).coefficient ((x, ξ), z) =
        ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, T i j k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [coefficient_sharpTerm_expansionRightParametrix, Finset.sum_apply]
    exact Finset.sum_comm
  -- Split the terms at `i + j + k = L`.
  have hsplit : ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, T i j k =
      ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, (if i + j + k < L then T i j k else 0) +
        ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, (if L ≤ i + j + k then T i j k else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases h : i + j + k < L
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  have hhigh : ∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K,
      (if L ≤ i + j + k then T i j k else 0) =
        (∑ i ∈ range I, ∑ j ∈ range N, ∑ k ∈ range K, if h : L ≤ i + j + k then
          inclusion (sharpTerm_expansionInverseTerms_order_le h)
            ((e i).sharpTerm (expansionRightInverseTerms e he j) k) else 0 :
              ParameterSymbol n Λ W W (-(L : ℕ))).coefficient ((x, ξ), z) := by
    simp only [coefficient_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases h : L ≤ i + j + k <;> simp [h, T]
  rw [hsum, hsplit, sum_sum_sum_coefficient_sharpTerm_expansionRightInverseTerms_of_lt e he I K N
    x ξ hz, ← hL, hhigh, coefficient_sub, Pi.sub_apply]
  by_cases h0 : L = 0
  · simp [h0, hz]
  · simp [h0]

/-- Composed on the left with a fixed `Ψ`, an asymptotic sum `B` of the formal right inverse
(`TauCeti.ParameterSymbol.expansionRightInverseTerms`) of an expansion differs from its truncation
to the first `N` terms (`TauCeti.ParameterSymbol.expansionRightParametrix`) by a symbol of order
`μ - m - N`, which vanishes wherever `Ψ` does. -/
theorem exists_comp_eq_comp_expansionRightParametrix_add {B : ParameterSymbol n Λ W V (-m)}
    (hB : IsAsymptoticSum (m := fun j : ℕ ↦ -m - j) (inclusion (by simp) B)
      (expansionRightInverseTerms e he))
    {μ : ℝ} (Ψ : ParameterSymbol n Λ V U μ) (N : ℕ) :
    ∃ d : ParameterSymbol n Λ W U (μ + (-m - N)),
      Ψ.comp B = Ψ.comp (expansionRightParametrix e he N) +
        inclusion (by linarith [N.cast_nonneg (α := ℝ)]) d ∧
      ∀ p, Ψ.coefficient p = 0 → d.coefficient p = 0 := by
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 hB N
  refine ⟨Ψ.comp r, coefficient_injective (funext fun p ↦ ?_), fun p hp ↦ by simp [hp]⟩
  have hp := congrFun hr p
  simp only [coefficient_inclusion, Pi.sub_apply, Finset.sum_apply] at hp
  simp [← hp, ContinuousLinearMap.comp_sub, Finset.sum_apply]

end Expansion

end ParameterSymbol

end TauCeti
