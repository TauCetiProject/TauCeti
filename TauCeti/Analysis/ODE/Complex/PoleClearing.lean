/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Order
public import TauCeti.Analysis.ODE.Complex.MeromorphicBasis
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Algebraic pole clearing at an algebraic singularity

This file develops Layer 0.6 of `ConformalMappingPartII` at the level of a single algebraic
singular point, and its finite simultaneous version.

Let `P : ℚ[X]` be a nonconstant polynomial and let `α : ℂ` be algebraic, so that `P(α)` is
algebraic over `ℚ`.  If `K` is a pole bound for the local solutions at `α` (for instance the
maximum actual pole order `maxPoleOrder f α` of a meromorphic basis; see `MeromorphicBasis`), then
`q = (minpoly ℚ (P(α)))^K ∈ ℚ[X]` is nonzero and `q(P(x))` vanishes at `α` to order at least
`K`; hence `q(P(x))` times every local solution is holomorphic at `α` (its meromorphic order is
nonnegative).  This is the algebraic/`minpoly` form of the "rational polynomial" clearing in
README 0.6; using `minpoly` automatically includes the finite conjugate closure.  The finite
simultaneous version takes the product of the powers of the minimal polynomials of the finitely
many algebraic images `P(αᵢ)`.

The basis corollary below takes `K` to be the maximum of the actual basis pole orders
`meromorphicPoleOrderAt (f j) α` and exposes the resulting polynomial
`q = (minpoly ℚ (P(α)))^K` explicitly in its conclusion.

The constant-`P` case is degenerate: for `K > 0`, `q(P(z))` is identically zero (the order is
`⊤`), while for `K = 0` one has `q = 1` and `q(P(z))` has order `0`.  The clearing existence
statements below therefore assume `P.natDegree ≠ 0`; `minpoly_pow_order_ge` keeps the general
order statement for arbitrary `P` and both values of `K`.  The hypothesis `IsAlgebraic ℚ (P(α))`
is kept explicit in 0.6a; for polynomial `P` over `ℚ` it follows from `IsAlgebraic ℚ α`, while
the general rational `p ∈ \overline{ℚ}(x)` case is 0.6b.

## Main results

* `TauCeti.one_le_meromorphicOrderAt_polynomial_sub_const`: a polynomial with a root at `α`
  has order at least `1` at `α` (via `AnalyticAt.meromorphicOrderAt_pos_iff_eq_zero`).
* `TauCeti.exists_minpoly_poleClearing`: for nonconstant `P : ℚ[X]`, `P(α)` algebraic and any
  `K : ℕ`, `q = (minpoly ℚ (P(α)))^K` is nonzero and `q(P(x))` has order at least `K` at `α`.
* `TauCeti.exists_minpoly_poleClearing_finset`: finite simultaneous clearing by the product of
  the powers of the minimal polynomials `minpoly ℚ (P(αᵢ))`.
* `TauCeti.meromorphicPoleOrderAt`, `TauCeti.maxPoleOrder`: the pole order of a function at a
  point (the negative part of `meromorphicOrderAt`) and the maximum pole order of a finite
  family.
* `TauCeti.exists_poleClearing_of_meromorphicBasis`: the basis corollary, with `K` the maximum
  actual basis pole order and `q = (minpoly ℚ (P(α)))^K` specified in the conclusion, using
  main `MeromorphicBasis`.

## Remaining / scope

The full `\overline{ℚ}(x)` coefficient/rational-function evaluation (with `RatFunc.eval`
and regularity of `p` at `α`) and the derivation of `IsAlgebraic ℚ (p α)` from
`IsAlgebraic ℚ α` are 0.6b; see `REPORT.md`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), p. 636, Corollary 2.0.5.
-/

public noncomputable section

open Complex Filter Polynomial Set Topology
open scoped Topology

namespace TauCeti

/-- A helper: a positive meromorphic order on `WithTop ℤ` is at least `1`. -/
private lemma one_le_of_pos_meromorphicOrderAt {f : ℂ → ℂ} {α : ℂ}
    (h : 0 < meromorphicOrderAt f α) : (1 : WithTop ℤ) ≤ meromorphicOrderAt f α := by
  cases hord : meromorphicOrderAt f α with
  | top => simp
  | coe z =>
      rw [hord] at h
      have hz : (0 : ℤ) < z := by exact_mod_cast h
      exact_mod_cast (by omega : (1 : ℤ) ≤ z)

/-- A polynomial with a root at `α` defines a function of meromorphic order at least `1` at
`α`. -/
theorem one_le_meromorphicOrderAt_polynomial_sub_const {R : ℂ[X]} {α : ℂ}
    (hroot : R.eval α = 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ => R.eval z) α := by
  have hana : AnalyticAt ℂ (fun z : ℂ => R.eval z) α :=
    (Polynomial.differentiable R).analyticAt α
  exact one_le_of_pos_meromorphicOrderAt
    (hana.meromorphicOrderAt_pos_iff_eq_zero.2 hroot)

/-- For `P : ℚ[X]`, the function `P(z) - P(α)` has order at least `1` at `α` (for constant
`P` this is the zero function, of order `⊤`). -/
theorem one_le_meromorphicOrderAt_aeval_sub {P : ℚ[X]} {α : ℂ} :
    (1 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => Polynomial.aeval z P - Polynomial.aeval α P) α := by
  have hana : AnalyticAt ℂ (fun z : ℂ => Polynomial.aeval z P - Polynomial.aeval α P) α := by
    have hfun : (fun z : ℂ => Polynomial.aeval z P - Polynomial.aeval α P) =
        fun z => (P.map (algebraMap ℚ ℂ)).eval z - Polynomial.aeval α P := by
      funext z
      simp [Polynomial.eval_map, Polynomial.aeval_def]
    rw [hfun]
    exact ((Polynomial.differentiable _).sub_const _).analyticAt α
  have hzero : (fun z : ℂ => Polynomial.aeval z P - Polynomial.aeval α P) α = 0 := sub_self _
  exact one_le_of_pos_meromorphicOrderAt
    (hana.meromorphicOrderAt_pos_iff_eq_zero.2 hzero)

/-- The minimal polynomial of `P(α)` evaluated at `P(z)` has order at least `1` at `α`. -/
theorem one_le_meromorphicOrderAt_minpoly_aeval {P : ℚ[X]} {α : ℂ} :
    (1 : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ =>
        Polynomial.aeval (Polynomial.aeval z P) (minpoly ℚ (Polynomial.aeval α P))) α := by
  have hana : AnalyticAt ℂ (fun z : ℂ =>
      Polynomial.aeval (Polynomial.aeval z P) (minpoly ℚ (Polynomial.aeval α P))) α := by
    have hfun : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P)
          (minpoly ℚ (Polynomial.aeval α P))) =
        fun z => ((minpoly ℚ (Polynomial.aeval α P)).map (algebraMap ℚ ℂ)).eval
          ((P.map (algebraMap ℚ ℂ)).eval z) := by
      funext z
      simp [Polynomial.eval_map, Polynomial.aeval_def]
    rw [hfun]
    exact ((Polynomial.differentiable _).comp (Polynomial.differentiable _)).analyticAt α
  have hzero : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P)
        (minpoly ℚ (Polynomial.aeval α P))) α = 0 := by
    simp
  exact one_le_of_pos_meromorphicOrderAt
    (hana.meromorphicOrderAt_pos_iff_eq_zero.2 hzero)

/-- **Single-point algebraic pole clearing (order form).** For `P : ℚ[X]` and any `K : ℕ`,
`q = (minpoly ℚ (P(α)))^K` has `q(P(z))` of order at least `K` at `α`.  For constant `P` and
`K > 0` the function `q(P(z))` is identically zero (order `⊤`); for `K = 0` one has `q = 1` and
order `0`. -/
theorem minpoly_pow_order_ge {P : ℚ[X]} {α : ℂ} (K : ℕ) :
    (K : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P)
        ((minpoly ℚ (Polynomial.aeval α P)) ^ K)) α := by
  let m : ℚ[X] := minpoly ℚ (Polynomial.aeval α P)
  have hfun : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) (m ^ K)) =
      fun z => (Polynomial.aeval (Polynomial.aeval z P) m) ^ K := by
    funext z
    simp
  rw [hfun]
  -- `change` is needed to expose the pointwise power as a Pi power.
  change (K : WithTop ℤ) ≤ meromorphicOrderAt
    ((fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) m) ^ K) α
  have hm : MeromorphicAt (fun z : ℂ =>
      Polynomial.aeval (Polynomial.aeval z P) m) α := by
    have hfunm : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) m) =
        fun z => (m.map (algebraMap ℚ ℂ)).eval ((P.map (algebraMap ℚ ℂ)).eval z) := by
      funext z
      simp [Polynomial.eval_map, Polynomial.aeval_def]
    rw [hfunm]
    exact ((Polynomial.differentiable _).comp
      (Polynomial.differentiable _)).analyticAt α |>.meromorphicAt
  rw [meromorphicOrderAt_pow hm]
  have h1 := one_le_meromorphicOrderAt_minpoly_aeval (P := P) (α := α)
  cases hord : meromorphicOrderAt (fun z : ℂ =>
      Polynomial.aeval (Polynomial.aeval z P) m) α with
  | top =>
      by_cases hK : K = 0
      · subst K
        simp
      · simp [hK]
  | coe z =>
      have hz : (1 : ℤ) ≤ z := by
        simpa [m, hord] using h1
      have hK : (K : ℤ) ≤ (K : ℤ) * z := by
        nlinarith [Int.natCast_nonneg K]
      exact_mod_cast hK

/-- **Single-point algebraic pole clearing.**  For nonconstant `P : ℚ[X]`, `P(α)` algebraic
and any `K : ℕ`, `q = (minpoly ℚ (P(α)))^K` is nonzero and `q(P(z))` has meromorphic order at
least `K` at `α`.  (The constant-`P` case is degenerate; see `minpoly_pow_order_ge`.) -/
theorem exists_minpoly_poleClearing {P : ℚ[X]} {α : ℂ}
    (hP : P.natDegree ≠ 0)
    (hpa : IsAlgebraic ℚ (Polynomial.aeval α P)) (K : ℕ) :
    ∃ q : ℚ[X], q ≠ 0 ∧
      (K : WithTop ℤ) ≤
        meromorphicOrderAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) α := by
  have _ : P ≠ 0 := by
    intro h
    subst h
    simp at hP
  exact ⟨(minpoly ℚ (Polynomial.aeval α P)) ^ K,
    pow_ne_zero K (minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hpa)),
    minpoly_pow_order_ge K⟩

/-- The pole order of `f` at `α`: the negative part of the meromorphic order
`meromorphicOrderAt`.  A function with nonnegative order (in particular one vanishing near `α`,
whose order is `⊤`) has pole order `0`. -/
noncomputable def meromorphicPoleOrderAt (f : ℂ → ℂ) (α : ℂ) : ℕ :=
  match meromorphicOrderAt f α with
  | ⊤ => 0
  | (z : ℤ) => (-z).toNat

/-- The maximum pole order of a finite family of functions at `α`. -/
noncomputable def maxPoleOrder {n : ℕ} (f : Fin n → ℂ → ℂ) (α : ℂ) : ℕ :=
  Finset.univ.sup fun j => meromorphicPoleOrderAt (f j) α

/-- The pole order bounds the meromorphic order from below: `-poleOrder ≤ order`. -/
theorem neg_meromorphicPoleOrderAt_le (f : ℂ → ℂ) (α : ℂ) :
    (-(meromorphicPoleOrderAt f α : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f α := by
  cases h : meromorphicOrderAt f α with
  | top => simp [meromorphicPoleOrderAt, h]
  | coe z =>
      rw [meromorphicPoleOrderAt, h]
      have hle : -z ≤ ((-z).toNat : ℤ) := Int.self_le_toNat (-z)
      exact_mod_cast (by omega : -(↑((-z).toNat) : ℤ) ≤ z)

/-- The maximum pole order bounds the meromorphic order of each member from below: for every
`j`, `-maxPoleOrder f α ≤ meromorphicOrderAt (f j) α`. -/
private theorem neg_maxPoleOrder_le {n : ℕ} {f : Fin n → ℂ → ℂ} {α : ℂ} (j : Fin n) :
    (-(maxPoleOrder f α : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f j) α := by
  have hsup : meromorphicPoleOrderAt (f j) α ≤ maxPoleOrder f α :=
    Finset.le_sup (s := Finset.univ) (f := fun i => meromorphicPoleOrderAt (f i) α)
      (Finset.mem_univ j)
  have hle : (meromorphicPoleOrderAt (f j) α : ℤ) ≤ (maxPoleOrder f α : ℤ) := by
    exact_mod_cast hsup
  have hneg : (-(maxPoleOrder f α : ℤ) : WithTop ℤ) ≤
      (-(meromorphicPoleOrderAt (f j) α : ℤ) : WithTop ℤ) := by
    exact_mod_cast (neg_le_neg hle)
  exact hneg.trans (neg_meromorphicPoleOrderAt_le (f j) α)


/-- A power of a function analytic at `α` has nonnegative meromorphic order at `α`. -/
private theorem meromorphicOrderAt_pow_nonneg_of_analyticAt {f : ℂ → ℂ} {α : ℂ}
    (hf : AnalyticAt ℂ f α) (K : ℕ) :
    0 ≤ meromorphicOrderAt (fun z : ℂ => f z ^ K) α := by
  have hf' : MeromorphicAt f α := hf.meromorphicAt
  have hfun : (fun z : ℂ => f z ^ K) = f ^ K := by
    funext z
    simp [Pi.pow_apply]
  rw [hfun, meromorphicOrderAt_pow hf']
  have h0 : 0 ≤ meromorphicOrderAt f α := hf.meromorphicOrderAt_nonneg
  cases hord : meromorphicOrderAt f α with
  | top =>
      by_cases hK : K = 0
      · rw [hK]
        simp
      · simp [hK]
  | coe z =>
      have hz : (0 : ℤ) ≤ z := by simpa [hord] using h0
      exact_mod_cast (mul_nonneg (Nat.cast_nonneg K) hz)

/-- A sum of order lower bounds: one distinguished factor has order at least `K j`, all others
have nonnegative order. -/
private theorem le_sum_meromorphicOrderAt_pow {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {α : ℂ} {K : ι → ℕ} {j : ι} (hj : j ∈ s)
    (hjord : (K j : WithTop ℤ) ≤ meromorphicOrderAt (fun z => (f j z) ^ K j) α)
    (hother : ∀ i ∈ s, i ≠ j → 0 ≤ meromorphicOrderAt (fun z => (f i z) ^ K i) α) :
    (K j : WithTop ℤ) ≤ ∑ i ∈ s, meromorphicOrderAt (fun z => (f i z) ^ K i) α := by
  classical
  rw [← Finset.sum_erase_add _ _ hj]
  have hrest : 0 ≤ ∑ i ∈ s.erase j,
      meromorphicOrderAt (fun z => (f i z) ^ K i) α :=
    Finset.sum_nonneg fun i hi =>
      hother i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have h1 : (K j : WithTop ℤ) ≤ ∑ i ∈ s.erase j,
      meromorphicOrderAt (fun z => (f i z) ^ K i) α + (K j : WithTop ℤ) :=
    le_add_of_nonneg_left hrest
  have h2 : ∑ i ∈ s.erase j, meromorphicOrderAt (fun z => (f i z) ^ K i) α +
      (K j : WithTop ℤ) ≤ ∑ i ∈ s.erase j,
        meromorphicOrderAt (fun z => (f i z) ^ K i) α +
          meromorphicOrderAt (fun z => (f j z) ^ K j) α :=
    add_le_add_right hjord _
  exact le_trans h1 h2

/-- Pointwise lower bound for one factor of the finite product and a nonnegative bound for
the other analytic factors, combined into a sum-of-orders bound. -/
private theorem minpoly_aeval_prod_order_ge {ι : Type*} (s : Finset ι) {α : ι → ℂ} {P : ℚ[X]}
    (K : ι → ℕ) {j : ι} (hj : j ∈ s) :
    (K j : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P)
        (∏ i ∈ s, (minpoly ℚ (Polynomial.aeval (α i) P)) ^ K i)) (α j) := by
  classical
  let m : ι → ℚ[X] := fun i => minpoly ℚ (Polynomial.aeval (α i) P)
  let g : ι → ℂ → ℂ := fun i z => Polynomial.aeval (Polynomial.aeval z P) (m i)
  have hg_ana (i : ι) : AnalyticAt ℂ (g i) (α j) := by
    have hfun : g i = fun z => ((m i).map (algebraMap ℚ ℂ)).eval
        ((P.map (algebraMap ℚ ℂ)).eval z) := by
      funext z
      simp [g, m, Polynomial.eval_map, Polynomial.aeval_def]
    rw [hfun]
    exact ((Polynomial.differentiable _).comp (Polynomial.differentiable _)).analyticAt (α j)
  have hqfun : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P)
        (∏ i ∈ s, (minpoly ℚ (Polynomial.aeval (α i) P)) ^ K i)) =
      fun z => ∏ i ∈ s, (g i z) ^ K i := by
    funext z
    simp only [m, g, map_prod, map_pow]
  rw [hqfun]
  have hqprod : (fun z : ℂ => ∏ i ∈ s, (g i z) ^ K i) =
      ∏ i ∈ s, fun z => (g i z) ^ K i := by
    funext z
    simp [Finset.prod_apply]
  rw [hqprod]
  have hord := meromorphicOrderAt_prod (x := α j) (s := s)
    (f := fun i z => (g i z) ^ K i)
    (fun i _ => (hg_ana i).meromorphicAt.pow (K i))
  rw [hord]
  have hjord : (K j : WithTop ℤ) ≤ meromorphicOrderAt (fun z => (g j z) ^ K j) (α j) := by
    have h := minpoly_pow_order_ge (P := P) (α := α j) (K j)
    simpa [g, m, Pi.pow_apply] using h
  have hother : ∀ i ∈ s, i ≠ j →
      0 ≤ meromorphicOrderAt (fun z => (g i z) ^ K i) (α j) :=
    fun i _ _ => meromorphicOrderAt_pow_nonneg_of_analyticAt (hg_ana i) (K i)
  exact le_sum_meromorphicOrderAt_pow s hj hjord hother

/-- **Finite simultaneous algebraic pole clearing.**  For nonconstant `P : ℚ[X]`, a finite
family of algebraic images `P(αᵢ)` and pole bounds `Kᵢ`, the product
`q = ∏ᵢ (minpoly ℚ (P(αᵢ)))^{Kᵢ}` is nonzero and `q(P(z))` has order at least `Kⱼ` at each
`αⱼ`.  No Galois saturation is needed: at `αⱼ` all other factors are analytic. -/
theorem exists_minpoly_poleClearing_finset {ι : Type*} (s : Finset ι) {α : ι → ℂ} {P : ℚ[X]}
    (hP : P.natDegree ≠ 0)
    (hpa : ∀ i ∈ s, IsAlgebraic ℚ (Polynomial.aeval (α i) P)) (K : ι → ℕ) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∀ j ∈ s,
      (K j : WithTop ℤ) ≤
        meromorphicOrderAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) (α j) := by
  classical
  have _ : P ≠ 0 := by
    intro h
    subst h
    simp at hP
  let m : ι → ℚ[X] := fun i => minpoly ℚ (Polynomial.aeval (α i) P)
  let q : ℚ[X] := ∏ i ∈ s, (m i) ^ K i
  have hq0 : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    exact pow_ne_zero (K i) (minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp (hpa i hi)))
  refine ⟨q, hq0, ?_⟩
  intro j hj
  have h := minpoly_aeval_prod_order_ge (s := s) (α := α) (P := P) K hj
  simpa [q, m] using h

/-- Order lower bound for a linear combination of meromorphic functions with order at least
`-K`. -/
private theorem neg_le_meromorphicOrderAt_combination {n : ℕ} {α : ℂ} {f : Fin n → ℂ → ℂ}
    {c : Fin n → ℂ} {K : ℕ} (hf : ∀ j, MeromorphicAt (f j) α)
    (hf_lower : ∀ j, (-(K : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f j) α) :
    (-(K : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => ∑ j, c j * f j z) α := by
  classical
  have h := le_meromorphicOrderAt_sum (s := Finset.univ)
    (f := fun j z => c j * f j z) (z := α) (m := (-(K : ℤ) : WithTop ℤ))
    (fun j _ => (MeromorphicAt.const (c j) α).mul (hf j)) ?_
  · have hfun : (fun z : ℂ => ∑ j, c j * f j z) =
        (∑ j : Fin n, fun z : ℂ => c j * f j z) := by
      funext z
      simp [Finset.sum_apply]
    rw [hfun]
    exact h
  · intro j _
    by_cases hc0 : c j = 0
    · have hzero : (fun z : ℂ => c j * f j z) = fun _ : ℂ => 0 := by
        funext z
        simp [hc0]
      rw [hzero]
      simp [meromorphicOrderAt_const]
    · have hcf : (fun z : ℂ => c j * f j z) = (fun _ : ℂ => c j) * f j := rfl
      rw [hcf, meromorphicOrderAt_mul (MeromorphicAt.const (c j) α) (hf j)]
      have hconst : meromorphicOrderAt (fun _ : ℂ => c j) α = 0 := by
        rw [meromorphicOrderAt_const]
        simp [hc0]
      rw [hconst, zero_add]
      exact hf_lower j

/-- **Pole clearing for a meromorphic solution basis.**  Let `f₁, …, fₙ` be a meromorphic
solution basis of `∑ i, aᵢ y⁽ⁱ⁾ = 0` at `α` (as in `MeromorphicBasis`), with the coefficients not
all vanishing near `α`.  For nonconstant `P : ℚ[X]` with `P(α)` algebraic, let
`K = maxⱼ meromorphicPoleOrderAt (f j) α` be the maximum actual pole order of the basis and
`q = (minpoly ℚ (P(α)))^K`.  Then `q` is nonzero and for every punctured-analytic solution `g`,
`q(P(z)) * g(z)` has nonnegative meromorphic order at `α`, i.e. has a holomorphic extension
there.  The polynomial `q` is specified explicitly in the conclusion (with `K = 0` one gets
`q = 1`).  The span theorem `exists_eventuallyEq_sum_of_eventually_analyticAt` writes `g` as a
combination of the basis. -/
theorem exists_poleClearing_of_meromorphicBasis {n : ℕ} {α : ℂ}
    {a : Fin (n + 1) → ℂ → ℂ} {f : Fin n → ℂ → ℂ}
    (ha : ∀ᶠ z in 𝓝[≠] α, ∃ i : Fin (n + 1), a i z ≠ 0)
    (hf : ∀ j, MeromorphicAt (f j) α)
    (hli : ∀ c : Fin n → ℂ,
      (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0)
    (hsol : ∀ j, ∀ᶠ z in 𝓝[≠] α,
      ∑ i, a i z * iteratedDeriv i (f j) z = 0)
    {P : ℚ[X]} (hP : P.natDegree ≠ 0)
    (hpa : IsAlgebraic ℚ (Polynomial.aeval α P)) :
    ∃ q : ℚ[X], q = (minpoly ℚ (Polynomial.aeval α P)) ^ maxPoleOrder f α ∧ q ≠ 0 ∧
      ∀ g : ℂ → ℂ,
      (∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z) →
      (∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i g z = 0) →
        0 ≤ meromorphicOrderAt
          (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q * g z) α := by
  classical
  have _ : P ≠ 0 := by
    intro h
    subst h
    simp at hP
  let K : ℕ := maxPoleOrder f α
  let q : ℚ[X] := (minpoly ℚ (Polynomial.aeval α P)) ^ K
  have hq0 : q ≠ 0 :=
    pow_ne_zero K (minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hpa))
  refine ⟨q, rfl, hq0, ?_⟩
  intro g hg hgsol
  have hf_lower : ∀ j : Fin n, (-(K : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f j) α :=
    fun j => neg_maxPoleOrder_le (f := f) (α := α) j
  have hqord := minpoly_pow_order_ge (P := P) (α := α) K
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt ha
    (fun j => (hf j).eventually_analyticAt) hli hsol hg hgsol
  have hs_mero : MeromorphicAt (fun z : ℂ => ∑ j, c j * f j z) α := by
    have h := MeromorphicAt.sum (s := Finset.univ)
      (fun j _ => (MeromorphicAt.const (c j) α).mul (hf j))
    convert h using 1
    funext z
    simp [Finset.sum_apply]
  have hg_mero : MeromorphicAt g α := hs_mero.congr hc.symm
  have hg_order : (-(K : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g α := by
    rw [meromorphicOrderAt_congr hc]
    exact neg_le_meromorphicOrderAt_combination hf hf_lower
  have hq_mero : MeromorphicAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) α := by
    have hfun : (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) =
        fun z => (q.map (algebraMap ℚ ℂ)).eval ((P.map (algebraMap ℚ ℂ)).eval z) := by
      funext z
      simp [Polynomial.eval_map, Polynomial.aeval_def]
    rw [hfun]
    exact ((Polynomial.differentiable _).comp
      (Polynomial.differentiable _)).analyticAt α |>.meromorphicAt
  change 0 ≤ meromorphicOrderAt
    ((fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) * g) α
  rw [meromorphicOrderAt_mul hq_mero hg_mero]
  have hsum : ((K : WithTop ℤ) + (-(K : ℤ) : WithTop ℤ)) ≤
      meromorphicOrderAt (fun z : ℂ => Polynomial.aeval (Polynomial.aeval z P) q) α +
        meromorphicOrderAt g α := add_le_add hqord hg_order
  simpa using hsum

end TauCeti
