/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Rational algebraic pole clearing at an algebraic singularity

This file is a standalone treatment of rational algebraic pole clearing for Layer 0.6 of
`ConformalMappingPartII`.  It closes the polynomial algebraic-image hypothesis and extends
algebraic clearing from polynomials to rational functions over the algebraic numbers.  It is
parallel to (and independent of) the polynomial clearing file for 0.6a.

* `isAlgebraic_aeval_of_isAlgebraic`: if `α` is algebraic over `ℚ` and `P : ℚ[X]`, then
  `P(α)` is algebraic over `ℚ`.
* `algebraicClosure ℚ ℂ` is the field of algebraic numbers inside `ℂ`;
  `RatFunc (algebraicClosure ℚ ℂ)` models `\overline{ℚ}(x)`.  For a rational function `p`
  regular at `α` (its denominator does not vanish at `α`), `p(α)` is algebraic over `ℚ`, and
  `p(z) - p(α)` has order at least `1` at `α` (a constant `p` gives the zero difference, of
  order `⊤`).
* Consequently `q = (minpoly ℚ (p(α)))^K ∈ ℚ[t]` is nonzero and `q(p(z))` has order at least
  `K` at `α`; a finite simultaneous version takes the product over the finite set of points.
  The constant-`p` case is degenerate (`q(p(z))` is identically zero, of order `⊤`); no
  nonconstancy hypothesis is added, so the README nonconstant case is included and the
  statements remain true in the degenerate case.  The local private root-order lemma is the
  only overlap with the parallel 0.6a file, which is not imported.

## Main results

* `TauCeti.isAlgebraic_aeval_of_isAlgebraic`
* `TauCeti.isAlgebraic_ratFunc_eval`
* `TauCeti.one_le_meromorphicOrderAt_ratFunc_sub`
* `TauCeti.exists_minpoly_poleClearing_ratFunc`
* `TauCeti.exists_minpoly_poleClearing_ratFunc_finset`

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), p. 636, Corollary 2.0.5.
-/

public noncomputable section

open Complex Filter Polynomial Set Topology
open scoped Topology

namespace TauCeti

/-- An analytic function vanishing at `α` has meromorphic order at least `1` at `α`. -/
private theorem one_le_meromorphicOrderAt_of_root {f : ℂ → ℂ} {α : ℂ}
    (hf : AnalyticAt ℂ f α) (hroot : f α = 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt f α := by
  have hpos : 0 < meromorphicOrderAt f α :=
    (hf.meromorphicOrderAt_pos_iff_eq_zero).mpr hroot
  cases hord : meromorphicOrderAt f α with
  | top => simp
  | coe z =>
      have hz : 0 < z := by simpa [hord] using hpos
      exact_mod_cast (by omega : (1 : ℤ) ≤ z)

/-- **Algebraic image of an algebraic number.**  If `α` is algebraic over `ℚ` and `P` has
rational coefficients, then `P(α)` is algebraic over `ℚ`. -/
theorem isAlgebraic_aeval_of_isAlgebraic {P : ℚ[X]} {α : ℂ} (hα : IsAlgebraic ℚ α) :
    IsAlgebraic ℚ (Polynomial.aeval α P) :=
  not_transcendental_iff.mp fun h => (transcendental_aeval_iff.mp h).1 hα

/-- `RatFunc.eval` is natural under the inclusion `algebraicClosure ℚ ℂ → ℂ` (no regularity
hypothesis is needed because `RatFunc.eval` is totalized). -/
theorem ratFuncEval_algebraMap_eq (p : RatFunc (algebraicClosure ℚ ℂ))
    (α : algebraicClosure ℚ ℂ) :
    algebraMap (algebraicClosure ℚ ℂ) ℂ
        (RatFunc.eval (RingHom.id (algebraicClosure ℚ ℂ)) α p) =
      RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) (α : ℂ) p := by
  have hα : (α : ℂ) = algebraMap (algebraicClosure ℚ ℂ) ℂ α := rfl
  simp only [RatFunc.eval]
  rw [map_div₀, Polynomial.eval₂_id, Polynomial.eval₂_id, hα,
    Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply]

/-- A rational function over the algebraic numbers is analytic at a point where its denominator
does not vanish. -/
theorem analyticAt_ratFunc_eval (p : RatFunc (algebraicClosure ℚ ℂ)) {α : ℂ}
    (hreg : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) α ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p) α := by
  have hnum : AnalyticAt ℂ (fun z : ℂ =>
      (RatFunc.num p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) z) α :=
    analyticAt_id.aeval_polynomial (RatFunc.num p)
  have hden : AnalyticAt ℂ (fun z : ℂ =>
      (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) z) α :=
    analyticAt_id.aeval_polynomial (RatFunc.denom p)
  exact hnum.div hden hreg

/-- For a rational function `p` over the algebraic numbers regular at `α`, the value `p(α)` is
algebraic over `ℚ`. -/
theorem isAlgebraic_ratFunc_eval {p : RatFunc (algebraicClosure ℚ ℂ)} {α : ℂ}
    (hα : IsAlgebraic ℚ α) :
    IsAlgebraic ℚ (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p) := by
  let αK : algebraicClosure ℚ ℂ := ⟨α, mem_algebraicClosure_iff.mpr hα⟩
  have hαK : (αK : ℂ) = α := rfl
  let qK : algebraicClosure ℚ ℂ :=
    RatFunc.eval (RingHom.id (algebraicClosure ℚ ℂ)) αK p
  have hqK : IsAlgebraic ℚ (qK : ℂ) :=
    mem_algebraicClosure_iff.mp qK.property
  have heval : (qK : ℂ) = RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p := by
    -- `change` exposes the coerced `qK` as an `algebraMap` image.
    change algebraMap (algebraicClosure ℚ ℂ) ℂ
        (RatFunc.eval (RingHom.id (algebraicClosure ℚ ℂ)) αK p) = _
    rw [ratFuncEval_algebraMap_eq p αK, hαK]
  rwa [← heval]

/-- **Local order of a rational difference.**  If `p` is a rational function over the algebraic
numbers and its denominator does not vanish at `α`, then `p(z) - p(α)` has meromorphic order at
least `1` at `α`.  (Constant `p` gives the zero difference of order `⊤`; the README nonconstant
case is included.) -/
theorem one_le_meromorphicOrderAt_ratFunc_sub {p : RatFunc (algebraicClosure ℚ ℂ)} {α : ℂ}
    (hreg : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) α ≠ 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z : ℂ => RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p -
        RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p) α := by
  have hp : AnalyticAt ℂ (fun z : ℂ =>
      RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p) α :=
    analyticAt_ratFunc_eval (p := p) hreg
  exact one_le_meromorphicOrderAt_of_root
    (hp.sub (analyticAt_const (v := RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p)))
    (sub_self _)

/-- The composition `minpoly ℚ (p α) (p z)` is analytic at `α` when `p` is regular there. -/
private theorem analyticAt_minpoly_ratFunc {p : RatFunc (algebraicClosure ℚ ℂ)} {α : ℂ}
    (hreg : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) α ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ =>
      Polynomial.aeval (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p)
        (minpoly ℚ (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p))) α :=
  (analyticAt_ratFunc_eval (p := p) hreg).aeval_polynomial
    (minpoly ℚ (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p))

/-- The minimal polynomial of `p(α)` evaluated at `p(z)` has order at least `1` at `α` for a
rational `p` regular at `α` (constant `p` gives the zero function, of order `⊤`). -/
theorem one_le_meromorphicOrderAt_minpoly_ratFunc {p : RatFunc (algebraicClosure ℚ ℂ)} {α : ℂ}
    (hreg : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) α ≠ 0) :
    (1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z : ℂ => Polynomial.aeval (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p)
        (minpoly ℚ (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) α p))) α :=
  one_le_meromorphicOrderAt_of_root (analyticAt_minpoly_ratFunc (p := p) (α := α) hreg)
    (by simp)

/-- If `1 ≤ x` in `WithTop ℤ`, then `K ≤ K * x`. -/
private theorem nat_cast_le_mul_of_one_le_withTop {K : ℕ} {x : WithTop ℤ}
    (hx : (1 : WithTop ℤ) ≤ x) :
    (K : WithTop ℤ) ≤ (K : WithTop ℤ) * x := by
  cases x with
  | top =>
      by_cases hK : K = 0
      · rw [hK]
        simp
      · simp [hK]
  | coe z =>
      have hz : (1 : ℤ) ≤ z := by simpa using hx
      have hKz : (K : ℤ) ≤ (K : ℤ) * z := by
        nlinarith [Int.natCast_nonneg K]
      exact_mod_cast hKz

/-- **Rational algebraic pole clearing.**  For a rational function `p` over `algebraicClosure ℚ ℂ`
regular at `α` and algebraic `α`, `q = (minpoly ℚ (p α))^K ∈ ℚ[t]` is nonzero and `q(p(z))`
has meromorphic order at least `K` at `α`.  Constant `p` gives `q(p(z)) = 0` (order `⊤`); no
nonconstancy hypothesis is added, so the README nonconstant case is included. -/
theorem exists_minpoly_poleClearing_ratFunc {p : RatFunc (algebraicClosure ℚ ℂ)} {α : ℂ}
    (hα : IsAlgebraic ℚ α)
    (hreg : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) α ≠ 0)
    (K : ℕ) :
    ∃ q : ℚ[X], q ≠ 0 ∧
      (K : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z : ℂ => Polynomial.aeval
          (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p) q) α := by
  let K' := algebraicClosure ℚ ℂ
  let pfun : ℂ → ℂ := fun z => RatFunc.eval (algebraMap K' ℂ) z p
  let pα : ℂ := pfun α
  have hpa : IsAlgebraic ℚ pα := isAlgebraic_ratFunc_eval (p := p) hα
  let q : ℚ[X] := (minpoly ℚ pα) ^ K
  have hq0 : q ≠ 0 :=
    pow_ne_zero K (minpoly.ne_zero (isAlgebraic_iff_isIntegral.mp hpa))
  refine ⟨q, hq0, ?_⟩
  have hana : AnalyticAt ℂ (fun z : ℂ =>
      Polynomial.aeval (pfun z) (minpoly ℚ pα)) α := by
    simpa [pfun, pα] using analyticAt_minpoly_ratFunc (p := p) (α := α) hreg
  have hmin : (1 : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z : ℂ => Polynomial.aeval (pfun z) (minpoly ℚ pα)) α := by
    simpa [pfun, pα] using one_le_meromorphicOrderAt_minpoly_ratFunc (p := p) (α := α) hreg
  -- `change` exposes `pfun` and unfolds `q` so `map_pow` and the pointwise power order apply.
  change (K : WithTop ℤ) ≤ meromorphicOrderAt
    (fun z : ℂ => Polynomial.aeval (pfun z) ((minpoly ℚ pα) ^ K)) α
  simp only [map_pow]
  rw [fun_meromorphicOrderAt_pow (f := fun z : ℂ =>
    Polynomial.aeval (pfun z) (minpoly ℚ pα)) hana.meromorphicAt]
  exact nat_cast_le_mul_of_one_le_withTop hmin

/-- Pointwise lower bound for one factor of the finite product and nonnegative bounds for the
other analytic factors. -/
private theorem minpoly_ratFunc_prod_order_ge {ι : Type*} (s : Finset ι) {α : ι → ℂ}
    {p : RatFunc (algebraicClosure ℚ ℂ)} (K : ι → ℕ) {j : ι} (hj : j ∈ s)
    (hregj : (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (α j) ≠ 0) :
    (K j : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => Polynomial.aeval
        (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p)
        (∏ i ∈ s, (minpoly ℚ (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) (α i) p)) ^ K i))
        (α j) := by
  classical
  let K' := algebraicClosure ℚ ℂ
  let pfun : ℂ → ℂ := fun z => RatFunc.eval (algebraMap K' ℂ) z p
  let m : ι → ℚ[X] := fun i => minpoly ℚ (pfun (α i))
  let g : ι → ℂ → ℂ := fun i z => Polynomial.aeval (pfun z) (m i)
  have hpj : AnalyticAt ℂ pfun (α j) := analyticAt_ratFunc_eval (p := p) (hregj)
  have hg_ana (i : ι) : AnalyticAt ℂ (g i) (α j) := hpj.aeval_polynomial (m i)
  simp only [map_prod, map_pow]
  -- `change` folds the pointwise product into `g` so Mathlib's pointwise order lemmas apply.
  change (K j : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ => ∏ i ∈ s, (g i z) ^ K i) (α j)
  rw [meromorphicOrderAt_fun_prod (f := fun i z => (g i z) ^ K i)
    (fun i _ => ((hg_ana i).pow (K i)).meromorphicAt)]
  have hjord : (K j : WithTop ℤ) ≤ meromorphicOrderAt (fun z => (g j z) ^ K j) (α j) := by
    rw [fun_meromorphicOrderAt_pow (f := g j) (hg_ana j).meromorphicAt]
    exact nat_cast_le_mul_of_one_le_withTop
      (by simpa [g, m, pfun, K'] using
        (one_le_meromorphicOrderAt_minpoly_ratFunc (p := p) (α := α j) (hregj)))
  exact hjord.trans (Finset.single_le_sum
    (fun i _ => ((hg_ana i).pow (K i)).meromorphicOrderAt_nonneg) hj)

/-- **Finite simultaneous rational pole clearing.**  For a finite set `s` of algebraic points at
which the same rational function `p` is regular, the product
`q = ∏ i∈s, (minpoly ℚ (p (α i)))^{K i}` is nonzero and `q(p(z))` has order at least `K j` at
every `α j`, `j ∈ s`.  At `α j` all factors other than the `j`-th are analytic, so no Galois
saturation or zero-interaction assumption is needed.  Constant `p` is the degenerate
`q(p(z)) = 0` case; the README nonconstant case is included. -/
theorem exists_minpoly_poleClearing_ratFunc_finset {ι : Type*} (s : Finset ι) {α : ι → ℂ}
    {p : RatFunc (algebraicClosure ℚ ℂ)}
    (hα : ∀ i ∈ s, IsAlgebraic ℚ (α i))
    (hreg : ∀ i ∈ s,
      (RatFunc.denom p).eval₂ (algebraMap (algebraicClosure ℚ ℂ) ℂ) (α i) ≠ 0)
    (K : ι → ℕ) :
    ∃ q : ℚ[X], q ≠ 0 ∧ ∀ j ∈ s,
      (K j : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z : ℂ => Polynomial.aeval
          (RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) z p) q) (α j) := by
  classical
  let K' := algebraicClosure ℚ ℂ
  let pfun : ℂ → ℂ := fun z => RatFunc.eval (algebraMap K' ℂ) z p
  let m : ι → ℚ[X] := fun i => minpoly ℚ (pfun (α i))
  let q : ℚ[X] := ∏ i ∈ s, (m i) ^ K i
  have hq0 : q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    exact pow_ne_zero (K i) (minpoly.ne_zero
      (isAlgebraic_iff_isIntegral.mp (isAlgebraic_ratFunc_eval (p := p) (hα i hi))))
  refine ⟨q, hq0, ?_⟩
  intro j hj
  have h := minpoly_ratFunc_prod_order_ge (s := s) (α := α) (p := p) K hj (hreg j hj)
  simpa [q, m, pfun, K'] using h

end TauCeti
