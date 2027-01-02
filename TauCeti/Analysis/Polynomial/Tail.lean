/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Polynomial.Path

/-!
# Polynomial functions on a half-line

`IsPolynomialOnTail T f` means that `f` agrees with a real polynomial on `[T, ∞)`.
The lemmas `congr` and `mono` transfer the formula to equal functions and later tails.
The property is closed under addition, subtraction, multiplication and finite sums.
If the entries of two matrix paths are polynomial on the tail, so are the entries of
their product. Traces and determinants of square matrix paths also preserve this property.

`eq_of_frequently_bounded` shows that a polynomial function on the tail is constant there
if its absolute value stays below a fixed bound at arbitrarily large arguments.
`IsPolynomialPath.eq_of_frequently_bounded` shows that a polynomial path with
arbitrarily late bounded returns is constant on all of ℝ.
A polynomial starting at one has absolute value at least one for all sufficiently large arguments.
-/

public section

open Matrix Set Filter Polynomial

namespace TauCeti.Polynomial

variable {ι κ σ : Type*} {T : ℝ}

/-- A polynomial formula valid from `T` onwards. -/
def IsPolynomialOnTail (T : ℝ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ t ≥ T, f t = p.eval t

/-- A scalar path is polynomial on the specified closed half-line. -/
theorem isPolynomialOnTail_iff {f : ℝ → ℝ} :
    IsPolynomialOnTail T f ↔ ∃ p : ℝ[X], ∀ t ≥ T, f t = p.eval t := Iff.rfl

/-- Each coordinate of a polynomial path is polynomial on every tail. -/
theorem IsPolynomialPath.isPolynomialOnTail {d : ℕ} {P : ℝ → ι → ℝ}
    (h : IsPolynomialPath d P) (T : ℝ) (i : ι) : IsPolynomialOnTail T (fun t ↦ P t i) := by
  obtain ⟨p, _, he⟩ := h.exists_polynomial i
  exact ⟨p, fun t _ ↦ (he t).symm⟩

/-- A polynomial path of matrix entries gives the entry hypotheses on any tail. -/
theorem IsPolynomialPath.isPolynomialOnTail_entry {d : ℕ} {M : ℝ → Matrix ι κ ℝ}
    (h : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (T : ℝ) (i : ι) (j : κ) :
    IsPolynomialOnTail T (fun t ↦ M t i j) :=
  h.isPolynomialOnTail T (i, j)

namespace IsPolynomialOnTail

variable {f g : ℝ → ℝ} (hf : IsPolynomialOnTail T f)

/-- A constant function is polynomial on every half-line. -/
theorem const (T c : ℝ) : IsPolynomialOnTail T (fun _ ↦ c) := ⟨C c, fun _ _ ↦ eval_C.symm⟩

/-- Evaluation of a polynomial gives a polynomial function on each tail. -/
theorem eval (p : ℝ[X]) : IsPolynomialOnTail T (fun t ↦ p.eval t) :=
  ⟨p, fun _ _ ↦ rfl⟩

include hf

/-- The formula on the tail depends only on the values there. -/
theorem congr (h : ∀ t ≥ T, f t = g t) : IsPolynomialOnTail T g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun t ht ↦ (h t ht).symm.trans (hp t ht)⟩

/-- A polynomial formula also holds on every later tail. -/
theorem mono {S : ℝ} (h : T ≤ S) : IsPolynomialOnTail S f := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun t ht ↦ hp t (h.trans ht)⟩

/-- The sum of two polynomial functions on a half-line is polynomial there. -/
theorem add (hg : IsPolynomialOnTail T g) : IsPolynomialOnTail T (fun t ↦ f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun t ht ↦ by simp only [hp t ht, hq t ht, eval_add]⟩

/-- Negation preserves polynomiality on a half-line. -/
theorem neg : IsPolynomialOnTail T (fun t ↦ -f t) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun t ht ↦ by simp only [hp t ht, eval_neg]⟩

/-- The difference of two polynomial functions on a half-line is polynomial there. -/
theorem sub (hg : IsPolynomialOnTail T g) : IsPolynomialOnTail T (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The product of two polynomial functions on a half-line is polynomial there. -/
theorem mul (hg : IsPolynomialOnTail T g) : IsPolynomialOnTail T (fun t ↦ f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun t ht ↦ by simp only [hp _ ht, hq _ ht, eval_mul]⟩

/-- An often bounded polynomial is constant on the whole half-line. -/
theorem eq_of_frequently_bounded {C : ℝ} (hb : ∃ᶠ t in atTop, |f t| ≤ C)
    (t : ℝ) (ht : T ≤ t) : f t = f T := by
  obtain ⟨p, hp⟩ := hf
  rw [hp _ ht, hp _ le_rfl]
  by_cases hd : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero hd, eval_C, eval_C]
  have hl := p.tendsto_norm_atTop (lt_of_not_ge hd) (z := id) tendsto_norm_atTop_atTop
  obtain ⟨s, hs, hs', hs''⟩ := (hb.and_eventually
    ((eventually_ge_atTop T).and (hl.eventually_gt_atTop C))).exists
  rw [hp _ hs'] at hs
  simp only [id_eq, Real.norm_eq_abs] at hs''
  exact (hs.not_gt hs'').elim

/-- A polynomial that starts at one eventually has absolute value at least one. -/
theorem eventually_abs_ge_one (h : f T = 1) : ∀ᶠ t in atTop, 1 ≤ |f t| := by
  by_contra! hb
  obtain ⟨t, ht, ht'⟩ := (hb.and_eventually (eventually_ge_atTop T)).exists
  have he := hf.eq_of_frequently_bounded (hb.mono fun _ hx ↦ hx.le) t ht'
  rw [he, h, abs_one] at ht
  exact lt_irrefl _ ht

omit hf

/-- A finite sum of polynomials on a common half-line is polynomial there. -/
theorem sum [Fintype ι] {f : ι → ℝ → ℝ} (h : ∀ i, IsPolynomialOnTail T (f i)) :
    IsPolynomialOnTail T (fun t ↦ ∑ i, f i t) := by
  choose p hp using h
  refine ⟨∑ i, p i, fun t ht ↦ ?_⟩
  simp only [hp _ t ht, eval_finsetSum]

/-- Matrix multiplication preserves polynomial entries on a common half-line. -/
theorem matrix_mul [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ σ ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j))
    (hB : ∀ i j, IsPolynomialOnTail T (fun t ↦ B t i j))
    (i : ι) (j : σ) : IsPolynomialOnTail T (fun t ↦ (A t * B t) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun k ↦ (hA i k).mul (hB k j)

/-- A matrix with polynomial entries on a half-line has polynomial determinant there. -/
theorem det [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j)) :
    IsPolynomialOnTail T (fun t ↦ (A t).det) := by
  choose p hp using hA
  let P := Matrix.of p
  refine ⟨P.det, fun t ht ↦ ?_⟩
  have he : (evalRingHom t).mapMatrix P = A t :=
    Matrix.ext fun i j ↦ (hp i j _ ht).symm
  exact ((evalRingHom t).map_det P |>.trans (congrArg Matrix.det he)).symm

/-- A matrix with polynomial entries on a half-line has polynomial trace there. -/
theorem trace [Fintype ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j)) :
    IsPolynomialOnTail T (fun t ↦ (A t).trace) :=
  sum fun i ↦ hA i i

end IsPolynomialOnTail

/-- Arbitrarily late bounded returns force all values of a polynomial path to agree. -/
theorem IsPolynomialPath.eq_of_frequently_bounded [Fintype ι] {d : ℕ} {Q : ℝ → ι → ℝ}
    (hQ : IsPolynomialPath d Q) {R : ℝ} (hb : ∃ᶠ t in atTop, ‖Q t‖ ≤ R)
    (s t : ℝ) : Q s = Q t := by
  funext i
  have hb' : ∃ᶠ x in atTop, |Q x i| ≤ R :=
    hb.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Q x) i).trans hx
  have he := (hQ.isPolynomialOnTail (min s t) i).eq_of_frequently_bounded hb'
  exact (he s (min_le_left _ _)).trans (he t (min_le_right _ _)).symm

end TauCeti.Polynomial
