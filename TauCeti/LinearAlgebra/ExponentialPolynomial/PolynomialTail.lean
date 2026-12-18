/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.CompactPowers

/-!
# Polynomial matrix paths on a half-line

Determinants of fixed matrix products and traces are polynomials on
the same half-line as the entries. A polynomial starting at one has
absolute value at least one for all sufficiently large arguments.
A nonconstant polynomial matrix path from the identity cannot have
relatively compact powers at every sufficiently large time.
-/

public section

open Matrix Set Filter Polynomial

namespace TauCeti.ExponentialPolynomial

variable {ι κ σ : Type*} {T : ℝ}

/-- A polynomial formula valid from `T` onwards. -/
def IsPolynomialOnTail (T : ℝ) (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ t ≥ T, f t = p.eval t

/-- A scalar path is polynomial on the specified closed half-line. -/
theorem isPolynomialOnTail_iff {f : ℝ → ℝ} :
    IsPolynomialOnTail T f ↔ ∃ p : ℝ[X], ∀ t ≥ T, f t = p.eval t := Iff.rfl

namespace IsPolynomialOnTail

variable {f g : ℝ → ℝ} (hf : IsPolynomialOnTail T f)

theorem const (T c : ℝ) : IsPolynomialOnTail T (fun _ ↦ c) := ⟨C c, fun _ _ ↦ eval_C.symm⟩

include hf

/-- A polynomial formula also holds on every later tail. -/
theorem mono {S : ℝ} (h : T ≤ S) : IsPolynomialOnTail S f := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun t ht ↦ hp t (h.trans ht)⟩

theorem add (hg : IsPolynomialOnTail T g) : IsPolynomialOnTail T (fun t ↦ f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun t ht ↦ by simp only [hp t ht, hq t ht, eval_add]⟩

theorem neg : IsPolynomialOnTail T (fun t ↦ -f t) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun t ht ↦ by simp only [hp t ht, eval_neg]⟩

theorem sub (hg : IsPolynomialOnTail T g) : IsPolynomialOnTail T (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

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
  exact (hs.not_gt hs'').elim

theorem eventually_abs_ge_one (h : f T = 1) : ∀ᶠ t in atTop, 1 ≤ |f t| := by
  by_contra! hb
  obtain ⟨t, ht, ht'⟩ := (hb.and_eventually (eventually_ge_atTop T)).exists
  have he := hf.eq_of_frequently_bounded (hb.mono fun _ hx ↦ hx.le) t ht'
  rw [he, h, abs_one] at ht
  exact lt_irrefl _ ht

omit hf

theorem sum [Fintype ι] {f : ι → ℝ → ℝ} (h : ∀ i, IsPolynomialOnTail T (f i)) :
    IsPolynomialOnTail T (fun t ↦ ∑ i, f i t) := by
  choose p hp using h
  refine ⟨∑ i, p i, fun t ht ↦ ?_⟩
  simp only [hp _ t ht, eval_finsetSum]

theorem matrix_mul [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ σ ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j))
    (hB : ∀ i j, IsPolynomialOnTail T (fun t ↦ B t i j))
    (i : ι) (j : σ) : IsPolynomialOnTail T (fun t ↦ (A t * B t) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun k ↦ (hA i k).mul (hB k j)

theorem det [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j)) :
    IsPolynomialOnTail T (fun t ↦ (A t).det) := by
  choose p hp using hA
  let P := Matrix.of p
  refine ⟨P.det, fun t ht ↦ ?_⟩
  have he : (evalRingHom t).mapMatrix P = A t :=
    Matrix.ext fun i j ↦ (hp i j _ ht).symm
  exact ((evalRingHom t).map_det P |>.trans (congrArg Matrix.det he)).symm

theorem trace [Fintype ι] {A : ℝ → Matrix ι ι ℝ}
    (hA : ∀ i j, IsPolynomialOnTail T (fun t ↦ A t i j)) :
    IsPolynomialOnTail T (fun t ↦ (A t).trace) :=
  sum fun i ↦ hA i i

end IsPolynomialOnTail

variable [Fintype ι] [DecidableEq ι] {R : ℝ → GeneralLinearGroup ι ℝ}

/-- Far enough along a nonconstant polynomial path starting at the
identity, no compact set contains all the natural powers of a value. -/
theorem eventually_not_exists_isCompact_forall_pow_mem
    (hp : ∀ i j, IsPolynomialOnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hne : ∃ t ≥ T, R t ≠ 1) :
    ∀ᶠ t in atTop, ¬∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℕ, R t ^ n ∈ K := by
  by_contra! hb
  have ht := IsPolynomialOnTail.trace (A := fun t ↦ (R t).val) hp
  have hpow : ∃ᶠ t in atTop, ∃ K : Set (Matrix ι ι ℝ), IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, (R t).val ^ n ∈ K := by
    refine hb.mono ?_
    rintro t ⟨K, hk, hK⟩
    refine ⟨_, hk.image Units.continuous_val, (Eventually.of_forall fun n ↦ ?_).frequently⟩
    exact ⟨_, hK n, Units.val_pow_eq_pow_val _ _⟩
  have htrace : ∃ᶠ t in atTop, |(R t).val.trace| ≤ (Fintype.card ι : ℝ) := by
    exact hpow.mono fun _ ↦ Matrix.abs_trace_le_card_of_frequently_pow_mem_isCompact
  have hfreq : ∃ᶠ t in atTop, R t = 1 := by
    refine (hpow.and_eventually (eventually_ge_atTop T)).mono ?_
    rintro t ⟨hk, hT⟩
    apply Units.ext
    apply Matrix.eq_one_of_frequently_pow_mem_isCompact_of_trace_eq_card hk
    simpa [h0] using ht.eq_of_frequently_bounded htrace t hT
  obtain ⟨s, hs, hs'⟩ := hne
  apply hs'
  rw [← h0]
  apply Units.ext
  ext i j
  refine (hp i j).eq_of_frequently_bounded (C := |(1 : Matrix ι ι ℝ) i j|) ?_ s hs
  exact hfreq.mono fun t h ↦ by rw [h, Units.val_one]

end TauCeti.ExponentialPolynomial
