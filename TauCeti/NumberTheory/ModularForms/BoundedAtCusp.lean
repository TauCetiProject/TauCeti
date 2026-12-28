/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp

/-!
# Limits, vanishing, and boundedness at cusps

Mathlib's `OnePoint.IsZeroAt` and `OnePoint.IsBoundedAt` are closed under binary sums
(`OnePoint.IsZeroAt.add`, `OnePoint.IsBoundedAt.add`), but the zero function and a
`Finset.sum` are not recorded. Nor is scaling by a constant: `Filter.ZeroAtFilter.smul` and
`Filter.BoundedAtFilter.smul` supply that one level down, but carrying them up to the cusp
predicate has to cross the `σ`-twist of `ModularForm.smul_slash`. This file adds all three, and
the passage between a function in weight `k` and its square in weight `2 k`. It also records that
a polynomial in a function bounded at `i∞` remains bounded there.

The gap matters for the Hecke operators, which are finite sums of slashes: a proof that such
an operator preserves vanishing at the cusps is an induction over the summands, and without
`OnePoint.IsZeroAt.sum` each call site has to rerun that induction by hand. The scalar half is
what the nebentypus twist needs, where each summand carries a character value as its weight.

An upper-triangular slash preserves the filter at infinity and has constant automorphy factor.
The limit-transport lemma records this factor, including the conjugation for negative determinant.

## Main declarations

* `TauCeti.tendsto_slash_atImInfty_of_upperTriangular`: the limit of an upper-triangular slash.
* `TauCeti.isBigO_exp_slash_of_upperTriangular` transports exponential growth bounds at infinity.
* `UpperHalfPlane.isZeroAtImInfty_zero`: the zero analogue of Mathlib's
  `zero_form_isBoundedAtImInfty`, which is absent upstream.
* `UpperHalfPlane.IsBoundedAtImInfty.aeval`: polynomial evaluation preserves boundedness at
  `i∞`.
* `OnePoint.IsZeroAt.zero`, `OnePoint.IsBoundedAt.zero`: the zero function vanishes, and is
  bounded, at every point of `OnePoint ℝ`.
* `OnePoint.IsZeroAt.sum`, `OnePoint.IsBoundedAt.sum`: a finite sum of functions vanishing
  (resp. bounded) at `c` vanishes (resp. is bounded) at `c`.
* `OnePoint.IsZeroAt.const_smul`, `OnePoint.IsBoundedAt.const_smul`: both properties survive
  scaling by a constant from any scalar type `α` with `IsScalarTower α ℂ ℂ`.
* `OnePoint.isZeroAt_mul_self_iff`, `OnePoint.isBoundedAt_mul_self_iff`: `f` vanishes (resp. is
  bounded) at `c` in weight `k` exactly when `f * f` does in weight `2 k`.

## Provenance

No code is transcribed here. The gap the zero and sum lemmas fill was identified from the
AINTLIB `LeanModularForms` project (Chris Birkbeck, Apache-2.0):
`LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean` lines 62-70, at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`. Its `heckeT_p_ut_zero_at_cusps` open-codes this
induction with `Finset.sum_induction`, and obtains the base case by constructing a zero
`CuspForm` purely to invoke `zero_at_cusps'` — because `IsZeroAt c 0 k` is not stated anywhere.
The `const_smul` pair has a different origin: it is the scalar step the nebentypus-twisted
slash sum needs, and is not open-coded in that source. The square lemmas are what the
odd-weight automorphy sheaf needs to pass between a section and its square. All the statements
below are about Mathlib's `OnePoint.IsZeroAt`/`IsBoundedAt`, at arbitrary `c` and `k` (and, for
the sums, an arbitrary index type).
-/

public section

open Asymptotics UpperHalfPlane

open scoped MatrixGroups ModularForm Topology

namespace TauCeti

/-- An upper-triangular slash carries a limit at infinity to the same limit times its
constant automorphy factor, with complex conjugation when the determinant is negative. -/
lemma tendsto_slash_atImInfty_of_upperTriangular {f : ℍ → ℂ} {c : ℂ} (k : ℤ)
    (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0) (hf : Filter.Tendsto f atImInfty (𝓝 c)) :
    Filter.Tendsto (f ∣[k] g) atImInfty
      (𝓝 (σ g c * |g.det.val| ^ (k - 1) * (g 1 1 : ℂ) ^ (-k))) := by
  have h := (((σ g).continuous.tendsto c).comp
    (hf.comp (tendsto_smul_atImInfty hg))).mul_const
      (|g.det.val| ^ (k - 1) : ℂ)
  convert h.mul_const ((g 1 1 : ℂ) ^ (-k)) using 1
  ext z
  simp [ModularForm.slash_apply, denom, hg]

-- This proof adapts David Loeffler's `UpperHalfPlane.IsBoundedAtImInfty.slash`
-- (Mathlib/NumberTheory/ModularForms/BoundedAtCusp.lean,
-- commit 3b556f815b813d7d43e156c4ffc2c07abb413ce0) to track the exponential rate.
/-- An upper triangular slash preserves exponential growth at infinity, with the exponent
rescaled by the dilation of the imaginary part. -/
theorem isBigO_exp_slash_of_upperTriangular {f : ℍ → ℂ} {C : ℝ} (k : ℤ)
    (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0)
    (hf : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    (f ∣[k] g) =O[atImInfty] fun τ ↦
      Real.exp (C * |g.det.val| / Complex.normSq (g 1 1 : ℂ) * τ.im) := by
  have h := (hf.comp_tendsto (tendsto_smul_atImInfty hg)).norm_left
  refine isBigO_norm_left.mp ((h.const_mul_left
    (‖((|g.det.val| : ℝ) : ℂ) ^ (k - 1)‖ * ‖(g 1 1 : ℂ) ^ (-k)‖)).congr ?_ ?_)
  · intro τ
    simp [ModularForm.slash_apply, denom, hg, mul_comm, mul_left_comm]
  · intro τ
    simp only [Function.comp_apply, im_smul_eq_div_normSq, denom, hg, Complex.ofReal_zero,
      zero_mul, zero_add]
    ring_nf

end TauCeti

namespace UpperHalfPlane

/-- **The zero function is zero at `im → ∞`.** This is the missing analogue of Mathlib's
`zero_form_isBoundedAtImInfty`, which covers only the bounded predicate. -/
-- `IsZeroAtImInfty` is a semireducible wrapper for `ZeroAtFilter atImInfty`, so `simp`, `exact?`
-- and `simpa ... using` all match only reducibly and fail; cf. Mathlib's `CuspForm.instZero`.
@[simp]
lemma isZeroAtImInfty_zero {α : Type*} [Zero α] [TopologicalSpace α] :
    IsZeroAtImInfty (0 : ℍ → α) := Filter.zero_zeroAtFilter _

open Polynomial in
/-- Evaluating a polynomial in a function bounded at `i∞` gives another bounded function. -/
theorem IsBoundedAtImInfty.aeval {R K : Type*} [CommSemiring R] [SeminormedRing K]
    [Algebra R K] {f : ℍ → K} (hf : IsBoundedAtImInfty f) (P : R[X]) :
    IsBoundedAtImInfty (Polynomial.aeval (R := R) f P) := by
  change Filter.BoundedAtFilter atImInfty _
  induction P using Polynomial.induction_on with
  | C a =>
    exact Polynomial.aeval_C f a ▸ Filter.const_boundedAtFilter atImInfty (algebraMap R K a)
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h => simpa [pow_succ, ← mul_assoc] using h.mul hf

end UpperHalfPlane

namespace OnePoint

variable {c : OnePoint ℝ} {k : ℤ} {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
variable {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ]

/-- The zero function vanishes at every point of `OnePoint ℝ`. -/
@[simp]
lemma IsZeroAt.zero : IsZeroAt c 0 k := fun _ _ ↦ by simp

/-- The zero function is bounded at every point of `OnePoint ℝ`. -/
@[simp]
lemma IsBoundedAt.zero : IsBoundedAt c 0 k := fun g hg ↦
  (IsZeroAt.zero g hg).isBoundedAtImInfty

/-- A finite sum of functions vanishing at `c` vanishes at `c`. -/
lemma IsZeroAt.sum (h : ∀ i ∈ s, IsZeroAt c (F i) k) : IsZeroAt c (∑ i ∈ s, F i) k :=
  Finset.sum_induction F (IsZeroAt c · k) (fun _ _ ↦ .add) IsZeroAt.zero h

/-- A finite sum of functions bounded at `c` is bounded at `c`. -/
lemma IsBoundedAt.sum (h : ∀ i ∈ s, IsBoundedAt c (F i) k) : IsBoundedAt c (∑ i ∈ s, F i) k :=
  Finset.sum_induction F (IsBoundedAt c · k) (fun _ _ ↦ .add) IsBoundedAt.zero h

/-- Vanishing at `c` survives scaling by a constant `a : α`, for any scalar type `α`
with `IsScalarTower α ℂ ℂ` (such as `ℂ`, `ℝ`, `ℚ`, `ℤ` or `ℕ`). -/
lemma IsZeroAt.const_smul {f : ℍ → ℂ} (a : α) (hf : IsZeroAt c f k) :
    IsZeroAt c (a • f) k := fun g hg ↦ by
  -- Once `smul_one_smul` makes the scalar complex, `ModularForm.smul_slash` twists it by `σ g`
  -- when `g` has negative determinant; that twist is immaterial, since vanishing along
  -- `atImInfty` is preserved by *any* scalar.
  rw [← smul_one_smul ℂ a f, ModularForm.smul_slash]
  exact (hf g hg).smul _

/-- Boundedness at `c` survives scaling by a constant `a : α`, for any scalar type `α`
with `IsScalarTower α ℂ ℂ` (such as `ℂ`, `ℝ`, `ℚ`, `ℤ` or `ℕ`). -/
lemma IsBoundedAt.const_smul {f : ℍ → ℂ} (a : α) (hf : IsBoundedAt c f k) :
    IsBoundedAt c (a • f) k := fun g hg ↦ by
  -- Once `smul_one_smul` makes the scalar complex, `ModularForm.smul_slash` twists it by `σ g`
  -- when `g` has negative determinant; that twist is immaterial, since boundedness along
  -- `atImInfty` is preserved by *any* scalar.
  rw [← smul_one_smul ℂ a f, ModularForm.smul_slash]
  exact (hf g hg).smul _

/-- **A function vanishes at `c` exactly when its square does**, in twice the weight: for every
`g`, `(f * f) ∣[2 k] g = |det g| • (f ∣[k] g) ^ 2`. -/
@[simp]
lemma isZeroAt_mul_self_iff {f : ℍ → ℂ} : IsZeroAt c (f * f) (2 * k) ↔ IsZeroAt c f k := by
  refine forall₂_congr fun A _ ↦ ?_
  have hd : (|(A.det : ℝ)| : ℝ) ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  rw [two_mul, ModularForm.mul_slash]
  simp only [IsZeroAtImInfty, Filter.ZeroAtFilter]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : ((f ∣[k] A) ^ 2) =o[atImInfty] ((1 : ℍ → ℂ) ^ 2) := by
      rw [one_pow, sq]
      exact (Asymptotics.isLittleO_const_smul_left hd).mp
        ((Asymptotics.isLittleO_one_iff ℂ).mpr h)
    exact (Asymptotics.isLittleO_one_iff ℂ).mp (h2.of_pow two_ne_zero)
  · have h2 := (h.mul h).const_smul |(A.det : ℝ)|
    rw [mul_zero, smul_zero] at h2
    exact h2

/-- **A function is bounded at `c` exactly when its square is**, in twice the weight: for every
`g`, `(f * f) ∣[2 k] g = |det g| • (f ∣[k] g) ^ 2`. -/
@[simp]
lemma isBoundedAt_mul_self_iff {f : ℍ → ℂ} :
    IsBoundedAt c (f * f) (2 * k) ↔ IsBoundedAt c f k := by
  refine forall₂_congr fun A _ ↦ ?_
  have hd : (|(A.det : ℝ)| : ℝ) ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  rw [two_mul, ModularForm.mul_slash]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.mul h).smul _⟩
  have h2 : ((f ∣[k] A) ^ 2) =O[atImInfty] ((1 : ℍ → ℝ) ^ 2) := by
    rw [one_pow, sq]
    exact (Asymptotics.isBigO_const_smul_left hd).mp h
  exact h2.of_pow two_ne_zero

end OnePoint

end
