/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Specification
public import Mathlib.Data.Matrix.Mul
import TauCeti.Probability.Gibbs.Dobrushin

/-!
# Positive homogeneous Markov specifications on `ℤ`

A specification `γ` on the full shift `ℤ → E` over a finite state space `E` is **positive
homogeneous Markov** with determining function `g : E → E → E → ℝ` if `g > 0` and every
single-site kernel is `γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})` (Georgii, Definition (3.1)).
Georgii's Theorem (3.5) identifies the Gibbs measure of such a specification with a stationary
Markov chain whose transition matrix is built from `g`, a reference state `a` and a positive
eigenpair `(q, r)` of `Q(x, y) = g(a, x, y) / g(a, a, y)`:
`P(x, y) = Q(x, y) r(y) / (q r(x))` (Georgii, (3.7)), `TauCeti.transitionOfDetermining g a q r`.

This file contains the definitions, Georgii's Comment (3.2) and the algebra of (3.7), using the
general single-site uniqueness results of `TauCeti.Probability.Gibbs.Specification`:

* a positive homogeneous Markov specification is determined by its determining function. More
  generally, over a finite spin space and a countable set of sites, a specification on the full
  shift is determined by its single-site kernels once these give positive mass to every spin:
  `γ_Λ (· | ω)` is carried by the finitely many configurations `x` that agree with `ω` off `Λ`,
  and consistency gives `γ_Λ ({x} | ω) = γ_{{i}} (σ_i = x_i | x) γ_Λ (σ = x off i | ω)` for
  `i ∈ Λ`; the ratio of two solutions of these equations does not change when one spin of `x`
  is changed, so it is constant, and equal to `1`;
* for positive `g`, `q` and `r` the matrix `P` has positive entries, and when `Q r = q r` it is
  stochastic;
* conversely, a matrix `P` equals (3.7) applied to the function
  `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` of Georgii (3.11), with
  `q = 1 / P(a, a)` and `r = P(a, ·)`, whenever the row of `a` in
  `P` and in `P²` has no zero entry; in particular for every matrix with positive entries. This
  identity uses `q` and `r` taken from `P` and needs no stochasticity.

## Main definitions

* `TauCeti.IsPositiveHomogeneousMarkov γ g`: `γ` is positive homogeneous Markov with determining
  function `g`.
* `TauCeti.transitionOfDetermining g a q r`: the matrix `Q(x, y) r(y) / (q r(x))` of (3.7).

## Main results

* `TauCeti.eq_of_isPositiveHomogeneousMarkov`: a positive homogeneous Markov specification is
  determined by its determining function (Georgii, Comment (3.2)).
* `TauCeti.transitionOfDetermining_pos`, `TauCeti.sum_transitionOfDetermining_apply_eq_one`:
  positivity and row normalization of the matrix of (3.7).
* `Matrix.transitionOfDetermining_eq_of_ne_zero`, `Matrix.transitionOfDetermining_eq`: the
  identity expressing `P` by (3.7) using its function (3.11) and `q`, `r` taken from `P`.
* `TauCeti.IsPositiveHomogeneousMarkov.sum_eq_one`,
  `TauCeti.IsPositiveHomogeneousMarkov.determining_eq_mul_div_sq`: normalization of the
  determining function and its expression `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` from
  consistency on `{0, 1}` (Georgii, proof of Theorem (3.5), stage 1).

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd edition, de Gruyter, 2011,
  Chapter 3, Definition (3.1), Comment (3.2), Theorem (3.5), (3.7) and (3.11), pp. 44–47, and
  the proof of Theorem (3.5), stage 2), pp. 47–48.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace TauCeti

variable {E : Type*}

section Specification

variable [TopologicalSpace E] [MeasurableSpace E]

/-- A specification `γ` on the full shift `ℤ → E` is **positive homogeneous Markov** with
determining function `g` if `g` is positive and every single-site kernel is
`γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})` (Georgii, Definition (3.1)). -/
def IsPositiveHomogeneousMarkov (γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E))
    (g : E → E → E → ℝ) : Prop :=
  (∀ x y z, 0 < g x y z) ∧ ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1)))

/-- The definition of a positive homogeneous Markov specification, unfolded. -/
theorem isPositiveHomogeneousMarkov_iff {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)}
    {g : E → E → E → ℝ} :
    IsPositiveHomogeneousMarkov γ g ↔ (∀ x y z, 0 < g x y z) ∧
      ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
        γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  Iff.rfl

/-- The determining function of a positive homogeneous Markov specification is positive. -/
theorem IsPositiveHomogeneousMarkov.pos
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (x y z : E) : 0 < g x y z :=
  h.1 x y z

/-- The single-site kernels of a positive homogeneous Markov specification:
`γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})`. -/
theorem IsPositiveHomogeneousMarkov.kernel_singleton_apply
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (i : ℤ) (y : E)
    (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)) :
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  h.2 i y ω

/-- **A positive homogeneous Markov specification is determined by its determining function**
(Georgii, Comment (3.2)): two positive homogeneous Markov specifications with the same
determining function `g` are equal. -/
theorem eq_of_isPositiveHomogeneousMarkov [Finite E] [DiscreteMeasurableSpace E]
    {γ γ' : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hγ : IsPositiveHomogeneousMarkov γ g) (hγ' : IsPositiveHomogeneousMarkov γ' g) :
    γ = γ' := by
  have := Fintype.ofFinite E
  refine Specification.eq_of_kernel_singleton_eq (fun i ↦ ?_) fun i ω s ↦ ?_
  · ext1 ω
    rw [γ.kernel_singleton_eq_sum i ω, γ'.kernel_singleton_eq_sum i ω]
    simp only [hγ.kernel_singleton_apply, hγ'.kernel_singleton_apply]
  · rw [hγ.kernel_singleton_apply]
    exact (ENNReal.ofReal_pos.2 (hγ.pos _ _ _)).ne'

end Specification

section Transition

variable {K : Type*} [Field K]

/-- The transition matrix `P(x, y) = Q(x, y) r(y) / (q r(x))` of Georgii (3.7), with
`Q(x, y) = g(a, x, y) / g(a, a, y)`, built from a determining function `g`, a reference state
`a`, a number `q` and a vector `r`. -/
def transitionOfDetermining (g : E → E → E → K) (a : E) (q : K) (r : E → K) : Matrix E E K :=
  Matrix.of fun x y ↦ g a x y / g a a y * r y / (q * r x)

/-- The entries of the transition matrix of (3.7). -/
@[simp]
theorem transitionOfDetermining_apply (g : E → E → E → K) (a : E) (q : K) (r : E → K) (x y : E) :
    transitionOfDetermining g a q r x y = g a x y / g a a y * r y / (q * r x) := by
  rw [transitionOfDetermining, Matrix.of_apply]

/-- The transition matrix of (3.7) has positive entries when `g(a, ·, ·)`, `q` and `r` are
positive. -/
theorem transitionOfDetermining_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : E → E → E → K} {a : E} (hg : ∀ x y, 0 < g a x y) {q : K} (hq : 0 < q) {r : E → K}
    (hr : ∀ x, 0 < r x) (x y : E) : 0 < transitionOfDetermining g a q r x y := by
  rw [transitionOfDetermining_apply]
  have := hg x y; have := hg a y; have := hr x; have := hr y
  positivity

/-- For an eigenpair `Q r = q r` of `Q(x, y) = g(a, x, y) / g(a, a, y)` with `q ≠ 0` and `r`
without zero entries, each row of the matrix of (3.7) sums to `1`. -/
theorem sum_transitionOfDetermining_apply_eq_one [Fintype E] {g : E → E → E → K} {a : E} {q : K}
    (hq : q ≠ 0) {r : E → K} (hr : ∀ x, r x ≠ 0)
    (hQ : (Matrix.of fun x y ↦ g a x y / g a a y) *ᵥ r = q • r) (x : E) :
    ∑ y, transitionOfDetermining g a q r x y = 1 := by
  have hx := congrFun hQ x
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hx
  simp only [transitionOfDetermining_apply, div_eq_mul_inv _ (q * r x), ← Finset.sum_mul]
  rw [hx]
  exact mul_inv_cancel₀ (mul_ne_zero hq (hr x))

/-- **The matrix identity (3.7) with parameters taken from `P`.** Let `P` be a matrix over a field
whose row of the reference state `a` has no zero entry, in `P` and in `P²`. Then (3.7) applied to
the function `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` of Georgii (3.11), with `q = 1 / P(a, a)`
and `r = P(a, ·)`, returns `P`. -/
theorem _root_.Matrix.transitionOfDetermining_eq_of_ne_zero [Fintype E] (P : Matrix E E K) {a : E}
    (hP : ∀ y, P a y ≠ 0) (hP₂ : ∀ y, (P * P) a y ≠ 0) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P := by
  ext x y
  rw [transitionOfDetermining_apply]
  field_simp [hP a, hP x, hP y, hP₂ y]

/-- **The matrix identity (3.7) for positive matrices** (Georgii, proof of
Theorem (3.5), stage 2)): for a matrix `P` with positive entries over an ordered field, such as
`ℝ`, and any reference state `a`, (3.7) applied to the function
`g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` of (3.11), with `q = 1 / P(a, a)` and `r = P(a, ·)`,
returns `P`. -/
theorem _root_.Matrix.transitionOfDetermining_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype E] (P : Matrix E E K) (hP : ∀ x y, 0 < P x y) (a : E) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P :=
  P.transitionOfDetermining_eq_of_ne_zero (fun y ↦ (hP a y).ne') fun y ↦ by
    rw [Matrix.mul_apply]
    exact (Finset.sum_pos (fun z _ ↦ mul_pos (hP a z) (hP z y)) ⟨a, Finset.mem_univ a⟩).ne'

end Transition

/-! ### Determining functions and consistency on `{0, 1}` -/

section DeterminingConsistency

variable [TopologicalSpace E]

/-- The boundary configuration on `⊤` taking value `a` at `-1` and `z` everywhere else. -/
private def pairBoundary (a z : E) : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
  ⟨fun k ↦ if k = -1 then a else z, Subshift.mem_top _⟩

/-- The configuration on `⊤` agreeing with `pairBoundary a z` off `{0, 1}`, with value `x` at `0`
and `y` at `1`. -/
private def pairConfig (a z x y : E) : (⊤ : Subshift (Multiplicative ℤ) ℤ E) :=
  ⟨Function.update (Function.update (pairBoundary a z).val 0 x) 1 y, Subshift.mem_top _⟩

@[simp]
private theorem pairBoundary_apply_neg_one (a z : E) : (pairBoundary a z).val (-1) = a := by
  simp [pairBoundary]

@[simp]
private theorem pairBoundary_apply_one (a z : E) : (pairBoundary a z).val 1 = z := by
  simp [pairBoundary]

@[simp]
private theorem pairConfig_apply_zero (a z x y : E) : (pairConfig a z x y).val 0 = x := by
  simp [pairConfig]

@[simp]
private theorem pairConfig_apply_one (a z x y : E) : (pairConfig a z x y).val 1 = y := by
  simp [pairConfig]

@[simp]
private theorem pairConfig_apply_neg_one (a z x y : E) : (pairConfig a z x y).val (-1) = a := by
  simp [pairConfig, pairBoundary]

@[simp]
private theorem pairConfig_apply_two (a z x y : E) : (pairConfig a z x y).val 2 = z := by
  simp [pairConfig, pairBoundary]

private theorem pairConfig_apply_of_ne_zero {a z x₁ x₂ y : E} {k : ℤ} (hk : k ≠ 0) :
    (pairConfig a z x₁ y).val k = (pairConfig a z x₂ y).val k := by
  by_cases hk1 : k = 1 <;> simp [pairConfig, hk, hk1]

private theorem pairConfig_apply_of_ne_one {a z x y₁ y₂ : E} {k : ℤ} (hk : k ≠ 1) :
    (pairConfig a z x y₁).val k = (pairConfig a z x y₂).val k := by
  simp [pairConfig, hk]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The determining function of a positive homogeneous Markov specification sums to `1` over the
middle spin. -/
theorem IsPositiveHomogeneousMarkov.sum_eq_one [Fintype E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (x z : E) : ∑ y, g x y z = 1 := by
  have h1 : ENNReal.ofReal (∑ y, g x y z) = 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (hg.pos x y z).le,
      ← γ.sum_kernel_singleton_apply_eq_one 0 (pairBoundary x z)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hg.kernel_singleton_apply]
    simp
  exact ENNReal.ofReal_eq_one.1 h1

/-- Single-site factorization of the two-site kernel `γ_{{0, 1}}` at `pairBoundary a z` into
`g a x y` times a function of `y`, and `g x y z` times a function of `x`. -/
private theorem IsPositiveHomogeneousMarkov.kernel_pair_apply_singleton_eq_mul
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a z : E) :
    ∃ (t₀ t₁ : E → ℝ≥0∞), ∀ x y : E,
      γ.kernel {0, 1} (pairBoundary a z) {pairConfig a z x y} = ENNReal.ofReal (g a x y) * t₀ y ∧
        γ.kernel {0, 1} (pairBoundary a z) {pairConfig a z x y} =
          ENNReal.ofReal (g x y z) * t₁ x := by
  refine ⟨fun y ↦ γ.kernel {0, 1} (pairBoundary a z)
      {σ | ∀ k ∉ ({0} : Finset ℤ), σ.val k = (pairConfig a z a y).val k},
    fun x ↦ γ.kernel {0, 1} (pairBoundary a z)
      {σ | ∀ k ∉ ({1} : Finset ℤ), σ.val k = (pairConfig a z x a).val k},
    fun x y ↦ ⟨?_, ?_⟩⟩
  · have h := γ.kernel_apply_singleton_eq_mul (Λ := {0, 1}) (i := 0) (by simp)
      (pairBoundary a z) (pairConfig a z x y)
    have hset : {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) |
        ∀ k ∉ ({0} : Finset ℤ), σ.val k = (pairConfig a z x y).val k} =
        {σ | ∀ k ∉ ({0} : Finset ℤ), σ.val k = (pairConfig a z a y).val k} := by
      ext σ; refine forall₂_congr fun k hk ↦ ?_
      rw [pairConfig_apply_of_ne_zero (by simpa using hk)]
    rw [hg.kernel_singleton_apply, hset] at h
    simpa using h
  · have h := γ.kernel_apply_singleton_eq_mul (Λ := {0, 1}) (i := 1) (by simp)
      (pairBoundary a z) (pairConfig a z x y)
    have hset : {σ : (⊤ : Subshift (Multiplicative ℤ) ℤ E) |
        ∀ k ∉ ({1} : Finset ℤ), σ.val k = (pairConfig a z x y).val k} =
        {σ | ∀ k ∉ ({1} : Finset ℤ), σ.val k = (pairConfig a z x a).val k} := by
      ext σ; refine forall₂_congr fun k hk ↦ ?_
      rw [pairConfig_apply_of_ne_one (by simpa using hk)]
    rw [hg.kernel_singleton_apply, hset] at h
    have h11 : (1 : ℤ) + 1 = 2 := by omega
    rw [h11] at h
    simpa using h

/-- Existence of a real matrix `r` and nowhere-zero vectors `s₀`, `s₁` with
`r x y = g a x y * s₀ y = g x y z * s₁ x`, obtained from the two-site kernel weights on `{0, 1}`. -/
private theorem IsPositiveHomogeneousMarkov.exists_pair_weights [Finite E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a z : E) :
    ∃ (r : E → E → ℝ) (s₀ s₁ : E → ℝ),
      (∀ y, s₀ y ≠ 0) ∧ (∀ x, s₁ x ≠ 0) ∧
      (∀ x y, r x y = g a x y * s₀ y) ∧ (∀ x y, r x y = g x y z * s₁ x) := by
  have := Fintype.ofFinite E
  let p (x y : E) : ℝ≥0∞ := γ.kernel {0, 1} (pairBoundary a z) {pairConfig a z x y}
  obtain ⟨t₀, t₁, ht⟩ := hg.kernel_pair_apply_singleton_eq_mul a z
  have hp₀ (x y : E) : p x y = ENNReal.ofReal (g a x y) * t₀ y := (ht x y).1
  have hp₁ (x y : E) : p x y = ENNReal.ofReal (g x y z) * t₁ x := (ht x y).2
  have hsum : ∑ ζ : ({0, 1} : Finset ℤ) → E,
      γ.kernel {0, 1} (pairBoundary a z)
        {⟨Function.updateFinset (pairBoundary a z).val {0, 1} ζ, Subshift.mem_top _⟩} = 1 := by
    have h := congrArg (· univ) (γ.kernel_eq_sum_updateFinset {0, 1} (pairBoundary a z))
    simpa [Measure.sum_apply, smul_apply] using h.symm
  obtain ⟨ζ₀, -, hζ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ one_ne_zero)
  have hcfgζ : (⟨Function.updateFinset (pairBoundary a z).val {0, 1} ζ₀, Subshift.mem_top _⟩ :
      (⊤ : Subshift (Multiplicative ℤ) ℤ E)) =
      pairConfig a z (ζ₀ ⟨0, by simp⟩) (ζ₀ ⟨1, by simp⟩) := by
    ext k
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk : k ∉ ({0, 1} : Finset ℤ) := by simp [hk0, hk1]
        simp [pairConfig, hk, hk0, hk1]
  have hp_pos (x y : E) : p x y ≠ 0 := by
    have h0 : p (ζ₀ ⟨0, by simp⟩) (ζ₀ ⟨1, by simp⟩) ≠ 0 := by dsimp only [p]; rwa [← hcfgζ]
    rw [hp₀] at h0
    have h1 : p x (ζ₀ ⟨1, by simp⟩) ≠ 0 := by
      rw [hp₀]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (hg.pos _ _ _)).ne' (right_ne_zero_of_mul h0)
    rw [hp₁] at h1
    rw [hp₁]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (hg.pos _ _ _)).ne' (right_ne_zero_of_mul h1)
  have hr₀ (x y : E) : (p x y).toReal = g a x y * (t₀ y).toReal := by
    rw [hp₀, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg.pos _ _ _).le]
  have hr₁ (x y : E) : (p x y).toReal = g x y z * (t₁ x).toReal := by
    rw [hp₁, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg.pos _ _ _).le]
  refine ⟨fun x y ↦ (p x y).toReal, fun y ↦ (t₀ y).toReal, fun x ↦ (t₁ x).toReal,
    fun y ↦ right_ne_zero_of_mul (hr₀ a y ▸ (ENNReal.toReal_pos (hp_pos a y)
      (measure_ne_top _ _)).ne'),
    fun x ↦ right_ne_zero_of_mul (hr₁ x a ▸ (ENNReal.toReal_pos (hp_pos x a)
      (measure_ne_top _ _)).ne'),
    hr₀, hr₁⟩

/-- Consistency of the two-site kernel `γ_{{0, 1}}` with the single-site kernels `γ_{{0}}` and
`γ_{{1}}` relates the matrix `Q(x, y) = g(a, x, y) / g(a, a, y)` to the determining function `g`
(Georgii, proof of Theorem (3.5), stage 1). -/
private theorem IsPositiveHomogeneousMarkov.mul_determining_eq [Finite E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a u v z : E) :
    g a u v / g a a v * (g a v z / g a a z) = g u v z * (g a u a / (g a a a * g u a z)) := by
  obtain ⟨r, s₀, s₁, hs₀, hs₁, hr₀, hr₁⟩ := hg.exists_pair_weights a z
  have hmul : g a u v * g a v z * (g a a a * g u a z) * (s₀ v * s₁ a * s₁ u * s₀ a) =
      g u v z * g a u a * (g a a v * g a a z) * (s₀ v * s₁ a * s₁ u * s₀ a) := by
    calc _ = (g a u v * s₀ v) * (g a v z * s₁ a) * (g a a a * s₀ a) * (g u a z * s₁ u) := by ring
      _ = r u v * r a v * r a a * r u a := by rw [← hr₀ u v, ← hr₁ a v, ← hr₀ a a, ← hr₁ u a]
      _ = (g u v z * s₁ u) * (g a u a * s₀ a) * (g a a v * s₀ v) * (g a a z * s₁ a) := by
            rw [← hr₁ u v, ← hr₀ u a, ← hr₀ a v, ← hr₁ a a]; ring
      _ = _ := by ring
  have hcancel := mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hs₀ v) (hs₁ a)) (hs₁ u)) (hs₀ a)) hmul
  have hg1 := (hg.pos a a v).ne'; have hg2 := (hg.pos a a z).ne'
  have hg3 := (hg.pos a a a).ne'; have hg4 := (hg.pos u a z).ne'
  field_simp [hg1, hg2, hg3, hg4]
  linarith

/-- **Determining function in terms of the transition matrix** (Georgii, proof of Theorem (3.5),
stage 1): for any positive homogeneous Markov specification with determining function `g`, any
reference state `a`, any nonzero scalar `q` and any nowhere-zero vector `r`, the matrix
`P = transitionOfDetermining g a q r` satisfies `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`. -/
theorem IsPositiveHomogeneousMarkov.determining_eq_mul_div_sq [Fintype E]
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hg : IsPositiveHomogeneousMarkov γ g) (a : E) {q : ℝ} (hq : q ≠ 0) {r : E → ℝ}
    (hr : ∀ x, r x ≠ 0) (x y z : E) :
    g x y z = transitionOfDetermining g a q r x y * transitionOfDetermining g a q r y z /
      (transitionOfDetermining g a q r * transitionOfDetermining g a q r) x z := by
  let Q : Matrix E E ℝ := Matrix.of fun u v ↦ g a u v / g a a v
  let P : Matrix E E ℝ := transitionOfDetermining g a q r
  have hQ_pos (u v : E) : 0 < Q u v := div_pos (hg.pos a u v) (hg.pos a a v)
  have hQ_mul (u v w : E) : Q u v * Q v w = g u v w * (g a u a / (g a a a * g u a w)) :=
    hg.mul_determining_eq a u v w
  have hQ2 (u w : E) : (Q * Q) u w = g a u a / (g a a a * g u a w) := by
    rw [Matrix.mul_apply]
    simp_rw [hQ_mul]
    rw [← Finset.sum_mul, hg.sum_eq_one u w, one_mul]
  have hQ2_pos : 0 < (Q * Q) x z := by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun v _ ↦ mul_pos (hQ_pos x v) (hQ_pos v z)) ⟨a, Finset.mem_univ a⟩
  have hP_mul (u v w : E) : P u v * P v w = r w / (q ^ 2 * r u) * (Q u v * Q v w) := by
    simp only [P, Q, transitionOfDetermining_apply, Matrix.of_apply]
    field_simp [hq, hr u, hr v, hr w]
  have hP2 : (P * P) x z = r z / (q ^ 2 * r x) * (Q * Q) x z := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ hP_mul x v z
  have hfac : r z / (q ^ 2 * r x) ≠ 0 :=
    div_ne_zero (hr z) (mul_ne_zero (pow_ne_zero 2 hq) (hr x))
  rw [hP_mul, hP2, mul_div_mul_left _ _ hfac, hQ_mul, hQ2,
    mul_div_cancel_right₀ _ (hQ2 x z ▸ hQ2_pos.ne')]

end DeterminingConsistency

end TauCeti
