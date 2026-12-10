/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.Mixing
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.FundamentalMatrix
import TauCeti.Probability.Moments.Variance

/-!
# The relaxation time and spectral bounds on mixing

For a Markov kernel `κ` on a finite state space with transition matrix `P`, the absolute spectral
gap `γ⋆ = Kernel.absSpectralGap κ` is `1 - λ⋆`, where `λ⋆` is the largest modulus of a complex
eigenvalue of `P` other than `1`, and its inverse `t_rel = γ⋆⁻¹` is the *relaxation time*. This
file bounds the distance to stationarity `d(t) = Kernel.tvToStationary κ π t` and the mixing
time `t_mix(ε) = Kernel.mixingTime κ π ε` by the relaxation time, from both sides:

  `⌈(t_rel - 1) log (1 / (2 ε))⌉₊ ≤ t_mix(ε) ≤ ⌈t_rel (log (1 / π_min) / 2 + log (1 / (2 ε)))⌉₊`,

where `π_min = ⨅ x, π {x}` is the least stationary mass of a state.

The lower bound holds for every finite invariant measure: an eigenfunction for an eigenvalue
`z ≠ 1` has `π`-mean zero, so `z ^ t` times it is a combination of the differences
`κ^t(x, {y}) - π {y}`, and `‖z‖ ^ t ≤ 2 d(t)`.

The upper bound needs `κ` irreducible and reversible with respect to `π`. Then `P` has a spectral
decomposition `κ^t(x, {y}) = π {y} Σ_j (l j) ^ t f j x f j y` in real eigenfunctions orthonormal
for `⟨g, h⟩_π = Σ_x g x h x π {x}` (`Kernel.exists_orthonormal_eigenbasis`), one of which is the
constant `1` with `l = 1`, while irreducibility makes every other eigenvalue different from `1`
and hence of modulus at most `1 - γ⋆`. This gives the pointwise bound
`|κ^t(x, {y}) / π {y} - 1| ≤ (1 - γ⋆) ^ t / √(π {x} π {y})`. Together with the bound of the squared
total variation distance by the chi-squared distance `κ^(2t)(x, {x}) / π {x} - 1`, which holds for
every reversible chain with a positive stationary law, it gives `d(t) ≤ (1 - γ⋆) ^ t / (2 √π_min)`
and the upper bound on the mixing time.

The same expansion shows that the variance of `P ^ t g` decays at least like `(1 - γ⋆) ^ (2 t)`,
with equality for an eigenfunction of an eigenvalue of modulus `1 - γ⋆`; that every complex
eigenvalue of a chain reversible for a law charging every state is real; and, comparing with the
variational spectral gap `γ = Kernel.spectralGap κ π`, that `1 - γ` is the largest eigenvalue
other than `1`. Since the eigenvalues `(1 + r) / 2` of the lazy chain are nonnegative, its
absolute spectral gap is `γ / 2`.

## Main declarations

* `ProbabilityTheory.Kernel.Invariant.norm_pow_le_two_mul_tvToStationary`: `‖z‖ ^ t ≤ 2 d(t)` for
  every complex eigenvalue `z ≠ 1`.
* `ProbabilityTheory.Kernel.Invariant.one_sub_absSpectralGap_pow_le_two_mul_tvToStationary`:
  `(1 - γ⋆) ^ t ≤ 2 d(t)` for `t ≠ 0`, and also for `t = 0` when `γ⋆ < 1`.
* `ProbabilityTheory.Kernel.Invariant.ceil_inv_absSpectralGap_sub_one_mul_log_le_mixingTime`: the
  spectral lower bound on the mixing time.
* `ProbabilityTheory.Kernel.IsReversible.tvDist_pow_apply_sq_le`: the squared total variation
  distance is at most the chi-squared distance `κ^(2t)(x, {x}) / π {x} - 1`.
* `ProbabilityTheory.Kernel.IsReversible.abs_measureReal_pow_apply_div_sub_one_le`: the pointwise
  spectral bound.
* `ProbabilityTheory.Kernel.IsReversible.tvToStationary_le_one_sub_absSpectralGap_pow_div`:
  `d(t) ≤ (1 - γ⋆) ^ t / (2 √π_min)`.
* `ProbabilityTheory.Kernel.IsReversible.mixingTime_le_ceil_inv_absSpectralGap_mul` and
  `ProbabilityTheory.Kernel.IsReversible.mixingTime_le_floor_inv_absSpectralGap_mul_log`: the
  spectral upper bounds on the mixing time, the second in the form
  `⌊t_rel log (1 / (ε π_min))⌋₊`.
* `ProbabilityTheory.Kernel.IsReversible.variance_pow_mulVec_le` and
  `ProbabilityTheory.Kernel.IsReversible.exists_variance_pow_mulVec_eq`: the variance contraction
  `Var_π (P ^ t g) ≤ (1 - γ⋆) ^ (2 t) Var_π g` and its sharpness.
* `ProbabilityTheory.Kernel.IsReversible.spectrum_map_algebraMap_eq_image`: the complex spectrum of
  a chain reversible for a law charging every state is real.
* `ProbabilityTheory.Kernel.IsReversible.isGreatest_spectrum_diff_one`: `1 - γ` is the largest
  real eigenvalue other than `1`.
* `ProbabilityTheory.Kernel.IsReversible.absSpectralGap_lazyKernel`: the lazy chain has absolute
  spectral gap `γ / 2`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 12.2, (12.8), (12.13), (12.15),
  Theorems 12.4 and 12.5, Lemma 12.18, Lemma 13.7, Remark 13.8 and Exercises 12.3 and 12.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S}

/-! ### The spectral lower bound -/

section LowerBound

/-- Every complex eigenvalue `z ≠ 1` of the transition matrix of a finite kernel with a finite
invariant measure `π` satisfies `‖z‖ ^ t ≤ 2 d(t)`, where `d(t) = κ.tvToStationary π t` is the
distance to `π` after `t` steps. -/
theorem Invariant.norm_pow_le_two_mul_tvToStationary [IsFiniteKernel κ] [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) (hz1 : z ≠ 1) (t : ℕ) :
    ‖z‖ ^ t ≤ 2 * κ.tvToStationary π t := by
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  -- The eigenfunction `v` has `π`-mean zero, and `P ^ t v = z ^ t v`.
  have hmean : ∑ y, (π.real {y} : ℂ) * v y = 0 := by
    simpa [integral_fintype Integrable.of_finite, Complex.real_smul] using
      hπ.integral_eq_zero_of_mulVec_eq_smul hzv hz1
  have hpow (x : S) : z ^ t * v x = ∑ y, (((κ ^ t) x).real {y} : ℂ) * v y := by
    have h := congrFun (Matrix.pow_mulVec_eq_pow_smul hzv t) x
    rw [← Matrix.map_pow, ← transitionMatrix_pow] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, transitionMatrix_apply,
      Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap] at h
    exact h.symm
  -- Evaluate at a coordinate where `v` has the largest modulus.
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hv
  have : Nonempty S := ⟨y⟩
  obtain ⟨x, hx⟩ := Finite.exists_max fun y => ‖v y‖
  have hvx : 0 < ‖v x‖ := (norm_pos_iff.2 hy).trans_le (hx y)
  have key : ‖z‖ ^ t * ‖v x‖ ≤ tvDist ((κ ^ t) x) π * ‖v x‖ := by
    calc ‖z‖ ^ t * ‖v x‖ = ‖∑ y, ((((κ ^ t) x).real {y} - π.real {y} : ℝ) : ℂ) * v y‖ := by
          rw [← norm_pow, ← norm_mul, hpow]
          simp [sub_mul, Finset.sum_sub_distrib, hmean]
      _ ≤ ∑ y, |((κ ^ t) x).real {y} - π.real {y}| * ‖v x‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hx y) (abs_nonneg _)
      _ = tvDist ((κ ^ t) x) π * ‖v x‖ := by
          rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Finset.sum_mul]
  linarith [le_of_mul_le_mul_right key hvx,
    tvDist_pow_apply_div_two_le_tvToStationary κ (π := π) (t := t) x]

/-- For a finite kernel with a finite invariant measure `π`, `(1 - γ⋆) ^ t ≤ 2 d(t)`, where
`1 - γ⋆` is the largest modulus of a complex eigenvalue of the transition matrix other than `1`.
This holds for every `t ≠ 0`, and also for `t = 0` when `γ⋆ < 1`. Some condition is needed: for
the Markov kernel on a single state and its invariant law, `γ⋆ = 1` and `d(0) = 0`. -/
theorem Invariant.one_sub_absSpectralGap_pow_le_two_mul_tvToStationary [IsFiniteKernel κ]
    [IsFiniteMeasure π] (hπ : κ.Invariant π) {t : ℕ} (ht : t ≠ 0 ∨ κ.absSpectralGap < 1) :
    (1 - κ.absSpectralGap) ^ t ≤ 2 * κ.tvToStationary π t := by
  by_cases h : ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1
  · obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap h
    rw [← hnorm]
    exact hπ.norm_pow_le_two_mul_tvToStationary hz hz1 t
  · push Not at h
    have hγ := absSpectralGap_eq_one_of_subset h
    rw [hγ, sub_self, zero_pow (ht.resolve_right hγ.not_lt)]
    exact mul_nonneg zero_le_two tvToStationary_nonneg

/-- **Spectral lower bound on the mixing time.** For a finite kernel with a finite invariant
measure `π` and a positive absolute spectral gap `γ⋆`, every accuracy `ε` satisfies
`⌈(t_rel - 1) log (1 / (2 ε))⌉₊ ≤ t_mix(ε)`, where `t_rel = γ⋆⁻¹` is the relaxation time. -/
theorem Invariant.ceil_inv_absSpectralGap_sub_one_mul_log_le_mixingTime [IsFiniteKernel κ]
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (hγ : 0 < κ.absSpectralGap) (ε : ℝ) :
    (⌈(κ.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * ε))⌉₊ : ℕ∞) ≤ κ.mixingTime π ε := by
  rcases eq_or_ne (κ.mixingTime π ε) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨t, htu, hdt⟩ := mixingTime_le_iff_exists.1 hu.ge
  rw [← hu, Nat.cast_le]
  refine Nat.ceil_le.2 (le_trans ?_ (Nat.cast_le.2 htu))
  have hγ1 : κ.absSpectralGap ≤ 1 := absSpectralGap_le_one
  rcases hγ1.eq_or_lt with h1 | hγ1'
  · -- If `γ⋆ = 1`, the coefficient `γ⋆⁻¹ - 1` vanishes.
    rw [h1]
    simp
  -- From `(1 - γ⋆) ^ t ≤ 2 ε` and `log (1 / λ) ≤ 1 / λ - 1` for `λ = 1 - γ⋆ > 0`.
  have hzt := hπ.one_sub_absSpectralGap_pow_le_two_mul_tvToStationary (t := t) (.inr hγ1')
  have hlam : 0 < 1 - κ.absSpectralGap := sub_pos.2 hγ1'
  have hlog : Real.log (1 / (2 * ε)) ≤ t * Real.log (1 / (1 - κ.absSpectralGap)) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hlam t) (by linarith)
  have hlog' := Real.log_le_sub_one_of_pos (one_div_pos.2 hlam)
  have hcoef : 0 ≤ κ.absSpectralGap⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hγ).2 hγ1)
  calc (κ.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * ε))
      ≤ (κ.absSpectralGap⁻¹ - 1) * (t * (1 / (1 - κ.absSpectralGap) - 1)) :=
        mul_le_mul_of_nonneg_left
          (hlog.trans (mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg t))) hcoef
    _ = t := by
        field_simp [hγ.ne', hlam.ne']
        ring

end LowerBound

/-! ### The chi-squared bound for reversible chains -/

omit [Fintype S] [DecidableEq S] in
/-- For a Markov kernel reversible with respect to a probability measure `π` that charges every
state, the squared total variation distance after `t` steps from `x` is at most
`κ^(2t)(x, {x}) / π {x} - 1`. The right side is the chi-squared distance
`Σ_y (κ^t(x, {y}) - π {y}) ^ 2 / π {y}` from `κ^t(x, ·)` to `π`. -/
theorem IsReversible.tvDist_pow_apply_sq_le [Finite S] [IsMarkovKernel κ]
    [IsProbabilityMeasure π] (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) (x : S) (t : ℕ) :
    tvDist ((κ ^ t) x) π ^ 2 ≤ ((κ ^ (2 * t)) x).real {x} / π.real {x} - 1 := by
  classical
  have := Fintype.ofFinite S
  have hp (y : S) : 0 < π.real {y} := ENNReal.toReal_pos (hpos y).ne' (measure_ne_top _ _)
  refine (tvDist_sq_le_measureReal_univ_mul_sum_sq_div _ _ fun y => (hpos y).ne').trans_eq ?_
  -- Detailed balance for `κ ^ t` and the Chapman–Kolmogorov equation for `κ ^ (t + t)`.
  have hdb (y : S) : ((κ ^ t) x).real {y} / π.real {y} = ((κ ^ t) y).real {x} / π.real {x} := by
    rw [div_eq_div_iff (hp y).ne' (hp x).ne']
    have h := (hrev.pow t).measureReal_mul_transitionMatrix x y
    simp only [transitionMatrix_apply] at h
    linarith
  have hck : ((κ ^ (2 * t)) x).real {x} = ∑ y, ((κ ^ t) x).real {y} * ((κ ^ t) y).real {x} := by
    rw [← transitionMatrix_apply, two_mul, transitionMatrix_pow, _root_.pow_add, Matrix.mul_apply]
    simp only [← transitionMatrix_pow, transitionMatrix_apply]
  rw [probReal_univ, one_mul, hck, Finset.sum_div]
  calc ∑ y, (((κ ^ t) x).real {y} - π.real {y}) ^ 2 / π.real {y}
      = ∑ y, (((κ ^ t) x).real {y} * (((κ ^ t) x).real {y} / π.real {y}) -
          2 * ((κ ^ t) x).real {y} + π.real {y}) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        field_simp [(hp y).ne']
        ring
    _ = ∑ y, ((κ ^ t) x).real {y} * ((κ ^ t) y).real {x} / π.real {x} - 1 := by
        simp only [hdb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_div_assoc]
        ring

/-! ### Expansions in an eigenbasis

The results below use the spectral decomposition `Kernel.exists_orthonormal_eigenbasis` of a
reversible chain whose reversing law `π` charges every state: eigenfunctions `f j` of the transition
matrix `P`, orthonormal for `⟨g, h⟩_π = Σ_x g x h x π {x}`, with eigenvalues `l j`, such that
`κ^t(x, {y}) = π {y} Σ_j (l j) ^ t f j x f j y`, and `f j₀ = 1`, `l j₀ = 1` for some `j₀`. -/

section Eigenbasis

variable {l : S → ℝ} {f : S → S → ℝ}

/-- The completeness relation `Σ_j f j x f j y = [x = y] / π {x}`, which is the spectral
decomposition at time `0`. -/
private theorem sum_mul_eq_ite_of_pow_apply (hp : ∀ x, 0 < π.real {x})
    (hdec : ∀ (t : ℕ) (x y : S),
      ((κ ^ t) x).real {y} = π.real {y} * ∑ j, l j ^ t * f j x * f j y)
    (x y : S) : ∑ j, f j x * f j y = if x = y then (π.real {x})⁻¹ else 0 := by
  have h := hdec 0 x y
  simp only [pow_zero, one_apply, one_mul, Measure.dirac_real_apply, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply] at h
  split_ifs at h ⊢ with hxy
  · subst hxy
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)
  · exact (mul_eq_zero.1 h.symm).resolve_left (hp y).ne'

omit [MeasurableSingletonClass S] in
/-- Every function is a combination of the eigenfunctions, by completeness. -/
private theorem exists_eq_sum_mul (hp : ∀ x, 0 < π.real {x})
    (hcompl : ∀ x y, ∑ j, f j x * f j y = if x = y then (π.real {x})⁻¹ else 0) (g : S → ℝ) :
    ∃ a : S → ℝ, g = fun x => ∑ j, a j * f j x := by
  refine ⟨fun j => ∑ y, g y * f j y * π.real {y}, funext fun x => ?_⟩
  calc g x = ∑ y, g y * π.real {y} * ∑ j, f j y * f j x := by
        simp [hcompl, (hp x).ne']
    _ = ∑ j, (∑ y, g y * f j y * π.real {y}) * f j x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

omit [MeasurableSingletonClass S] in
/-- The inner product of two combinations of orthonormal eigenfunctions is the dot product of their
coefficients. -/
private theorem sum_sum_mul_mul_sum_mul
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0) (a b : S → ℝ) :
    ∑ x, (∑ i, a i * f i x) * (∑ j, b j * f j x) * π.real {x} = ∑ j, a j * b j := by
  calc ∑ x, (∑ i, a i * f i x) * (∑ j, b j * f j x) * π.real {x}
      = ∑ x, ∑ i, ∑ j, a i * b j * (f i x * f j x * π.real {x}) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * b j * ∑ x, f i x * f j x * π.real {x} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ j, a j * b j := by simp [horth]

/-- The variance of a combination of the eigenfunctions is the sum of the squares of its
coefficients off the constant eigenfunction `f j₀ = 1`. -/
private theorem variance_sum_mul [IsProbabilityMeasure π]
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0) {j₀ : S}
    (hf₀ : f j₀ = 1) (a : S → ℝ) :
    Var[fun x => ∑ j, a j * f j x; π] = ∑ j ∈ Finset.univ.erase j₀, a j ^ 2 := by
  set X : S → ℝ := fun x => ∑ j, a j * f j x
  have hmean : ∑ x, X x * π.real {x} = a j₀ := by
    simpa [X, Pi.single_apply, hf₀] using sum_sum_mul_mul_sum_mul horth a (Pi.single j₀ 1)
  have hsq : ∑ x, X x * X x * π.real {x} = ∑ j, a j * a j := sum_sum_mul_mul_sum_mul horth a a
  have hint : ∫ x, X x ∂π = a j₀ := by
    rw [integral_fintype Integrable.of_finite, ← hmean]
    simp [mul_comm]
  rw [TauCeti.variance_fintype, hint]
  calc ∑ x, π.real {x} * (X x - a j₀) ^ 2
      = ∑ x, X x * X x * π.real {x} - 2 * a j₀ * ∑ x, X x * π.real {x} +
          a j₀ ^ 2 * ∑ x, π.real {x} := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ j ∈ Finset.univ.erase j₀, a j ^ 2 := by
        rw [hsq, hmean, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [sq]
        ring

/-- A nonconstant eigenfunction `f i` has variance `1`. -/
private theorem variance_eigenfunction [IsProbabilityMeasure π]
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0) {j₀ i : S}
    (hf₀ : f j₀ = 1) (hi : i ≠ j₀) : Var[f i; π] = 1 := by
  have h := variance_sum_mul horth hf₀ (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  rw [h, Finset.sum_eq_single_of_mem i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    fun j _ hj => by simp [hj]]
  simp

omit [MeasurableSingletonClass S] in
/-- The transition matrix and its powers act diagonally on the coefficients of a combination of
the eigenfunctions. -/
private theorem transitionMatrix_pow_mulVec_sum_mul
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) (t : ℕ) (a : S → ℝ) :
    (κ.transitionMatrix ^ t) *ᵥ (fun x => ∑ j, a j * f j x) =
      fun x => ∑ j, l j ^ t * a j * f j x := by
  have h : (fun x => ∑ j, a j * f j x) = ∑ j, a j • f j := by
    funext x
    simp
  rw [h, Matrix.mulVec_sum]
  funext x
  simp [Matrix.mulVec_smul, Matrix.pow_mulVec_eq_pow_smul (heig _) t, mul_left_comm, mul_assoc]

omit [MeasurableSingletonClass S] in
/-- An eigenvalue `l j` lies in the real spectrum of the transition matrix. -/
private theorem eigenvalue_mem_spectrum
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) (j : S) :
    l j ∈ spectrum ℝ κ.transitionMatrix :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨f j, fun h => by simpa [h] using horth j j, heig j⟩

/-- For an irreducible chain, a nonconstant eigenfunction `f j` has an eigenvalue other than `1`,
since the only functions fixed by `P` are the constants. -/
private theorem eigenvalue_ne_one [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    [IsProbabilityMeasure π]
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) {j₀ j : S} (hf₀ : f j₀ = 1)
    (hj : j ≠ j₀) : l j ≠ 1 := by
  intro hl
  obtain ⟨c, hc⟩ := transitionMatrix_mulVec_eq_self_iff.1 (by rw [heig j, hl, one_smul])
  have h0 : c = 0 := by simpa [hc, hf₀, hj, ← Finset.mul_sum] using horth j j₀
  simpa [hc, h0] using horth j j

/-- For an irreducible chain, a nonconstant eigenfunction has an eigenvalue of modulus at most
`1 - γ⋆`. -/
private theorem abs_eigenvalue_le [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    [IsProbabilityMeasure π]
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) {j₀ j : S} (hf₀ : f j₀ = 1)
    (hj : j ≠ j₀) : |l j| ≤ 1 - κ.absSpectralGap :=
  abs_le_one_sub_absSpectralGap (eigenvalue_mem_spectrum horth heig j)
    (eigenvalue_ne_one horth heig hf₀ hj)

/-- Every complex eigenvalue of the transition matrix of a reversible chain is one of the `l j`:
the coefficients `Σ_x π {x} f j x v x` of an eigenvector `v` for `z` satisfy
`z c j = l j c j`, by detailed balance, and they determine `v` by completeness. -/
private theorem exists_eq_of_mem_spectrum (hrev : κ.IsReversible π) (hp : ∀ x, 0 < π.real {x})
    (hcompl : ∀ x y, ∑ j, f j x * f j y = if x = y then (π.real {x})⁻¹ else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) : ∃ j, z = l j := by
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  have hzv' (x : S) : z * v x = ∑ y, (κ.transitionMatrix x y : ℂ) * v y := by
    have h := congrFun hzv x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap] at h
    exact h.symm
  -- By detailed balance, `x ↦ π {x} f j x` is a left eigenvector of `P` for `l j`.
  have hleft (j y : S) :
      ∑ x, π.real {x} * f j x * κ.transitionMatrix x y = l j * (π.real {y} * f j y) := by
    have h := congrFun (heig j) y
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_left_comm, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    linear_combination f j x * hrev.measureReal_mul_transitionMatrix x y
  by_contra! hne
  have hc (j : S) : ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x = 0 := by
    have h : z * ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x =
        l j * ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x := by
      calc z * ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x
          = ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * ∑ y, (κ.transitionMatrix x y : ℂ) * v y := by
            simp only [Finset.mul_sum, ← hzv']
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ y, ((∑ x, π.real {x} * f j x * κ.transitionMatrix x y : ℝ) : ℂ) * v y := by
            simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
        _ = l j * ∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x := by
            simp only [hleft, Finset.mul_sum, Complex.ofReal_mul]
            exact Finset.sum_congr rfl fun y _ => by ring
    exact (mul_eq_zero.1 (by linear_combination h)).resolve_left (sub_ne_zero.2 (hne j))
  refine hv (funext fun y => ?_)
  have hδ (x : S) : π.real {x} * ∑ j, f j x * f j y = if x = y then 1 else 0 := by
    rw [hcompl]
    split_ifs
    · exact mul_inv_cancel₀ (hp x).ne'
    · exact mul_zero _
  calc v y = ∑ x, v x * ((π.real {x} * ∑ j, f j x * f j y : ℝ) : ℂ) := by
        simp [hδ, apply_ite]
    _ = ∑ j, (∑ x, ((π.real {x} * f j x : ℝ) : ℂ) * v x) * (f j y : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ = 0 := by simp only [hc, zero_mul, Finset.sum_const_zero]

/-- For an invariant law, the Dirichlet form of a combination of the eigenfunctions is
`Σ_{j ≠ j₀} (1 - l j) (a j) ^ 2`. -/
private theorem dirichletForm_sum_mul [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π)
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) {j₀ : S} (hl₀ : l j₀ = 1) (a : S → ℝ) :
    κ.dirichletForm π (fun x => ∑ j, a j * f j x) =
      ∑ j ∈ Finset.univ.erase j₀, (1 - l j) * a j ^ 2 := by
  have hP := transitionMatrix_pow_mulVec_sum_mul heig 1 a
  simp only [pow_one] at hP
  rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, hP, sum_sum_mul_mul_sum_mul horth,
    sum_sum_mul_mul_sum_mul horth, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hl₀]
  simp only [one_mul, sub_self, zero_add]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- In an eigenbasis of a chain with invariant law `π`, the spectral gap is `1 - l j₁`, where
`l j₁` is the largest eigenvalue of a nonconstant eigenfunction. -/
private theorem spectralGap_eq_one_sub [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hp : ∀ x, 0 < π.real {x})
    (horth : ∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0)
    (heig : ∀ j, κ.transitionMatrix *ᵥ f j = l j • f j)
    (hcompl : ∀ x y, ∑ j, f j x * f j y = if x = y then (π.real {x})⁻¹ else 0) {j₀ j₁ : S}
    (hl₀ : l j₀ = 1) (hf₀ : f j₀ = 1) (hj₁ : j₁ ≠ j₀) (hmax : ∀ j ≠ j₀, l j ≤ l j₁) :
    κ.spectralGap π = 1 - l j₁ := by
  have hvar₁ : Var[f j₁; π] = 1 := variance_eigenfunction horth hf₀ hj₁
  refine le_antisymm ?_ (le_spectralGap ⟨f j₁, by simp [hvar₁]⟩ fun g hg => ?_)
  · -- The eigenfunction `f j₁` has Rayleigh quotient `1 - l j₁`.
    have hf₁ : (fun x => ∑ j, (Pi.single j₁ 1 : S → ℝ) j * f j x) = f j₁ := by
      funext x
      simp [Pi.single_apply]
    have hE : κ.dirichletForm π (f j₁) = 1 - l j₁ := by
      rw [← hf₁, dirichletForm_sum_mul hπ horth heig hl₀,
        Finset.sum_eq_single_of_mem j₁ (Finset.mem_erase.2 ⟨hj₁, Finset.mem_univ j₁⟩)
          fun j _ hj => by simp [hj]]
      simp
    simpa [hvar₁, hE] using
      spectralGap_le_dirichletForm_div_variance (κ := κ) (π := π) (f := f j₁) (by simp [hvar₁])
  · -- Every Rayleigh quotient is at least `1 - l j₁`.
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul hp hcompl g
    rw [le_div_iff₀ ((variance_nonneg _ _).lt_of_ne' hg), variance_sum_mul horth hf₀,
      dirichletForm_sum_mul hπ horth heig hl₀, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (by linarith [hmax j (Finset.ne_of_mem_erase hj)]) (sq_nonneg _)

end Eigenbasis

/-! ### Spectral bounds for reversible chains -/

section Reversible

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

/-- Every complex eigenvalue of the transition matrix of a Markov kernel, reversible with respect
to a probability measure that charges every state, is real: the spectrum of the complexified
transition matrix is the image of its real spectrum. -/
theorem IsReversible.spectrum_map_algebraMap_eq_image (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) :
    spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) =
      algebraMap ℝ ℂ '' spectrum ℝ κ.transitionMatrix := by
  have hp (x : S) : 0 < π.real {x} := ENNReal.toReal_pos (hpos x).ne' (measure_ne_top _ _)
  obtain ⟨l, f, -, horth, heig, hdec, -⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · obtain ⟨j, rfl⟩ :=
      exists_eq_of_mem_spectrum hrev hp (sum_mul_eq_ite_of_pow_apply hp hdec) heig hz
    exact ⟨l j, eigenvalue_mem_spectrum horth heig j, congrFun Complex.coe_algebraMap _⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact Matrix.algebraMap_mem_spectrum_map_iff.2 hr

variable [IsIrreducible Measure.count κ]

/-- **Variance contraction.** For an irreducible Markov kernel reversible with respect to a
probability measure `π`, `Var_π (P ^ t g) ≤ (1 - γ⋆) ^ (2 t) Var_π g` for every function `g`. -/
theorem IsReversible.variance_pow_mulVec_le (hrev : κ.IsReversible π) (g : S → ℝ) (t : ℕ) :
    Var[(κ.transitionMatrix ^ t) *ᵥ g; π] ≤ (1 - κ.absSpectralGap) ^ (2 * t) * Var[g; π] := by
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos
  obtain ⟨l, f, -, horth, heig, hdec, j₀, -, hf₀⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  obtain ⟨a, rfl⟩ := exists_eq_sum_mul hp (sum_mul_eq_ite_of_pow_apply hp hdec) g
  rw [transitionMatrix_pow_mulVec_sum_mul heig, variance_sum_mul horth hf₀,
    variance_sum_mul horth hf₀, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_pow, pow_mul', ← sq_abs (l j ^ t), abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) t)
    (pow_le_pow_left₀ (abs_nonneg _)
      (abs_eigenvalue_le horth heig hf₀ (Finset.ne_of_mem_erase hj)) t) 2) (sq_nonneg _)

/-- The variance contraction `Kernel.IsReversible.variance_pow_mulVec_le` is sharp: on at least
two states, an eigenfunction for an eigenvalue of modulus `1 - γ⋆` has nonzero variance and
`Var_π (P ^ t g) = (1 - γ⋆) ^ (2 t) Var_π g` for every `t`. -/
theorem IsReversible.exists_variance_pow_mulVec_eq [Nontrivial S] (hrev : κ.IsReversible π) :
    ∃ g : S → ℝ, Var[g; π] ≠ 0 ∧ ∀ t : ℕ,
      Var[(κ.transitionMatrix ^ t) *ᵥ g; π] = (1 - κ.absSpectralGap) ^ (2 * t) * Var[g; π] := by
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos
  obtain ⟨l, f, -, horth, heig, hdec, j₀, hl₀, hf₀⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  -- Some eigenvalue other than `1` has modulus `1 - γ⋆`; it is an `l j₁` with `j₁ ≠ j₀`.
  obtain ⟨j, hj⟩ := exists_ne j₀
  obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap
    ⟨_, Matrix.algebraMap_mem_spectrum_map_iff.2 (eigenvalue_mem_spectrum horth heig j),
      by simpa using eigenvalue_ne_one horth heig hf₀ hj⟩
  obtain ⟨j₁, rfl⟩ :=
    exists_eq_of_mem_spectrum hrev hp (sum_mul_eq_ite_of_pow_apply hp hdec) heig hz
  have hj₁ : j₁ ≠ j₀ := fun h => hz1 (by simp [h, hl₀])
  have hvar₁ := variance_eigenfunction horth hf₀ hj₁
  refine ⟨f j₁, by simp [hvar₁], fun t => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  rw [Matrix.pow_mulVec_eq_pow_smul (heig j₁) t, variance_smul, hvar₁, ← hnorm, pow_mul',
    ← abs_pow, sq_abs]

/-- **Pointwise spectral bound.** For an irreducible Markov kernel reversible with respect to a
probability measure `π`, the `t`-step transition probabilities satisfy
`|κ^t(x, {y}) / π {y} - 1| ≤ (1 - γ⋆) ^ t / √(π {x} π {y})`. -/
theorem IsReversible.abs_measureReal_pow_apply_div_sub_one_le (hrev : κ.IsReversible π) (t : ℕ)
    (x y : S) :
    |((κ ^ t) x).real {y} / π.real {y} - 1| ≤
      (1 - κ.absSpectralGap) ^ t / √(π.real {x} * π.real {y}) := by
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos
  obtain ⟨l, f, -, horth, heig, hdec, j₀, hl₀, hf₀⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  have hsq (z : S) : ∑ j, f j z ^ 2 = (π.real {z})⁻¹ := by
    simpa [sq] using sum_mul_eq_ite_of_pow_apply hp hdec z z
  have hlam : 0 ≤ 1 - κ.absSpectralGap := sub_nonneg.2 absSpectralGap_le_one
  -- Remove the constant eigenfunction from the spectral decomposition.
  have hexp : ((κ ^ t) x).real {y} / π.real {y} - 1 =
      ∑ j ∈ Finset.univ.erase j₀, l j ^ t * f j x * f j y := by
    rw [hdec, mul_div_cancel_left₀ _ (hp y).ne', ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      hl₀, hf₀]
    simp
  rw [hexp]
  calc |∑ j ∈ Finset.univ.erase j₀, l j ^ t * f j x * f j y|
      ≤ ∑ j ∈ Finset.univ.erase j₀, (1 - κ.absSpectralGap) ^ t * (|f j x| * |f j y|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_mul, abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          (abs_eigenvalue_le horth heig hf₀ (Finset.ne_of_mem_erase hj)) t) (by positivity)
    _ ≤ (1 - κ.absSpectralGap) ^ t * ∑ j, |f j x| * |f j y| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ => by positivity) (pow_nonneg hlam t)
    _ ≤ (1 - κ.absSpectralGap) ^ t * (√(∑ j, f j x ^ 2) * √(∑ j, f j y ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam t)
        simpa only [sq_abs] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |f j x|) (fun j => |f j y|)
    _ = (1 - κ.absSpectralGap) ^ t / √(π.real {x} * π.real {y}) := by
        rw [hsq, hsq, Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul (hp x).le, div_eq_mul_inv,
          mul_inv]

/-- **Spectral upper bound on the distance to stationarity.** For an irreducible Markov kernel
reversible with respect to a probability measure `π`,
`d(t) ≤ (1 - γ⋆) ^ t / (2 √π_min)`, where `π_min = ⨅ x, π {x}` is the least mass of a state. -/
theorem IsReversible.tvToStationary_le_one_sub_absSpectralGap_pow_div (hrev : κ.IsReversible π)
    (t : ℕ) : κ.tvToStationary π t ≤ (1 - κ.absSpectralGap) ^ t / (2 * √(⨅ x, π.real {x})) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos
  have hlamt : 0 ≤ (1 - κ.absSpectralGap) ^ t := pow_nonneg (sub_nonneg.2 absSpectralGap_le_one) t
  have hm : 0 < ⨅ x, π.real {x} := Finite.lt_ciInf_iff.2 hp
  refine tvToStationary_le_iff.2 fun x => ?_
  -- Combine the chi-squared bound with the pointwise bound at time `2 t` at `(x, x)`.
  have h2 : ((κ ^ (2 * t)) x).real {x} / π.real {x} - 1 ≤
      ((1 - κ.absSpectralGap) ^ t) ^ 2 / π.real {x} := by
    have h := (le_abs_self _).trans (hrev.abs_measureReal_pow_apply_div_sub_one_le (2 * t) x x)
    rwa [Real.sqrt_mul_self (hp x).le, pow_mul' (1 - κ.absSpectralGap)] at h
  have h3 : tvDist ((κ ^ t) x) π ≤ (1 - κ.absSpectralGap) ^ t / √(π.real {x}) := by
    rw [← Real.sqrt_sq hlamt, ← Real.sqrt_div' _ (hp x).le]
    exact Real.le_sqrt_of_sq_le ((hrev.tvDist_pow_apply_sq_le hpos x t).trans h2)
  calc tvDist ((κ ^ t) x) π / 2 ≤ (1 - κ.absSpectralGap) ^ t / √(π.real {x}) / 2 := by
        gcongr
    _ ≤ (1 - κ.absSpectralGap) ^ t / (2 * √(⨅ x, π.real {x})) := by
        rw [div_div, mul_comm (√(π.real {x}))]
        exact div_le_div_of_nonneg_left hlamt (by positivity)
          (by gcongr; exact ciInf_le (Set.finite_range _).bddBelow x)

/-- **Spectral upper bound on the mixing time.** For an irreducible Markov kernel reversible with
respect to a probability measure `π` with a positive absolute spectral gap `γ⋆`, and `ε > 0`,
`t_mix(ε) ≤ ⌈t_rel (log (1 / π_min) / 2 + log (1 / (2 ε)))⌉₊`, where `t_rel = γ⋆⁻¹` is the
relaxation time and `π_min = ⨅ x, π {x}`. -/
theorem IsReversible.mixingTime_le_ceil_inv_absSpectralGap_mul (hrev : κ.IsReversible π)
    (hγ : 0 < κ.absSpectralGap) {ε : ℝ} (hε : 0 < ε) :
    κ.mixingTime π ε ≤
      ⌈κ.absSpectralGap⁻¹ * (Real.log (⨅ x, π.real {x})⁻¹ / 2 + Real.log (2 * ε)⁻¹)⌉₊ := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have hm : 0 < ⨅ x, π.real {x} := Finite.lt_ciInf_iff.2 hrev.invariant.measureReal_singleton_pos
  set m := ⨅ x, π.real {x}
  set b := Real.log m⁻¹ / 2 + Real.log (2 * ε)⁻¹
  set T := ⌈κ.absSpectralGap⁻¹ * b⌉₊
  refine mixingTime_le_of_tvToStationary_le
    ((hrev.tvToStationary_le_one_sub_absSpectralGap_pow_div T).trans ?_)
  -- `(1 - γ⋆) ^ T ≤ exp (-γ⋆ T) ≤ exp (-b) = 2 ε √π_min`.
  have hbT : b ≤ κ.absSpectralGap * T := (inv_mul_le_iff₀ hγ).1 (Nat.le_ceil _)
  have h1 : (1 - κ.absSpectralGap) ^ T ≤ Real.exp (-b) := by
    calc (1 - κ.absSpectralGap) ^ T ≤ Real.exp (-κ.absSpectralGap) ^ T :=
          pow_le_pow_left₀ (sub_nonneg.2 absSpectralGap_le_one)
            (by linarith [Real.add_one_le_exp (-κ.absSpectralGap)]) T
      _ = Real.exp (-(κ.absSpectralGap * T)) := by
          rw [← Real.exp_natCast_mul]
          ring_nf
      _ ≤ Real.exp (-b) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-b) = √m * (2 * ε) := by
    have hsqrt : Real.exp (Real.log m / 2) = √m := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm, div_eq_mul_one_div]
    rw [show -b = Real.log m / 2 + Real.log (2 * ε) by simp only [b, Real.log_inv]; ring,
      Real.exp_add, hsqrt, Real.exp_log (by positivity)]
  calc (1 - κ.absSpectralGap) ^ T / (2 * √m) ≤ √m * (2 * ε) / (2 * √m) := by
        gcongr
        exact h1.trans h2.le
    _ = ε := by
        field_simp [(Real.sqrt_pos.2 hm).ne']

/-- For `ε > 0`, the spectral upper bound on the mixing time also gives
`t_mix(ε) ≤ ⌊t_rel log (1 / (ε π_min))⌋₊`, where `t_rel = γ⋆⁻¹`, `π_min = ⨅ x, π {x}` and `⌊·⌋₊` is
the natural floor, which is `0` on negative reals. When `ε π_min ≤ 1`, in particular for `ε ≤ 1`
since `π_min ≤ 1`, the logarithm is nonnegative, the floor is at most the real number, and this is
the bound `t_mix(ε) ≤ t_rel log (1 / (ε π_min))` of the book of Levin and Peres. When
`ε π_min > 1` the logarithm is negative, the floor is `0`, the real bound can fail (on one state
the mixing time is `0` and the logarithm is negative), and the statement says only that the mixing
time is `0`. Separately, `ProbabilityTheory.Kernel.mixingTime_eq_zero_of_one_le` gives mixing time
`0` for every `ε ≥ 1`. -/
theorem IsReversible.mixingTime_le_floor_inv_absSpectralGap_mul_log (hrev : κ.IsReversible π)
    (hγ : 0 < κ.absSpectralGap) {ε : ℝ} (hε : 0 < ε) :
    κ.mixingTime π ε ≤ ⌊κ.absSpectralGap⁻¹ * Real.log (ε * ⨅ x, π.real {x})⁻¹⌋₊ := by
  -- For `ε ≥ 1` or on a single state, the mixing time is `0`.
  rcases le_or_gt 1 ε with hε1 | hε1
  · rw [mixingTime_eq_zero_of_one_le hε1]
    exact zero_le
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : κ.mixingTime π ε ≤ (0 : ℕ) := mixingTime_le_of_tvToStationary_le (by simp [hε.le])
    exact h0.trans (Nat.cast_le.2 (Nat.zero_le _))
  have hp := hrev.invariant.measureReal_singleton_pos
  refine (hrev.mixingTime_le_ceil_inv_absSpectralGap_mul hγ hε).trans
    (Nat.cast_le.2 (Nat.le_floor ?_))
  set m := ⨅ x, π.real {x}
  have hm : 0 < m := Finite.lt_ciInf_iff.2 hp
  -- On two states `x ≠ y`, `π_min ≤ (π {x} + π {y}) / 2 ≤ 1 / 2`.
  have hm2 : m ≤ 1 / 2 := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    have h := (measureReal_union (μ := π) (Set.disjoint_singleton.2 hxy)
      (measurableSet_singleton y)).symm.trans_le measureReal_le_one
    linarith [ciInf_le (Set.finite_range fun x => π.real {x}).bddBelow x,
      ciInf_le (Set.finite_range fun x => π.real {x}).bddBelow y]
  have hinv : 1 ≤ κ.absSpectralGap⁻¹ := (one_le_inv₀ hγ).2 absSpectralGap_le_one
  have hlog2 : Real.log 2 ≤ Real.log m⁻¹ :=
    Real.log_le_log two_pos (by rw [le_inv_comm₀ two_pos hm]; linarith)
  have hlogεm : 0 ≤ Real.log (ε * m)⁻¹ :=
    Real.log_nonneg (one_le_inv₀ (by positivity) |>.2 (by nlinarith [hε1.le]))
  -- The ceiling adds at most `1 ≤ t_rel (log (1 / π_min) / 2 + log 2)`.
  have hkey : κ.absSpectralGap⁻¹ * (Real.log m⁻¹ / 2 + Real.log (2 * ε)⁻¹) + 1 ≤
      κ.absSpectralGap⁻¹ * Real.log (ε * m)⁻¹ := by
    have hsplit : Real.log (ε * m)⁻¹ =
        Real.log m⁻¹ / 2 + Real.log (2 * ε)⁻¹ + (Real.log m⁻¹ / 2 + Real.log 2) := by
      rw [Real.log_inv, Real.log_inv, Real.log_inv, Real.log_mul hε.ne' hm.ne',
        Real.log_mul two_ne_zero hε.ne']
      ring
    have h1 : 1 ≤ Real.log m⁻¹ / 2 + Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [hsplit, mul_add]
    nlinarith
  rcases le_or_gt (κ.absSpectralGap⁻¹ * (Real.log m⁻¹ / 2 + Real.log (2 * ε)⁻¹)) 0 with h | h
  · rw [Nat.ceil_eq_zero.2 h, Nat.cast_zero]
    positivity
  · exact (Nat.ceil_lt_add_one h.le).le.trans hkey

/-- For an irreducible Markov kernel reversible with respect to a probability measure `π`, on at
least two states, `1 - γ` is the greatest real eigenvalue of the transition matrix other than `1`,
where `γ = Kernel.spectralGap κ π` is the spectral gap. -/
theorem IsReversible.isGreatest_spectrum_diff_one [Nontrivial S] (hrev : κ.IsReversible π) :
    IsGreatest (spectrum ℝ κ.transitionMatrix \ {1}) (1 - κ.spectralGap π) := by
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos
  obtain ⟨l, f, -, horth, heig, hdec, j₀, hl₀, hf₀⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  have hcompl := sum_mul_eq_ite_of_pow_apply hp hdec
  obtain ⟨j, hj⟩ := exists_ne j₀
  obtain ⟨j₁, hj₁, hmax⟩ := Finset.exists_max_image (Finset.univ.erase j₀) l
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
  have hj₁₀ : j₁ ≠ j₀ := Finset.ne_of_mem_erase hj₁
  have hmax' (i : S) (hi : i ≠ j₀) : l i ≤ l j₁ :=
    hmax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  rw [spectralGap_eq_one_sub hrev.invariant hp horth heig hcompl hl₀ hf₀ hj₁₀ hmax',
    sub_sub_cancel]
  refine ⟨⟨eigenvalue_mem_spectrum horth heig j₁, eigenvalue_ne_one horth heig hf₀ hj₁₀⟩, ?_⟩
  rintro r ⟨hr, hr1⟩
  obtain ⟨i, hi⟩ :=
    exists_eq_of_mem_spectrum hrev hp hcompl heig (Matrix.algebraMap_mem_spectrum_map_iff.2 hr)
  rw [Complex.coe_algebraMap, Complex.ofReal_inj] at hi
  subst hi
  exact hmax' i fun h => hr1 (Set.mem_singleton_iff.2 (by rw [h, hl₀]))

/-- For an irreducible Markov kernel reversible with respect to a probability measure `π`, on at
least two states, the lazy chain has absolute spectral gap `γ / 2`, where
`γ = Kernel.spectralGap κ π`: its eigenvalues `(1 + r) / 2` are nonnegative. -/
theorem IsReversible.absSpectralGap_lazyKernel [Nontrivial S] (hrev : κ.IsReversible π) :
    (lazyKernel κ).absSpectralGap = κ.spectralGap π / 2 := by
  have hpos := hrev.invariant.apply_singleton_pos
  -- The real spectrum of the lazy chain is the image of that of `κ` under `r ↦ (1 + r) / 2`.
  have hlazy (r : ℝ) : r ∈ spectrum ℝ (lazyKernel κ).transitionMatrix ↔
      2 * r - 1 ∈ spectrum ℝ κ.transitionMatrix := by
    simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, transitionMatrix_lazyKernel,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    constructor <;> intro h <;> funext x <;> have := congrFun h x <;>
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢ <;> linarith
  have hspec := (isReversible_lazyKernel_iff.2 hrev).spectrum_map_algebraMap_eq_image hpos
  obtain ⟨⟨hmem, hmem1⟩, hub⟩ := hrev.isGreatest_spectrum_diff_one
  have hγ2 : κ.spectralGap π ≤ 2 := hrev.invariant.spectralGap_le_two
  have hγ0 : κ.spectralGap π ≠ 0 := fun h => hmem1 (by simp [h])
  -- The eigenvalue `(2 - γ) / 2` of the lazy chain has the largest modulus other than `1`.
  set z₀ : ℂ := algebraMap ℝ ℂ ((2 - κ.spectralGap π) / 2)
  have hz₀ : z₀ ∈ spectrum ℂ ((lazyKernel κ).transitionMatrix.map (algebraMap ℝ ℂ)) := by
    rw [hspec]
    exact ⟨_, (hlazy _).2 (by convert hmem using 1; ring), rfl⟩
  have hz₀1 : z₀ ≠ 1 := by
    simp only [z₀, ne_eq, map_eq_one_iff _ (algebraMap ℝ ℂ).injective]
    intro h
    exact hγ0 (by linarith)
  have hle := norm_le_one_sub_absSpectralGap hz₀ hz₀1
  obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap ⟨z₀, hz₀, hz₀1⟩
  rw [hspec] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hr' := (hlazy r).1 hr
  have hr1 : 2 * r - 1 ≠ 1 := fun h => hz1 (by rw [show r = 1 by linarith, map_one])
  have hrle : 2 * r - 1 ≤ 1 - κ.spectralGap π := hub ⟨hr', hr1⟩
  have hrge : -1 ≤ 2 * r - 1 := (abs_le.1 ((abs_le_one_sub_absSpectralGap hr' hr1).trans
    (by linarith [absSpectralGap_nonneg (κ := κ)]))).1
  simp only [z₀, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at hle hnorm
  rw [abs_of_nonneg (by linarith)] at hle hnorm
  linarith

end Reversible

end ProbabilityTheory.Kernel
