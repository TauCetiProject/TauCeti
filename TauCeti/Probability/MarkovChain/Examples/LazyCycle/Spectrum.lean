/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.Bottleneck
public import TauCeti.Probability.MarkovChain.DirichletForm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Induction
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.RelaxationTime

/-!
# The spectrum and the bottleneck of the lazy walk on the cycle

The transition matrix of the lazy walk `cycleWalk n p` on `ZMod n` is a circulant matrix, so it is
diagonalized by the characters of `ZMod n`. Its eigenvalues are the numbers
`(1 + cos θ) / 2 + i (2p - 1) sin θ / 2` with `θ = 2πk/n`, `0 ≤ k < n`. They lie on the ellipse with
centre `1/2` and half-axes `1/2` and `|2p - 1| / 2`. Without drift, for `p = 1/2`, they are the real
numbers `(1 + cos (2πk/n)) / 2`.

Two spectral gaps come out of this. The absolute spectral gap `γ⋆ = 1 - max {|λ| : λ ≠ 1}` depends
on the drift, and is read off at `k = 1`. The spectral gap `γ` of the Dirichlet form does not: the
Dirichlet form of the walk is `(1/4n) ∑_x (f(x) - f(x+1))²` for every `p`, so
`γ = (1 - cos (2π/n)) / 2` for every `p`. Similarly the bottleneck ratio is
`Φ⋆ = 1 / (2 ⌊n/2⌋)` for every drift: a proper nonempty set of states has at least two boundary
edges, and an arc has exactly two. For even `n` this is `1/n`.

Since `γ⋆ ≤ π² / n²`, the mixing time of the walk is at least of the order `n²` for every drift, the
order of the upper bound `t_mix(1/4) ≤ n²` of `TauCeti.Probability.mixingTime_cycleWalk_le`.

## Main statements

* `TauCeti.Probability.transitionMatrix_cycleWalk`: the transition matrix is circulant.
* `TauCeti.Probability.isIrreducible_cycleWalk`: the walk is irreducible, for every drift.
* `TauCeti.Probability.spectrum_map_transitionMatrix_cycleWalk`: the complex spectrum.
* `TauCeti.Probability.spectrum_transitionMatrix_cycleWalk`: without drift, the spectrum is
  `{(1 + cos (2πk/n)) / 2 : 0 ≤ k < n}`.
* `TauCeti.Probability.spectrum_transitionMatrix_cycleWalk_of_ne`: with a drift, the only possible
  real eigenvalue other than `1` is `0`, which occurs exactly when `n` is even.
* `TauCeti.Probability.absSpectralGap_cycleWalk`: the absolute spectral gap, for `n ≥ 2`.
* `TauCeti.Probability.dirichletForm_cycleWalk`: the Dirichlet form.
* `TauCeti.Probability.spectralGap_cycleWalk`: `γ = (1 - cos (2π/n)) / 2`, for every drift.
* `TauCeti.Probability.bottleneckRatio_cycleWalk`: `Φ⋆ = 1 / (2 ⌊n/2⌋)`, for every drift, and
  `TauCeti.Probability.bottleneckRatio_cycleWalk_of_even`: `Φ⋆ = 1/n` for even `n`.
* `TauCeti.Probability.ceil_mul_log_le_mixingTime_cycleWalk`:
  `t_mix(ε) ≥ ⌈(n²/π² - 1) log (1/(2ε))⌉₊` for `ε ≤ 1/2`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 12.3.1 and Example 13.12.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Matrix
open Real (cos sin)
open scoped ENNReal NNReal Real

namespace TauCeti.Probability

variable {n : ℕ} [NeZero n]

/-! ### The transition matrix -/

/-- The transition matrix of the lazy walk on the cycle is circulant: its entry at `(x, y)` depends
only on `x - y`. -/
theorem transitionMatrix_cycleWalk (p : I) :
    (cycleWalk n p).transitionMatrix = circulant
      (Pi.single 0 2⁻¹ + Pi.single (-1) (p / 2 : ℝ) + Pi.single 1 ((1 - p) / 2 : ℝ)) := by
  ext x y
  have h₀ : x - y = 0 ↔ x = y := sub_eq_zero
  have h₁ : x - y = -1 ↔ x + 1 = y := by constructor <;> intro h <;> linear_combination h
  have h₂ : x - y = 1 ↔ x - 1 = y := by constructor <;> intro h <;> linear_combination h
  rw [Kernel.transitionMatrix_apply, measureReal_def, cycleWalk_apply_singleton,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [circulant_apply, Pi.add_apply, Pi.single_apply, h₀, h₁, h₂, apply_ite ENNReal.toReal,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_zero,
    ENNReal.coe_toReal, coe_toNNReal, coe_symm_eq, inv_mul_eq_div]

/-- One step of the lazy walk on the cycle averages a function over the states `x`, `x + 1` and
`x - 1` with weights `1/2`, `p/2` and `(1 - p)/2`. -/
theorem transitionMatrix_cycleWalk_mulVec (p : I) (f : ZMod n → ℝ) :
    (cycleWalk n p).transitionMatrix *ᵥ f =
      fun x ↦ (f x + p * f (x + 1) + (1 - p) * f (x - 1)) / 2 := by
  ext x
  have hsingle (s : ZMod n) (c : ℝ) : (circulant (Pi.single s c) *ᵥ f) x = c * f (x - s) := by
    simp [mulVec, dotProduct, Pi.single_apply, sub_eq_iff_comm (a := x) (c := s)]
  rw [transitionMatrix_cycleWalk, circulant_add, circulant_add, add_mulVec, add_mulVec]
  simp only [Pi.add_apply, hsingle, sub_zero, sub_neg_eq_add]
  ring

/-- The lazy walk on the cycle is irreducible, for every drift: it can go once around the cycle in
at least one of the two directions. -/
instance isIrreducible_cycleWalk (p : I) :
    Kernel.IsIrreducible Measure.count (cycleWalk n p) := by
  -- A step `s = ± 1` that is taken with positive probability from every state is enough.
  suffices h : ∃ s : ZMod n, (s = 1 ∨ s = -1) ∧ ∀ x, (cycleWalk n p).Reaches x (x + s) by
    obtain ⟨s, hs, hstep⟩ := h
    refine Kernel.isIrreducible_count_iff_forall_reaches.2 fun x y ↦ ?_
    have hk (k : ZMod n) : (cycleWalk n p).Reaches x (x + k * s) :=
      k.induction_on (by simp) fun i hi ↦ by
        simpa only [add_mul, one_mul, add_assoc] using hi.trans (hstep (x + i * s))
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    simpa [mul_assoc, hss] using hk ((y - x) * s)
  rcases (nonneg p).lt_or_eq with hp | hp
  · refine ⟨1, .inl rfl, fun x ↦ Kernel.reaches_of_pos ?_⟩
    have hp' : 0 < toNNReal p := by rwa [← NNReal.coe_pos, coe_toNNReal]
    rw [cycleWalk_apply_singleton]
    simp [hp']
  · refine ⟨-1, .inr rfl, fun x ↦ Kernel.reaches_of_pos ?_⟩
    have hp' : 0 < toNNReal (σ p) := by
      rw [← NNReal.coe_pos, coe_toNNReal, coe_symm_eq, ← hp, sub_zero]
      exact one_pos
    rw [cycleWalk_apply_singleton]
    simp [hp', sub_eq_add_neg]

/-! ### The spectrum -/

/-- **The spectrum of the lazy walk on the cycle.** The complex eigenvalues of the transition
matrix are `(1 + cos θ) / 2 + i (2p - 1) sin θ / 2` with `θ = 2πk/n`, for `0 ≤ k < n`. -/
theorem spectrum_map_transitionMatrix_cycleWalk (p : I) :
    spectrum ℂ ((cycleWalk n p).transitionMatrix.map (algebraMap ℝ ℂ)) =
      Set.range fun k : Fin n ↦ (((1 + cos (2 * π * k / n)) / 2 : ℝ) : ℂ) +
        (((2 * p - 1) * sin (2 * π * k / n) / 2 : ℝ) : ℂ) * Complex.I := by
  have hsingle (s : ZMod n) (c : ℝ) :
      (fun x ↦ algebraMap ℝ ℂ ((Pi.single s c : ZMod n → ℝ) x)) = Pi.single s (c : ℂ) := by
    ext x
    by_cases h : x = s <;> simp [h]
  have hdft (k : ZMod n) :
      ZMod.dft (fun x ↦ algebraMap ℝ ℂ ((Pi.single 0 2⁻¹ + Pi.single (-1) (p / 2 : ℝ) +
        Pi.single 1 ((1 - p) / 2 : ℝ) : ZMod n → ℝ) x)) k =
      (((1 + cos (2 * π * k.val / n)) / 2 : ℝ) : ℂ) +
        (((2 * p - 1) * sin (2 * π * k.val / n) / 2 : ℝ) : ℂ) * Complex.I := by
    set θ : ℝ := 2 * π * k.val / n with hθ
    -- The character of index `k` takes the value `exp (i θ)` at `1`.
    have hexp : ZMod.stdAddChar k = Complex.exp (θ * Complex.I) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, hθ]
      congr 1
      push_cast
      ring
    have hexp' : ZMod.stdAddChar (-k) = Complex.cos θ - Complex.sin θ * Complex.I := by
      rw [AddChar.map_neg_eq_inv, hexp, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
    rw [Complex.exp_mul_I] at hexp
    simp only [Pi.add_apply, map_add]
    rw [← Pi.add_def, ← Pi.add_def, hsingle, hsingle, hsingle, map_add, map_add, dft_single,
      dft_single, dft_single]
    simp only [Pi.add_apply, zero_mul, neg_mul, one_mul, neg_neg, neg_zero, AddChar.map_zero_eq_one,
      hexp, hexp', smul_eq_mul]
    push_cast
    ring
  rw [transitionMatrix_cycleWalk, map_circulant, spectrum_circulant]
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.val, k.val_lt⟩, (hdft k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℕ), ?_⟩
    rw [hdft, ZMod.val_natCast_of_lt k.is_lt]

/-- **The spectrum of the driftless lazy walk on the cycle.** For `p = 1/2` the eigenvalues of the
transition matrix are the real numbers `(1 + cos (2πk/n)) / 2`, for `0 ≤ k < n`. -/
theorem spectrum_transitionMatrix_cycleWalk {p : I} (hp : (p : ℝ) = 2⁻¹) :
    spectrum ℝ (cycleWalk n p).transitionMatrix =
      Set.range fun k : Fin n ↦ (1 + cos (2 * π * k / n)) / 2 := by
  ext r
  rw [← Matrix.algebraMap_mem_spectrum_map_iff (L := ℂ), spectrum_map_transitionMatrix_cycleWalk,
    hp]
  simp [-Complex.ofReal_div, -Complex.ofReal_add, -Complex.ofReal_cos]

/-- The real eigenvalues of the lazy walk on the cycle with a drift, that is for `p ≠ 1/2`: the
number `1`, and also `0` if the cycle has even length. -/
theorem spectrum_transitionMatrix_cycleWalk_of_ne {p : I} (hp : (p : ℝ) ≠ 2⁻¹) :
    spectrum ℝ (cycleWalk n p).transitionMatrix = {r | r = 1 ∨ Even n ∧ r = 0} := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hq : 2 * (p : ℝ) - 1 ≠ 0 := fun h ↦ hp (by linarith)
  ext r
  rw [← Matrix.algebraMap_mem_spectrum_map_iff (L := ℂ), spectrum_map_transitionMatrix_cycleWalk]
  simp only [Set.mem_range, Set.mem_ofPred_eq, Complex.coe_algebraMap, Complex.ext_iff,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
  constructor
  · rintro ⟨k, rfl, hk⟩
    -- The eigenvalue is real only if `sin (2πk/n) = 0`, that is if `k = 0` or `2 k = n`.
    have hsin : sin (2 * π * k / n) = 0 := by simpa [hq] using hk
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
    have hmk : m * n = 2 * (k : ℕ) := by
      rw [eq_div_iff hn] at hm
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero
        (by linear_combination hm : (m * n : ℝ) * π = (2 * (k : ℕ) : ℝ) * π)
    have hk' : (k : ℤ) < n := by exact_mod_cast k.is_lt
    have hm₀ : 0 ≤ m := by nlinarith
    have hm₂ : m < 2 := by nlinarith
    rw [← hm]
    interval_cases m
    · exact .inl (by norm_num)
    · refine .inr ⟨⟨k, by omega⟩, by norm_num⟩
  · rintro (rfl | ⟨⟨m, hm⟩, rfl⟩)
    · exact ⟨⟨0, NeZero.pos n⟩, by simp, by simp⟩
    · have hm₀ : (m : ℝ) ≠ 0 := by
        intro h
        have : m = 0 := by exact_mod_cast h
        exact NeZero.ne n (by omega)
      have hangle : 2 * π * m / n = π := by
        rw [hm]
        push_cast
        field_simp
        ring
      exact ⟨⟨m, by have := NeZero.pos n; omega⟩, by simp [hangle], by simp [hangle]⟩

/-! ### The spectral gaps -/

omit [NeZero n] in
/-- For `n ≥ 2`, the angle `2π/n` of the first nontrivial character of the `n`-cycle has cosine
less than `1`. -/
private theorem cos_two_pi_div_lt_one (hn : 2 ≤ n) : cos (2 * π / n) < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.cos_zero]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

omit [NeZero n] in
/-- Among the angles `2πk/n` with `0 < k < n`, the angle `2π/n` has the largest cosine. -/
private theorem cos_two_pi_mul_div_le_of_ne_zero {k : Fin n} (hk : (k : ℕ) ≠ 0) :
    cos (2 * π * k / n) ≤ cos (2 * π / n) := by
  have hdvd : ¬(n : ℤ) ∣ (k : ℕ) := fun h ↦
    hk (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h) k.is_lt)
  exact_mod_cast Real.cos_two_pi_mul_div_le_cos_two_pi_div hdvd

/-- The absolute spectral gap of the lazy walk on the `n`-cycle, for `n ≥ 2` and every drift. The
eigenvalue other than `1` of largest modulus is the one of the first nontrivial character. For
`n = 1` the absolute spectral gap is `1`, by `Kernel.absSpectralGap_of_subsingleton`. -/
theorem absSpectralGap_cycleWalk (hn : 2 ≤ n) (p : I) :
    (cycleWalk n p).absSpectralGap =
      1 - √((1 + cos (2 * π / n)) ^ 2 + ((2 * p - 1) * sin (2 * π / n)) ^ 2) / 2 := by
  have hnorm (θ : ℝ) : ‖(((1 + cos θ) / 2 : ℝ) : ℂ) + (((2 * p - 1) * sin θ / 2 : ℝ) : ℂ) *
      Complex.I‖ = √((1 + cos θ) ^ 2 + ((2 * p - 1) * sin θ) ^ 2) / 2 := by
    rw [Complex.norm_add_mul_I, div_pow, div_pow, ← add_div, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq zero_le_two]
  have hc := cos_two_pi_div_lt_one hn
  rw [Kernel.absSpectralGap_def, spectrum_map_transitionMatrix_cycleWalk]
  congr 1
  refine IsGreatest.csSup_eq ⟨⟨_, ⟨⟨⟨1, hn⟩, rfl⟩, fun h ↦ hc.ne ?_⟩, ?_⟩, ?_⟩
  · have h' := congrArg Complex.re (Set.mem_singleton_iff.1 h)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.one_re, Nat.cast_one, mul_one] at h'
    linarith
  · rw [hnorm, Nat.cast_one, mul_one]
  · rintro _ ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
    -- The squared modulus of an eigenvalue increases with the cosine of its angle.
    have hcos : cos (2 * π * k / n) ≤ cos (2 * π / n) :=
      cos_two_pi_mul_div_le_of_ne_zero fun h ↦ hk (by simp [h])
    have hq : 0 ≤ 1 - (2 * (p : ℝ) - 1) ^ 2 := by nlinarith [nonneg p, le_one p]
    have h₁ : 0 ≤ 1 + cos (2 * π * k / n) := by linarith [Real.neg_one_le_cos (2 * π * k / n)]
    rw [hnorm]
    gcongr ?_ / 2
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, mul_pow, Real.sin_sq, Real.sin_sq, ← sub_nonneg]
    -- With `c = cos (2π/n)`, `d = cos (2πk/n)` and `q = 2p - 1`, the difference is
    -- `(c - d) (2 + (1 - q²) (c + d))`, and `2 + (1 - q²) (c + d) ≥ 2 q²` as `c + d ≥ -2`.
    calc (0 : ℝ) ≤ (cos (2 * π / n) - cos (2 * π * k / n)) * (2 * (2 * p - 1) ^ 2 +
          (1 - (2 * p - 1) ^ 2) * ((1 + cos (2 * π / n)) + (1 + cos (2 * π * k / n)))) :=
          mul_nonneg (sub_nonneg.2 hcos) (add_nonneg (by positivity)
            (mul_nonneg hq (add_nonneg (h₁.trans (by gcongr)) h₁)))
      _ = _ := by ring

/-- Without drift, the absolute spectral gap of the lazy walk on the `n`-cycle is
`(1 - cos (2π/n)) / 2`, for `n ≥ 2`. -/
theorem absSpectralGap_cycleWalk_of_eq_inv_two (hn : 2 ≤ n) {p : I} (hp : (p : ℝ) = 2⁻¹) :
    (cycleWalk n p).absSpectralGap = (1 - cos (2 * π / n)) / 2 := by
  rw [absSpectralGap_cycleWalk hn, hp, mul_inv_cancel₀ two_ne_zero, sub_self, zero_mul,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith [Real.neg_one_le_cos (2 * π / n)])]
  ring

/-- **The Dirichlet form of the lazy walk on the cycle** with respect to the uniform law is a
quarter of the average of the squared increments along the edges. It does not depend on the
drift. -/
theorem dirichletForm_cycleWalk (p : I) (f : ZMod n → ℝ) :
    (cycleWalk n p).dirichletForm (uniformOn Set.univ) f =
      (∑ x, (f x - f (x + 1)) ^ 2) / (4 * n) := by
  have h₁ : ∑ x, f (x + 1) ^ 2 = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun x ↦ f x ^ 2
  have h₂ : ∑ x, f x * f (x - 1) = ∑ x, f x * f (x + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun x ↦ f x * f (x - 1)]
    simp [mul_comm]
  have h₃ (x : ZMod n) : f x * ((f x + p * f (x + 1) + (1 - p) * f (x - 1)) / 2) =
      f x ^ 2 / 2 + p / 2 * (f x * f (x + 1)) + (1 - p) / 2 * (f x * f (x - 1)) := by ring
  have h₄ (x : ZMod n) : (f x - f (x + 1)) ^ 2 =
      f x ^ 2 - 2 * (f x * f (x + 1)) + f (x + 1) ^ 2 := by ring
  rw [(cycleWalk_invariant_uniformOn p).dirichletForm_eq_sum_sub_sum_mulVec,
    transitionMatrix_cycleWalk_mulVec]
  simp only [uniformOn_univ_real_singleton, ZMod.card, ← Finset.sum_mul, h₃, h₄, ← sq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, h₁, h₂]
  have := NeZero.ne (n : ℝ)
  field_simp
  ring

/-- **The spectral gap of the lazy walk on the cycle** is `(1 - cos (2π/n)) / 2`, for every
`n ≥ 1` and every drift. -/
theorem spectralGap_cycleWalk (p : I) :
    (cycleWalk n p).spectralGap (uniformOn Set.univ) = (1 - cos (2 * π / n)) / 2 := by
  -- The Dirichlet form does not see the drift, so take `p = 1/2`, where the walk is reversible.
  obtain ⟨q, hq⟩ : ∃ q : I, (q : ℝ) = 2⁻¹ := ⟨⟨2⁻¹, by norm_num, by norm_num⟩, rfl⟩
  have hpq : (cycleWalk n p).spectralGap (uniformOn Set.univ) =
      (cycleWalk n q).spectralGap (uniformOn Set.univ) := by
    simp only [Kernel.spectralGap_def, dirichletForm_cycleWalk]
  rw [hpq]
  rcases (NeZero.one_le (n := n)).eq_or_lt with rfl | hn
  · have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
    simp
  have : Fact (1 < n) := ⟨hn⟩
  have hgreat := (cycleWalk_isReversible_uniformOn (n := n) hq).isGreatest_spectrum_diff_one
  have hgreat' : IsGreatest (spectrum ℝ (cycleWalk n q).transitionMatrix \ {1})
      ((1 + cos (2 * π / n)) / 2) := by
    rw [spectrum_transitionMatrix_cycleWalk hq]
    refine ⟨⟨⟨⟨1, hn⟩, by simp⟩, fun h ↦ ?_⟩, ?_⟩
    · linarith [cos_two_pi_div_lt_one hn, Set.mem_singleton_iff.1 h]
    · rintro _ ⟨⟨k, rfl⟩, hk⟩
      have hcos : cos (2 * π * k / n) ≤ cos (2 * π / n) :=
        cos_two_pi_mul_div_le_of_ne_zero fun h ↦ hk (by simp [h])
      dsimp only
      linarith
  linarith [hgreat.unique hgreat']

/-! ### The bottleneck ratio -/

/-- A nonempty proper subset of the cycle contains a state whose successor lies outside it. -/
private theorem exists_mem_add_one_notMem {A : Set (ZMod n)} (hA : A.Nonempty)
    (hA' : A ≠ Set.univ) : ∃ x ∈ A, x + 1 ∉ A := by
  by_contra! h
  obtain ⟨a, ha⟩ := hA
  refine hA' (Set.eq_univ_of_forall fun x ↦ ?_)
  have hk (k : ZMod n) : a + k ∈ A :=
    k.induction_on (by simpa using ha) fun i hi ↦ by simpa only [add_assoc] using h _ hi
  simpa using hk (x - a)

/-- A nonempty proper subset of the cycle has at least two boundary edges. -/
private theorem two_le_sum_indicator_sub_sq {A : Set (ZMod n)} (hA : A.Nonempty)
    (hA' : A ≠ Set.univ) :
    2 ≤ ∑ x, (A.indicator (1 : ZMod n → ℝ) x - A.indicator 1 (x + 1)) ^ 2 := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_add_one_notMem hA hA'
  obtain ⟨y, hy, hy'⟩ := exists_mem_add_one_notMem (Set.nonempty_compl.2 hA')
    (by simpa using hA.ne_empty)
  rw [Set.notMem_compl_iff] at hy'
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  calc (2 : ℝ) = ∑ z ∈ {x, y}, (A.indicator (1 : ZMod n → ℝ) z - A.indicator 1 (z + 1)) ^ 2 := by
        rw [Finset.sum_pair hxy, Set.indicator_of_mem hx, Set.indicator_of_notMem hx',
          Set.indicator_of_notMem hy, Set.indicator_of_mem hy']
        norm_num
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun z ↦ sq_nonneg _

/-- The arc `{1, …, m}` of the cycle has at most two boundary edges. -/
private theorem sum_indicator_val_sub_one_lt_sub_sq_le (m : ℕ) :
    ∑ x, ({x : ZMod n | (x - 1).val < m}.indicator (1 : ZMod n → ℝ) x -
      {x : ZMod n | (x - 1).val < m}.indicator 1 (x + 1)) ^ 2 ≤ 2 := by
  set A : Set (ZMod n) := {x | (x - 1).val < m} with hA
  -- The boundary edges start at `m` and at `0`.
  have hpt (x : ZMod n) : (A.indicator (1 : ZMod n → ℝ) x - A.indicator 1 (x + 1)) ^ 2 ≤
      (if x = (m : ZMod n) then 1 else 0) + if x = 0 then 1 else 0 := by
    by_cases h : x = (m : ZMod n) ∨ x = 0
    · calc _ ≤ (1 : ℝ) := by
            simp only [Set.indicator_apply]
            split_ifs <;> norm_num
        _ ≤ _ := by rcases h with h | h <;> rw [ite_eq_left h] <;> split_ifs <;> norm_num
    obtain ⟨h₁, h₂⟩ := not_or.1 h
    have hx : (((x - 1).val + 1 : ℕ) : ZMod n) = x := by simp
    have hlt : (x - 1).val + 1 < n :=
      lt_of_le_of_ne (x - 1).val_lt fun h ↦ h₂ (by rw [← hx, h, ZMod.natCast_self])
    have hm : (x - 1).val + 1 ≠ m := fun h ↦ h₁ (by rw [← h, hx])
    have hval : x.val = (x - 1).val + 1 := by
      simpa using ZMod.val_add_one_of_lt hlt
    have hiff : x ∈ A ↔ x + 1 ∈ A := by
      rw [hA, Set.mem_ofPred_eq, Set.mem_ofPred_eq, add_sub_cancel_right, hval]
      omega
    simp [Set.indicator_apply, hiff, h₁, h₂]
  calc _ ≤ ∑ x : ZMod n, ((if x = (m : ZMod n) then (1 : ℝ) else 0) + if x = 0 then 1 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = 2 := by
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      norm_num

/-- The bottleneck ratio of a set of states of the lazy walk on the cycle is a quarter of the
number of its boundary edges, divided by its number of elements. -/
private theorem bottleneckRatioOf_cycleWalk (p : I) (A : Finset (ZMod n)) :
    (cycleWalk n p).bottleneckRatioOf (uniformOn Set.univ) A =
      (∑ x, ((A : Set (ZMod n)).indicator (1 : ZMod n → ℝ) x -
        (A : Set (ZMod n)).indicator 1 (x + 1)) ^ 2) / (4 * A.card) := by
  have hn := NeZero.ne (n : ℝ)
  rw [Kernel.bottleneckRatioOf_def,
    ← (cycleWalk_invariant_uniformOn p).dirichletForm_indicator_one, dirichletForm_cycleWalk,
    Finset.uniformOn_univ_real_finset, ZMod.card]
  field_simp

omit [NeZero n] in
/-- The sets of states of the cycle with uniform mass in `(0, 1/2]` are those with at least `1` and
at most `⌊n/2⌋` elements. -/
private theorem uniformOn_univ_real_pos_and_le_half_iff (A : Finset (ZMod n)) :
    0 < (uniformOn (Set.univ : Set (ZMod n))).real A ∧
      (uniformOn (Set.univ : Set (ZMod n))).real A ≤ 1 / 2 ↔ 0 < A.card ∧ A.card ≤ n / 2 := by
  obtain rfl | hn₀ := eq_or_ne n 0
  · -- The type `ZMod 0` is infinite, so the measure is zero.
    have : Infinite (ZMod 0) := inferInstanceAs (Infinite ℤ)
    rw [uniformOn_eq_zero.2 (.inl Set.infinite_univ)]
    simp
  have : NeZero n := ⟨hn₀⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [Finset.uniformOn_univ_real_finset, ZMod.card, div_pos_iff_of_pos_right hn, Nat.cast_pos,
    div_le_div_iff₀ hn two_pos, one_mul, Nat.le_div_iff_mul_le two_pos]
  norm_cast

/-- A set of at least `1` and at most `⌊n/2⌋` states has bottleneck ratio at least
`1 / (2 ⌊n/2⌋)`. -/
private theorem inv_le_bottleneckRatioOf_cycleWalk (p : I) {A : Finset (ZMod n)}
    (hA₀ : 0 < A.card) (hA₁ : A.card ≤ n / 2) :
    (2 * (n / 2 : ℕ) : ℝ)⁻¹ ≤ (cycleWalk n p).bottleneckRatioOf (uniformOn Set.univ) A := by
  have hA : (0 : ℝ) < A.card := by exact_mod_cast hA₀
  have huniv : (A : Set (ZMod n)) ≠ Set.univ := fun h ↦ by
    rw [Finset.coe_eq_univ.1 h, Finset.card_univ, ZMod.card] at hA₀ hA₁
    omega
  have hsum := two_le_sum_indicator_sub_sq (Finset.coe_nonempty.2 (Finset.card_pos.1 hA₀)) huniv
  rw [bottleneckRatioOf_cycleWalk]
  calc (2 * (n / 2 : ℕ) : ℝ)⁻¹ ≤ (2 * A.card : ℝ)⁻¹ := by gcongr
    _ = 2 / (4 * A.card) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- An arc of `⌊n/2⌋` states has bottleneck ratio at most `1 / (2 ⌊n/2⌋)`. -/
private theorem bottleneckRatioOf_cycleWalk_arc_le (p : I) :
    (cycleWalk n p).bottleneckRatioOf (uniformOn Set.univ)
      ({x | (x - 1).val < n / 2} : Finset (ZMod n)) ≤ (2 * (n / 2 : ℕ) : ℝ)⁻¹ := by
  rw [bottleneckRatioOf_cycleWalk, ZMod.card_filter_val_sub_one_lt (Nat.div_le_self n 2),
    Finset.coe_filter_univ]
  calc _ ≤ 2 / (4 * (n / 2 : ℕ) : ℝ) := by
        gcongr
        exact sum_indicator_val_sub_one_lt_sub_sq_le _
    _ = _ := by ring

/-- **The bottleneck ratio of the lazy walk on the cycle** is `1 / (2 ⌊n/2⌋)`, for every drift: the
worst set is an arc of `⌊n/2⌋` states. For `n = 1` no set of states has mass between `0` and
`1/2`, and both sides are `0`. -/
theorem bottleneckRatio_cycleWalk (p : I) :
    (cycleWalk n p).bottleneckRatio (uniformOn Set.univ) = (2 * (n / 2 : ℕ) : ℝ)⁻¹ := by
  rcases (n / 2).eq_zero_or_pos with hn | hn
  · rw [Kernel.bottleneckRatio_eq_zero_of_forall, hn]
    · simp
    intro A _ hA
    obtain ⟨A, rfl⟩ := A.toFinite.exists_finset_coe
    refine lt_of_not_ge fun h ↦ ?_
    have := (uniformOn_univ_real_pos_and_le_half_iff A).1 ⟨hA, h⟩
    omega
  -- The arc of `⌊n/2⌋` states.
  set B : Finset (ZMod n) := {x | (x - 1).val < n / 2}
  obtain ⟨hB₀, hB₁⟩ := (uniformOn_univ_real_pos_and_le_half_iff B).2 <| by
    rw [ZMod.card_filter_val_sub_one_lt (Nat.div_le_self n 2)]
    exact ⟨hn, le_rfl⟩
  refine le_antisymm ?_ ?_
  · exact (Kernel.bottleneckRatio_le_bottleneckRatioOf B.measurableSet hB₀ hB₁).trans
      (bottleneckRatioOf_cycleWalk_arc_le p)
  · refine (Kernel.le_bottleneckRatio_iff ⟨B, B.measurableSet, hB₀, hB₁⟩).2 fun A _ h₀ h₁ ↦ ?_
    obtain ⟨A, rfl⟩ := A.toFinite.exists_finset_coe
    obtain ⟨hA₀, hA₁⟩ := (uniformOn_univ_real_pos_and_le_half_iff A).1 ⟨h₀, h₁⟩
    exact inv_le_bottleneckRatioOf_cycleWalk p hA₀ hA₁

/-- On a cycle of even length `n`, the bottleneck ratio of the lazy walk is `1/n`, for every
drift. -/
theorem bottleneckRatio_cycleWalk_of_even (hn : Even n) (p : I) :
    (cycleWalk n p).bottleneckRatio (uniformOn Set.univ) = 1 / n := by
  rw [bottleneckRatio_cycleWalk, one_div]
  congr 1
  exact_mod_cast Nat.two_mul_div_two_of_even hn

/-! ### A lower bound on the mixing time -/

/-- The absolute spectral gap of the lazy walk on the cycle is positive, for every drift. -/
theorem absSpectralGap_cycleWalk_pos (p : I) : 0 < (cycleWalk n p).absSpectralGap := by
  rcases (NeZero.one_le (n := n)).eq_or_lt with rfl | hn
  · have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Kernel.absSpectralGap_of_subsingleton]
    exact one_pos
  have hc := cos_two_pi_div_lt_one hn
  have hq : (2 * (p : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [nonneg p, le_one p]
  have h : √((1 + cos (2 * π / n)) ^ 2 + ((2 * p - 1) * sin (2 * π / n)) ^ 2) < 2 := by
    rw [Real.sqrt_lt' two_pos, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg (sin (2 * π / n))),
      Real.sin_sq_add_cos_sq (2 * π / n)]
  rw [absSpectralGap_cycleWalk hn]
  linarith

/-- The absolute spectral gap of the lazy walk on the `n`-cycle is at most `π² / n²`, for every
drift. -/
theorem absSpectralGap_cycleWalk_le (p : I) :
    (cycleWalk n p).absSpectralGap ≤ π ^ 2 / n ^ 2 := by
  rcases (NeZero.one_le (n := n)).eq_or_lt with rfl | hn
  · have : Subsingleton (ZMod 1) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Kernel.absSpectralGap_of_subsingleton, Nat.cast_one, one_pow, div_one]
    nlinarith [Real.pi_gt_three]
  have h : 1 + cos (2 * π / n) ≤
      √((1 + cos (2 * π / n)) ^ 2 + ((2 * p - 1) * sin (2 * π / n)) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * π / n)
  rw [absSpectralGap_cycleWalk hn]
  calc 1 - _ / 2 ≤ (2 * π / n) ^ 2 / 4 := by linarith
    _ = π ^ 2 / n ^ 2 := by ring

/-- **The mixing time of the lazy walk on the cycle is at least of order `n²`.** For every drift `p`
and every `ε ≤ 1/2`, `t_mix(ε) ≥ ⌈(n² / π² - 1) log (1 / (2 ε))⌉₊`. -/
theorem ceil_mul_log_le_mixingTime_cycleWalk (p : I) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    (⌈((n : ℝ) ^ 2 / π ^ 2 - 1) * Real.log (1 / (2 * ε))⌉₊ : ℕ∞) ≤
      (cycleWalk n p).mixingTime (uniformOn Set.univ) ε := by
  rcases lt_or_ge ε 0 with hε₀ | hε₀
  · rw [Kernel.mixingTime_eq_top_of_neg hε₀]
    exact le_top
  have hlog : 0 ≤ Real.log (1 / (2 * ε)) := by
    rcases hε₀.eq_or_lt with rfl | hε₀
    · simp
    · exact Real.log_nonneg ((one_le_div (by positivity)).2 (by linarith))
  refine le_trans (Nat.cast_le.2 (Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ hlog)))
    ((cycleWalk_invariant_uniformOn p).ceil_inv_absSpectralGap_sub_one_mul_log_le_mixingTime
      (absSpectralGap_cycleWalk_pos p) ε)
  gcongr
  rw [← inv_div]
  exact inv_anti₀ (absSpectralGap_cycleWalk_pos p) (absSpectralGap_cycleWalk_le p)

end TauCeti.Probability
