/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Combinatorics.Optimization.Qubit.Mixer
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.Bottleneck
public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Cheeger
import TauCeti.Probability.MarkovChain.Product.SpectralGap
import TauCeti.Probability.MarkovChain.RelaxationTime
import TauCeti.Probability.Moments.Variance

/-!
# The spectrum and the bottleneck of the lazy walk on the hypercube

One step of the lazy walk `hypercubeWalk n` on `Fin n → Bool` replaces a uniform coordinate by a
fair bit. Its transition matrix is `(1 + n⁻¹ A) / 2`, where `A` is the adjacency matrix of the
hypercube, which is the transverse-field mixer `TauCeti.mixer (Fin n)`. The products of spins
`x ↦ ∏ i ∈ S, spin x i`, one for each set `S` of coordinates, are therefore eigenfunctions, with
eigenvalues `1 - |S| / n`.

Consequently, for `n ≥ 1`, the spectral gap and the absolute spectral gap are both `1/n`. The
bottleneck ratio is `Φ⋆ = 1/(2n)`, the value at the half cube `{x | x i = true}`, so the upper bound
`γ ≤ 2 Φ⋆` of Cheeger's inequality is an equality for this walk.

Expanding in the eigenfunctions gives the law of the walk after `t` steps. The return probability is
`2⁻ⁿ ∑_k (n choose k) (1 - k/n)ᵗ`, and the chi-squared bound on the total variation distance becomes
`4 d(t)² ≤ (1 + exp (-2t/n))ⁿ - 1`. For `t ≥ (n log n) / 2 + c n` this is at most
`exp (exp (-2c)) - 1`, so about half as many steps are enough as in the bound
`TauCeti.Probability.tvToStationary_hypercubeWalk_le_exp_neg` from the strong stationary time.

## Main statements

* `TauCeti.Probability.transitionMatrix_hypercubeWalk_mulVec_prod_spin`: the eigenfunctions.
* `TauCeti.Probability.map_transitionMatrix_hypercubeWalk`: the transition matrix in terms of the
  adjacency matrix of the hypercube.
* `TauCeti.Probability.isReversible_hypercubeWalk`: the walk is reversible for the uniform law.
* `TauCeti.Probability.spectrum_map_transitionMatrix_hypercubeWalk`,
  `TauCeti.Probability.spectrum_transitionMatrix_hypercubeWalk`: the complex and the real spectrum
  are `{1 - k/n : 0 ≤ k ≤ n}`.
* `TauCeti.Probability.absSpectralGap_hypercubeWalk`,
  `TauCeti.Probability.spectralGap_hypercubeWalk`: `γ⋆ = γ = 1/n`.
* `TauCeti.Probability.bottleneckRatio_hypercubeWalk`: `Φ⋆ = 1/(2n)`.
* `TauCeti.Probability.measureReal_pow_hypercubeWalk_singleton`,
  `TauCeti.Probability.measureReal_pow_hypercubeWalk_singleton_self`: the `t`-step transition
  probabilities and the return probability.
* `TauCeti.Probability.four_mul_tvToStationary_hypercubeWalk_sq_le`:
  `4 d(t)² ≤ (1 + exp (-2t/n))ⁿ - 1`.
* `TauCeti.Probability.ceil_mul_log_le_mixingTime_hypercubeWalk`:
  `t_mix(ε) ≥ ⌈(n - 1) log (1/(2ε))⌉₊`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Examples 12.16, 12.19 and 13.11.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {n : ℕ} [NeZero n]

/-! ### The transition matrix and its eigenfunctions -/

/-- One step of the hypercube walk averages a function between its value at the current vertex and
the mean of its values at the `n` neighbours. -/
theorem transitionMatrix_hypercubeWalk_mulVec (f : (Fin n → Bool) → ℝ) :
    (hypercubeWalk n).transitionMatrix *ᵥ f =
      fun x ↦ (f x + (∑ i, f (bitFlip i x)) / n) / 2 := by
  have hn := NeZero.ne (n : ℝ)
  rw [Kernel.transitionMatrix_mulVec]
  ext x
  rw [hypercubeWalk_eq_coordinateKernel, Kernel.coordinateKernel_apply,
    integral_finsetSum_measure fun i _ ↦ Integrable.of_finite.smul_measure ENNReal.coe_ne_top]
  have hstep (i : Fin n) : ∫ y, f y ∂(uniformOn Set.univ).map (Function.update x i) =
      (f x + f (bitFlip i x)) / 2 := by
    have hsum : ∑ b, f (Function.update x i b) = f x + f (bitFlip i x) := by
      nth_rw 2 [← Function.update_eq_self i x]
      rw [bitFlip_apply, Fintype.sum_bool]
      cases x i <;> simp [add_comm]
    rw [integral_map (measurable_of_countable _).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_uniformOn_univ, hsum]
    simp [div_eq_inv_mul]
  simp only [integral_smul_measure, Kernel.const_apply, hstep, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul, nsmul_eq_mul]
  field_simp

/-- **The eigenfunctions of the hypercube walk.** For every set `S` of coordinates, the product of
the spins over `S` is an eigenfunction, with eigenvalue `1 - |S| / n`. -/
theorem transitionMatrix_hypercubeWalk_mulVec_prod_spin (S : Finset (Fin n)) :
    (hypercubeWalk n).transitionMatrix *ᵥ (fun x ↦ ∏ i ∈ S, spin x i) =
      (1 - S.card / n : ℝ) • fun x ↦ ∏ i ∈ S, spin x i := by
  have hn := NeZero.ne (n : ℝ)
  have hsum : ∑ i : Fin n, (if i ∈ S then (-1 : ℝ) else 1) = n - 2 * S.card := by
    have h (i : Fin n) : (if i ∈ S then (-1 : ℝ) else 1) = 1 - if i ∈ S then 2 else 0 := by
      split_ifs <;> norm_num
    simp [h, Finset.sum_sub_distrib, mul_comm]
  rw [transitionMatrix_hypercubeWalk_mulVec]
  ext x
  simp only [prod_spin_bitFlip, ← Finset.sum_mul, hsum, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The transition probabilities of the hypercube walk: from `x` the walk stays put with
probability `1/2`, and moves with probability `1/2` to the vertex obtained by flipping a uniform
bit. -/
theorem transitionMatrix_hypercubeWalk_apply (x y : Fin n → Bool) :
    (hypercubeWalk n).transitionMatrix x y =
      ((if x = y then 1 else 0) + (Finset.univ.filter fun i ↦ bitFlip i x = y).card / n) / 2 := by
  have h := congrFun (transitionMatrix_hypercubeWalk_mulVec (Pi.single y 1)) x
  rw [mulVec_single_one, col_apply] at h
  rw [h]
  simp only [Pi.single_apply, Finset.sum_boole]

/-- The complexified transition matrix of the hypercube walk is `(1 + n⁻¹ A) / 2`, where the
transverse-field mixer `A = TauCeti.mixer (Fin n)` is the adjacency matrix of the hypercube. -/
theorem map_transitionMatrix_hypercubeWalk :
    (hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ) =
      (2⁻¹ : ℂ) • (1 + (n : ℂ)⁻¹ • mixer (Fin n)) := by
  ext x y
  rw [map_apply, transitionMatrix_hypercubeWalk_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, mixer_apply, Matrix.one_apply]
  by_cases h : x = y <;> simp [h, div_eq_inv_mul]

omit [NeZero n] in
/-- The hypercube walk is reversible for the uniform law. -/
theorem isReversible_hypercubeWalk : (hypercubeWalk n).IsReversible (uniformOn Set.univ) := by
  obtain rfl | hn := eq_or_ne n 0
  · -- The kernel is zero.
    rw [hypercubeWalk_eq_coordinateKernel]
    intro A B _ _
    simp [Kernel.coordinateKernel_apply]
  have : NeZero n := ⟨hn⟩
  refine (Kernel.isReversible_iff_measureReal_mul_transitionMatrix _ _).2 fun x y ↦ ?_
  have h (i : Fin n) : bitFlip i x = y ↔ bitFlip i y = x := by
    rw [← Equiv.eq_symm_apply, bitFlip_symm, eq_comm]
  rw [uniformOn_univ_real_singleton, uniformOn_univ_real_singleton,
    transitionMatrix_hypercubeWalk_apply, transitionMatrix_hypercubeWalk_apply]
  simp only [h, eq_comm (a := x)]

/-! ### The spectrum and the spectral gaps -/

/-- **The spectrum of the hypercube walk.** For `n ≥ 1`, the complex eigenvalues of the transition
matrix are the numbers `1 - k/n`, for `0 ≤ k ≤ n`. -/
theorem spectrum_map_transitionMatrix_hypercubeWalk :
    spectrum ℂ ((hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ)) =
      Set.range fun k : Fin (n + 1) ↦ ((1 - k / n : ℝ) : ℂ) := by
  have hn := NeZero.ne (n : ℂ)
  have heig (S : Finset (Fin n)) :
      ((hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ)).mulVecLin
        (mixerEigenbasis (Fin n) S) = (1 - S.card / n : ℂ) • mixerEigenbasis (Fin n) S := by
    rw [mulVecLin_apply, map_transitionMatrix_hypercubeWalk, smul_mulVec, add_mulVec, one_mulVec,
      smul_mulVec, mixer_mulVec_mixerEigenbasis, Fintype.card_fin]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  have hdiag := ((mixerEigenbasis (Fin n)).toMatrix_eq_diagonal_iff _ _ _).2 heig
  rw [← spectrum_mulVecLin, ← LinearMap.spectrum_toMatrix _ (mixerEigenbasis (Fin n)), hdiag,
    spectrum_diagonal]
  ext z
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨⟨S.card, Nat.lt_succ_of_le (card_finset_fin_le S)⟩, by simp⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by simpa using Nat.le_of_lt_succ k.is_lt)
    exact ⟨S, by simp [hS]⟩

/-- For `n ≥ 1`, the real eigenvalues of the transition matrix of the hypercube walk are the numbers
`1 - k/n`, for `0 ≤ k ≤ n`. -/
theorem spectrum_transitionMatrix_hypercubeWalk :
    spectrum ℝ (hypercubeWalk n).transitionMatrix =
      Set.range fun k : Fin (n + 1) ↦ (1 - k / n : ℝ) := by
  ext r
  rw [← Matrix.algebraMap_mem_spectrum_map_iff (L := ℂ),
    spectrum_map_transitionMatrix_hypercubeWalk]
  simp only [Set.mem_range, Complex.coe_algebraMap, Complex.ofReal_inj]

/-- For `n ≥ 1`, the absolute spectral gap of the hypercube walk is `1/n`. -/
theorem absSpectralGap_hypercubeWalk : (hypercubeWalk n).absSpectralGap = 1 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le (n := n)
  have h : IsGreatest (norm '' (spectrum ℂ ((hypercubeWalk n).transitionMatrix.map
      (algebraMap ℝ ℂ)) \ {1})) (1 - 1 / n : ℝ) := by
    rw [spectrum_map_transitionMatrix_hypercubeWalk]
    refine ⟨⟨_, ⟨⟨⟨1, by have := NeZero.pos n; omega⟩, rfl⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [NeZero.ne n]
    · rw [Complex.norm_real, Real.norm_of_nonneg] <;> simp [inv_le_one₀ hn, hn₁]
    · rintro _ ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
      have hk₀ : (k : ℕ) ≠ 0 := fun h ↦ hk (by simp [h])
      have hk₁ : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk₀
      have hkn : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.is_lt
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hn).2 hkn))]
      gcongr
  rw [Kernel.absSpectralGap_def, h.csSup_eq, sub_sub_cancel]

omit [NeZero n] in
/-- The spectral gap of the hypercube walk is `1/n`. For `n = 0` there is only one state, and both
sides are `0`. -/
theorem spectralGap_hypercubeWalk :
    (hypercubeWalk n).spectralGap (uniformOn Set.univ) = 1 / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have : NeZero n := ⟨hn⟩
  have hbool (b : Bool) : (uniformOn (Set.univ : Set Bool)).real {b} < 1 := by
    rw [uniformOn_univ_real_singleton, Fintype.card_bool]
    norm_num
  rw [uniformOn_univ_pi, hypercubeWalk_eq_coordinateKernel,
    Kernel.spectralGap_coordinateKernel _ _ _ fun _ ↦ hbool, Kernel.spectralGap_const _ hbool]
  simp

omit [NeZero n] in
/-- **The bottleneck ratio of the hypercube walk** is `1/(2n)`: half the spectral gap, the least
value allowed by Cheeger's inequality `γ ≤ 2 Φ⋆`. For `n ≥ 1` it is attained at the half cube of the
vertices with a given coordinate equal to `true`. For `n = 0` no set of states has mass between `0`
and `1/2`, and both sides are `0`. -/
theorem bottleneckRatio_hypercubeWalk :
    (hypercubeWalk n).bottleneckRatio (uniformOn Set.univ) = 1 / (2 * n) := by
  obtain rfl | hn₀ := eq_or_ne n 0
  · refine (Kernel.bottleneckRatio_eq_zero_of_forall fun A _ hA ↦ ?_).trans (by simp)
    rw [Subsingleton.eq_univ_of_nonempty (nonempty_of_measureReal_ne_zero hA.ne'), probReal_univ]
    norm_num
  have : NeZero n := ⟨hn₀⟩
  refine le_antisymm ?_ ?_
  · -- The half cube `A` of the vertices whose coordinate `i` is `true`.
    let i : Fin n := ⟨0, NeZero.pos n⟩
    let A : Set (Fin n → Bool) := (fun x ↦ x i) ⁻¹' {true}
    have hπA : (uniformOn (Set.univ : Set (Fin n → Bool))).real A = 1 / 2 := by
      rw [uniformOn_univ_pi, (measurePreserving_eval _ i).measureReal_preimage
        (measurableSet_singleton _).nullMeasurableSet, uniformOn_univ_real_singleton,
        Fintype.card_bool]
      norm_num
    have hE : (hypercubeWalk n).dirichletForm (uniformOn Set.univ) (A.indicator 1) =
        1 / (4 * n) := by
      have hind : A.indicator (1 : (Fin n → Bool) → ℝ) =
          fun x ↦ ({true} : Set Bool).indicator 1 (x i) := by
        ext x
        exact Set.indicator_comp_right (fun x : Fin n → Bool ↦ x i) (g := 1)
      rw [hind, uniformOn_univ_pi, hypercubeWalk_eq_coordinateKernel,
        Kernel.dirichletForm_coordinateKernel_comp_eval, Kernel.dirichletForm_const_kernel,
        TauCeti.variance_indicator_one (measurableSet_singleton _), uniformOn_univ_real_singleton,
        Fintype.card_bool, NNReal.coe_inv, NNReal.coe_natCast]
      field_simp
      norm_num
    refine (Kernel.bottleneckRatio_le_bottleneckRatioOf A.toFinite.measurableSet
      (by rw [hπA]; positivity) hπA.le).trans_eq ?_
    rw [Kernel.bottleneckRatioOf_def, ← (invariant_hypercubeWalk n).dirichletForm_indicator_one,
      hE, hπA]
    field_simp
    norm_num
  · have h := (invariant_hypercubeWalk n).spectralGap_le_two_mul_bottleneckRatio
    rw [spectralGap_hypercubeWalk] at h
    calc 1 / (2 * n : ℝ) = 1 / n / 2 := by ring
      _ ≤ _ := by linarith

/-! ### The law of the walk after `t` steps -/

/-- **The `t`-step transition probabilities of the hypercube walk**, expanded in the
eigenfunctions. -/
theorem measureReal_pow_hypercubeWalk_singleton (t : ℕ) (x y : Fin n → Bool) :
    ((hypercubeWalk n ^ t) x).real {y} =
      (2 ^ n)⁻¹ * ∑ S : Finset (Fin n), (1 - S.card / n : ℝ) ^ t *
        ((∏ i ∈ S, spin x i) * ∏ i ∈ S, spin y i) := by
  -- Expand the indicator of `y` in the eigenfunctions.
  have hsum (x : Fin n → Bool) : ∑ S : Finset (Fin n), (∏ i ∈ S, spin x i) * ∏ i ∈ S, spin y i =
      if x = y then 2 ^ n else 0 := by
    have h := sum_mixerEigenbasis_mul_mixerEigenbasis x y
    refine Complex.ofReal_injective ?_
    split_ifs at h ⊢ <;> simpa [mixerEigenbasis_apply] using h
  have hsingle : (Pi.single y 1 : (Fin n → Bool) → ℝ) = (2 ^ n : ℝ)⁻¹ •
      ∑ S : Finset (Fin n), (∏ i ∈ S, spin y i) • fun x ↦ ∏ i ∈ S, spin x i := by
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_comm (∏ i ∈ _, spin y i), hsum,
      Pi.single_apply]
    split_ifs <;> simp
  have hentry := congrFun (mulVec_single_one ((hypercubeWalk n).transitionMatrix ^ t) y) x
  rw [← Kernel.transitionMatrix_apply, Kernel.transitionMatrix_pow, ← col_apply (_ ^ _), ← hentry,
    hsingle, mulVec_smul, mulVec_sum]
  simp only [mulVec_smul, Matrix.pow_mulVec_eq_pow_smul
    (transitionMatrix_hypercubeWalk_mulVec_prod_spin _), Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- **The return probability of the hypercube walk** after `t` steps is
`2⁻ⁿ ∑_k (n choose k) (1 - k/n)ᵗ`. -/
theorem measureReal_pow_hypercubeWalk_singleton_self (t : ℕ) (x : Fin n → Bool) :
    ((hypercubeWalk n ^ t) x).real {x} =
      (2 ^ n)⁻¹ * ∑ k ∈ Finset.range (n + 1), n.choose k * (1 - k / n : ℝ) ^ t := by
  have hsq (S : Finset (Fin n)) : (∏ i ∈ S, spin x i) * ∏ i ∈ S, spin x i = 1 := by
    simp [← Finset.prod_mul_distrib]
  simp only [measureReal_pow_hypercubeWalk_singleton, hsq, mul_one]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card fun k ↦ (1 - k / n : ℝ) ^ t,
    Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]

/-- **The chi-squared bound for the hypercube walk.** For `n ≥ 1` and every time `t`, the distance
`d(t)` to the uniform law satisfies `4 d(t)² ≤ (1 + exp (-2t/n))ⁿ - 1`. -/
theorem four_mul_tvToStationary_hypercubeWalk_sq_le (t : ℕ) :
    4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      (1 + Real.exp (-(2 * t / n))) ^ n - 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  -- The eigenvalue `1 - k/n` is at most `exp (-k/n)`.
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      n.choose k * (1 - k / n : ℝ) ^ (2 * t) ≤
        Real.exp (-(2 * t / n)) ^ k * 1 ^ (n - k) * n.choose k := by
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Finset.mem_range_succ_iff.1 hk
    have hexp : Real.exp (-(2 * t / n)) ^ k = Real.exp (-(k / n)) ^ (2 * t) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [hexp, one_pow, mul_one, mul_comm]
    gcongr
    · exact sub_nonneg.2 ((div_le_one hn).2 hkn)
    · exact Real.one_sub_le_exp_neg _
  have hrow (x : Fin n → Bool) : tvDist ((hypercubeWalk n ^ t) x) (uniformOn Set.univ) ^ 2 ≤
      (1 + Real.exp (-(2 * t / n))) ^ n - 1 := by
    refine (isReversible_hypercubeWalk.tvDist_pow_apply_sq_le
      (fun x ↦ pos_iff_ne_zero.2 (uniformOn_univ_singleton_ne_zero x)) x t).trans ?_
    rw [measureReal_pow_hypercubeWalk_singleton_self, uniformOn_univ_real_singleton,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity), add_comm 1, add_pow]
    exact sub_le_sub_right (Finset.sum_le_sum hterm) 1
  have hR : 0 ≤ (1 + Real.exp (-(2 * t / n))) ^ n - 1 :=
    (sq_nonneg _).trans (hrow fun _ ↦ false)
  have hd : (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ≤
      √((1 + Real.exp (-(2 * t / n))) ^ n - 1) / 2 :=
    Kernel.tvToStationary_le_iff.2 fun x ↦ by
      gcongr
      exact Real.le_sqrt_of_sq_le (hrow x)
  calc 4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2
      ≤ 4 * (√((1 + Real.exp (-(2 * t / n))) ^ n - 1) / 2) ^ 2 := by
        gcongr
        exact Kernel.tvToStationary_nonneg
    _ = _ := by rw [div_pow, Real.sq_sqrt hR]; ring

/-- For `n ≥ 1` and `t ≥ (n log n) / 2 + c n`, the distance `d(t)` of the hypercube walk to the
uniform law satisfies `4 d(t)² ≤ exp (exp (-2c)) - 1`. -/
theorem four_mul_tvToStationary_hypercubeWalk_sq_le_exp {t : ℕ} {c : ℝ}
    (ht : n * Real.log n / 2 + c * n ≤ t) :
    4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      Real.exp (Real.exp (-(2 * c))) - 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : Real.exp (-(2 * t / n)) ≤ Real.exp (-(2 * c)) / n := by
    rw [← Real.exp_log hn, ← Real.exp_sub, Real.exp_log hn, Real.exp_le_exp, neg_le,
      le_div_iff₀ hn]
    linarith
  refine (four_mul_tvToStationary_hypercubeWalk_sq_le t).trans (sub_le_sub_right ?_ 1)
  calc (1 + Real.exp (-(2 * t / n))) ^ n ≤ Real.exp (Real.exp (-(2 * c)) / n) ^ n := by
        gcongr
        linarith [Real.add_one_le_exp (Real.exp (-(2 * c)) / n)]
    _ = Real.exp (Real.exp (-(2 * c))) := by
        rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn.ne']

/-- **Spectral lower bound on the mixing time of the hypercube walk.** For `n ≥ 1`,
`t_mix(ε) ≥ ⌈(n - 1) log (1 / (2 ε))⌉₊`. -/
theorem ceil_mul_log_le_mixingTime_hypercubeWalk (ε : ℝ) :
    (⌈((n : ℝ) - 1) * Real.log (1 / (2 * ε))⌉₊ : ℕ∞) ≤
      (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h := (invariant_hypercubeWalk n).ceil_inv_absSpectralGap_sub_one_mul_log_le_mixingTime
    (by rw [absSpectralGap_hypercubeWalk]; positivity) ε
  rwa [absSpectralGap_hypercubeWalk, one_div, inv_inv] at h

end TauCeti.Probability
