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
import TauCeti.Analysis.Fourier.BooleanCube.Walsh
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal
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
`2⁻ⁿ ∑_k (n choose k) (1 - k/n)ᵗ`.

## Main statements

* `TauCeti.Probability.map_transitionMatrix_hypercubeWalk`: the transition matrix in terms of the
  adjacency matrix of the hypercube.
* `TauCeti.Probability.map_transitionMatrix_hypercubeWalk_mulVec_mixerEigenbasis`,
  `TauCeti.Probability.transitionMatrix_hypercubeWalk_mulVec_prod_spin`: the complex and the real
  eigenfunctions.
* `TauCeti.Probability.spectrum_map_transitionMatrix_hypercubeWalk`,
  `TauCeti.Probability.spectrum_transitionMatrix_hypercubeWalk`: the complex and the real spectrum
  are `{1 - k/n : 0 ≤ k ≤ n}`.
* `TauCeti.Probability.absSpectralGap_hypercubeWalk`,
  `TauCeti.Probability.spectralGap_hypercubeWalk`: `γ⋆ = γ = 1/n`.
* `TauCeti.Probability.bottleneckRatio_hypercubeWalk`: `Φ⋆ = 1/(2n)`.
* `TauCeti.Probability.measureReal_pow_hypercubeWalk_singleton`,
  `TauCeti.Probability.measureReal_pow_hypercubeWalk_singleton_self`: the `t`-step transition
  probabilities and the return probability.
* `TauCeti.Probability.ceil_mul_log_le_mixingTime_hypercubeWalk`:
  `t_mix(ε) ≥ ⌈(n - 1) log (1/(2ε))⌉₊`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Examples 12.16, 12.19 and 13.11.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

variable {n : ℕ} [NeZero n]

/-! ### The transition matrix and its eigenfunctions -/

/-- The complexified transition matrix of the hypercube walk is `(1 + n⁻¹ A) / 2`, where the
transverse-field mixer `A = TauCeti.mixer (Fin n)` is the adjacency matrix of the hypercube. -/
theorem map_transitionMatrix_hypercubeWalk :
    (hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ) =
      (2⁻¹ : ℂ) • (1 + (n : ℂ)⁻¹ • mixer (Fin n)) := by
  ext x y
  rw [map_apply, transitionMatrix_hypercubeWalk_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, mixer_apply, Matrix.one_apply]
  by_cases h : x = y <;> simp [h, div_eq_inv_mul]

/-- The vectors of the eigenbasis of the mixer are eigenvectors of the complexified transition
matrix of the hypercube walk: the vector of the set `S` has eigenvalue `1 - |S| / n`. -/
theorem map_transitionMatrix_hypercubeWalk_mulVec_mixerEigenbasis (S : Finset (Fin n)) :
    (hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ mixerEigenbasis (Fin n) S =
      (1 - S.card / n : ℂ) • mixerEigenbasis (Fin n) S := by
  have hn := NeZero.ne (n : ℂ)
  rw [map_transitionMatrix_hypercubeWalk, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec,
    mixer_mulVec_mixerEigenbasis, Fintype.card_fin]
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- **The eigenfunctions of the hypercube walk.** For every set `S` of coordinates, the product of
the spins over `S` is an eigenfunction, with eigenvalue `1 - |S| / n`. -/
theorem transitionMatrix_hypercubeWalk_mulVec_prod_spin (S : Finset (Fin n)) :
    (hypercubeWalk n).transitionMatrix *ᵥ (fun x ↦ ∏ i ∈ S, spin x i) =
      (1 - S.card / n : ℝ) • fun x ↦ ∏ i ∈ S, spin x i := by
  have hS : (fun x ↦ ((∏ i ∈ S, spin x i : ℝ) : ℂ)) = mixerEigenbasis (Fin n) S := by
    ext x
    simp
  ext x
  refine Complex.ofReal_injective ?_
  have h := congrFun (map_transitionMatrix_hypercubeWalk_mulVec_mixerEigenbasis S) x
  rw [← hS, Complex.coe_algebraMap, map_ofReal_mulVec] at h
  simpa using h

/-! ### The spectrum and the spectral gaps -/

/-- **The spectrum of the hypercube walk.** For `n ≥ 1`, the complex eigenvalues of the transition
matrix are the numbers `1 - k/n`, for `0 ≤ k ≤ n`. -/
theorem spectrum_map_transitionMatrix_hypercubeWalk :
    spectrum ℂ ((hypercubeWalk n).transitionMatrix.map (algebraMap ℝ ℂ)) =
      Set.range fun k : Fin (n + 1) ↦ ((1 - k / n : ℝ) : ℂ) := by
  have hdiag := ((mixerEigenbasis (Fin n)).toMatrix_eq_diagonal_iff _ _ _).2 fun S ↦
    (mulVecLin_apply _ _).trans (map_transitionMatrix_hypercubeWalk_mulVec_mixerEigenbasis S)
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
  -- Expand the indicator of `y` in the eigenfunctions, which are the Walsh characters.
  have hsum (x : Fin n → Bool) : ∑ S : Finset (Fin n), (∏ i ∈ S, spin x i) * ∏ i ∈ S, spin y i =
      if x = y then 2 ^ n else 0 := by
    have hxy : (fun i ↦ boolEquivZModTwo (x i)) = (fun i ↦ boolEquivZModTwo (y i)) ↔ x = y :=
      boolEquivZModTwo.injective.comp_left.eq_iff
    simpa only [walsh_boolEquivZModTwo, ← spin_eq_boolSign, hxy, Fintype.card_pi_const,
      ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using
      sum_walsh_mul_walsh (fun i ↦ boolEquivZModTwo (x i)) fun i ↦ boolEquivZModTwo (y i)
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
