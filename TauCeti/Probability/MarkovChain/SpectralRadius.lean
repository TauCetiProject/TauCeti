/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.FundamentalMatrix
import TauCeti.Probability.MarkovChain.RelaxationTime

/-!
# The spectral radius of `P - Π` and the Gelfand limit of the mixing distance

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, and let `π` be a
probability measure with stationary matrix `Π`, every row of which is the mass vector of `π`.
Write `λ⋆ = 1 - γ⋆` for the largest modulus of a complex eigenvalue of `P` other than `1`
(`ProbabilityTheory.Kernel.absSpectralGap`).

If `κ` is irreducible, the complex eigenvalues of `P - Π` are `0` together with the eigenvalues of
`P` other than `1`, for every probability measure `π`, invariant or not. Since `P` and `Π` both
send a constant function `c` to `c`, an eigenvector of `P` for `z ∉ {0, 1}`, shifted by a suitable
constant, is an eigenvector of `P - Π` for `z`, and conversely (this is Brauer's theorem for the
rank-one perturbation `Π`). The value `1` is excluded because `1 - P + Π` is invertible
(`ProbabilityTheory.Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix`), and `0` is the
eigenvalue of the constants. Hence the spectral radius of `P - Π` is `λ⋆`.

The distance to `π` is half the `L∞` operator norm (the largest absolute row sum) of
`P ^ t - Π`, which for `t ≥ 1` is `(P - Π) ^ t` when `π` is invariant. Gelfand's formula then
shows that `d(t) ^ (1 / t)` tends to the spectral radius of `P - Π`, that is to `λ⋆`. The lower
half of this limit is also the elementary bound `λ⋆ ^ t ≤ 2 d(t)`
(`ProbabilityTheory.Kernel.Invariant.norm_pow_le_two_mul_tvToStationary`).

Irreducibility cannot be dropped: for the identity kernel on two states and the uniform law `π`,
`λ⋆ = 0` while `d(t) = 1 / 2` for every `t`
(`TauCeti.Examples.GelfandLimit.not_tendsto_tvToStationary_rpow`).

## Main declarations

* `ProbabilityTheory.Kernel.spectrum_transitionMatrix_sub_stationaryMatrix`: for an irreducible
  chain and a probability measure `π`, the complex spectrum of `P - Π` is
  `{0} ∪ (spectrum P \ {1})`.
* `ProbabilityTheory.Kernel.spectralRadius_transitionMatrix_sub_stationaryMatrix`: the spectral
  radius of `P - Π` is `1 - γ⋆`.
* `ProbabilityTheory.Kernel.tvToStationary_eq_linfty_opNorm_div_two`: `d(t) = ‖P ^ t - Π‖ / 2`
  for the `L∞` operator norm.
* `ProbabilityTheory.Kernel.Invariant.tendsto_tvToStationary_rpow`: for an irreducible chain,
  `d(t) ^ (1 / t) → 1 - γ⋆` as `t → ∞`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Corollary 12.7 (stated there for
  reversible aperiodic chains; the argument here needs only irreducibility).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S}

/-! ### The spectrum of `P - Π` -/

section Spectrum

variable [IsMarkovKernel κ] [IsIrreducible Measure.count κ]

variable [IsProbabilityMeasure π]

omit [DecidableEq S] [MeasurableSingletonClass S] [IsProbabilityMeasure π] in
variable (π) in
/-- `Π` sends a complex function to the constant function equal to its `π`-mean. -/
private theorem stationaryMatrix_map_mulVec (v : S → ℂ) :
    π.stationaryMatrix.map (algebraMap ℝ ℂ) *ᵥ v = fun _ ↦ ∑ x, (π.real {x} : ℂ) * v x := by
  funext x
  simp [Matrix.mulVec, dotProduct]

omit [DecidableEq S] in
/-- The `π`-mean of a constant is that constant. -/
private theorem sum_measureReal_mul_const (c : ℂ) : ∑ x, (π.real {x} : ℂ) * c = c := by
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_measureReal_singleton, Finset.coe_univ,
    probReal_univ, Complex.ofReal_one, one_mul]

omit [IsIrreducible Measure.count κ] in
/-- A nonzero eigenvalue `z` of `P - Π` is an eigenvalue of `P`: for `z ≠ 1`, shifting an
eigenvector `v` by the constant `E_π v / (1 - z)` gives an eigenvector of `P`. -/
private theorem mem_spectrum_of_mulVec_sub_eq_smul {z : ℂ} {v : S → ℂ} (hz : z ≠ 0)
    (hv : v ≠ 0) (hzv : (κ.transitionMatrix.map (algebraMap ℝ ℂ) -
      π.stationaryMatrix.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · -- `P` fixes the constant function `1`.
    obtain ⟨x, -⟩ := Function.ne_iff.1 hv
    exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨fun _ ↦ 1,
      Function.ne_iff.2 ⟨x, one_ne_zero⟩, by rw [transitionMatrix_map_mulVec_const κ, one_smul]⟩
  rw [Matrix.sub_mulVec, stationaryMatrix_map_mulVec] at hzv
  set c := (∑ x, (π.real {x} : ℂ) * v x) / (1 - z)
  have hc : c * (1 - z) = ∑ x, (π.real {x} : ℂ) * v x := div_mul_cancel₀ _ (sub_ne_zero.2 hz1.symm)
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨v - fun _ ↦ c, fun h ↦ hv ?_, funext fun x ↦ ?_⟩
  · -- A constant `v` is killed by `P - Π`, so it vanishes.
    rw [sub_eq_zero.1 h, transitionMatrix_map_mulVec_const κ, sum_measureReal_mul_const, sub_self,
      eq_comm, smul_eq_zero] at hzv
    exact (sub_eq_zero.1 h).trans (hzv.resolve_left hz)
  · have h := congrFun hzv x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mulVec_sub, transitionMatrix_map_mulVec_const κ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h - hc

omit [IsIrreducible Measure.count κ] in
/-- `0` is an eigenvalue of `P - Π`, with the constant eigenvector `1`. -/
private theorem zero_mem_spectrum_sub :
    (0 : ℂ) ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ) -
      π.stationaryMatrix.map (algebraMap ℝ ℂ)) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨fun _ ↦ 1, Function.ne_iff.2 ⟨Classical.arbitrary S, one_ne_zero⟩, ?_⟩
  rw [Matrix.sub_mulVec, stationaryMatrix_map_mulVec, sum_measureReal_mul_const, zero_smul,
    transitionMatrix_map_mulVec_const κ, sub_self]

omit [IsIrreducible Measure.count κ] in
/-- An eigenvalue `z ≠ 1` of `P` is an eigenvalue of `P - Π`: for `z ≠ 0`, shifting an eigenvector
`v` by the constant `E_π v / z` gives an eigenvector of `P - Π`. -/
private theorem mem_spectrum_sub_of_mulVec_eq_smul {z : ℂ} {v : S → ℂ} (hz1 : z ≠ 1)
    (hv : v ≠ 0) (hzv : κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ) -
      π.stationaryMatrix.map (algebraMap ℝ ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact zero_mem_spectrum_sub
  set c := (∑ x, (π.real {x} : ℂ) * v x) / z
  have hc : c * z = ∑ x, (π.real {x} : ℂ) * v x := div_mul_cancel₀ _ hz
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨v - fun _ ↦ c, fun h ↦ hv ?_, funext fun x ↦ ?_⟩
  · -- A constant `v` is fixed by `P`, so it vanishes as `z ≠ 1`.
    rw [sub_eq_zero.1 h, transitionMatrix_map_mulVec_const κ] at hzv
    have : Nonempty S := nonempty_of_isProbabilityMeasure π
    have h' := congrFun hzv (Classical.arbitrary S)
    simp only [Pi.smul_apply, smul_eq_mul] at h'
    have hc0 : (1 - z) * c = 0 := by linear_combination h'
    exact (sub_eq_zero.1 h).trans
      (funext fun _ ↦ (mul_eq_zero.1 hc0).resolve_left (sub_ne_zero.2 hz1.symm))
  · have h := congrFun hzv x
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.sub_mulVec, stationaryMatrix_map_mulVec, Matrix.mulVec_sub,
      transitionMatrix_map_mulVec_const κ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      sum_measureReal_mul_const]
    linear_combination h + hc

/-- **The spectrum of `P - Π`.** For an irreducible Markov kernel and a probability measure `π`,
the complex eigenvalues of `P - Π` are `0` and the complex eigenvalues of `P` other than `1`. The
measure `π` need not be invariant. -/
theorem spectrum_transitionMatrix_sub_stationaryMatrix :
    spectrum ℂ ((κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ)) =
      insert 0 (spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) \ {1}) := by
  set P := κ.transitionMatrix.map (algebraMap ℝ ℂ)
  have hsub : (κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ) =
      P - π.stationaryMatrix.map (algebraMap ℝ ℂ) := by
    ext x y
    simp [P]
  ext z
  rw [hsub, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  rcases eq_or_ne z 0 with rfl | hz
  · exact iff_of_true zero_mem_spectrum_sub (Or.inl rfl)
  simp only [hz, false_or]
  refine ⟨fun h ↦ ?_, fun ⟨h, hz1⟩ ↦ ?_⟩
  · obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 h
    -- `1` is not an eigenvalue of `P - Π`, since `1 - P + Π` is invertible.
    have hz1 : z ≠ 1 := by
      rintro rfl
      have hunit := (isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π).map
        (algebraMap ℝ ℂ).mapMatrix
      have hmap : (algebraMap ℝ ℂ).mapMatrix (1 - κ.transitionMatrix + π.stationaryMatrix) =
          1 - (P - π.stationaryMatrix.map (algebraMap ℝ ℂ)) := by
        rw [map_add, map_sub, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
        abel
      refine hv (Matrix.mulVec_injective_iff_isUnit.2 hunit ?_)
      rw [hmap, Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, hzv, one_smul, sub_self]
    exact ⟨mem_spectrum_of_mulVec_sub_eq_smul hz hv hzv, hz1⟩
  · obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 h
    exact mem_spectrum_sub_of_mulVec_eq_smul hz1 hv hzv

/-- **The spectral radius of `P - Π`.** For an irreducible Markov kernel and a probability measure
`π`, the spectral radius of `P - Π` is `λ⋆ = 1 - γ⋆`, the largest modulus of a complex eigenvalue
of `P` other than `1`. The measure `π` need not be invariant. -/
theorem spectralRadius_transitionMatrix_sub_stationaryMatrix :
    spectralRadius ℂ ((κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ)) =
      ENNReal.ofReal (1 - κ.absSpectralGap) := by
  rw [spectralRadius_eq_of_unital, spectrum_transitionMatrix_sub_stationaryMatrix]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · rcases hz with rfl | ⟨hz, hz1⟩
    · simp
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_one_sub_absSpectralGap hz hz1)
  · by_cases h : ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1
    · obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap h
      rw [← hnorm, ofReal_norm]
      exact le_iSup₂ (f := fun z (_ : z ∈ insert 0 _) ↦ ‖z‖ₑ) z (Or.inr ⟨hz, hz1⟩)
    · push Not at h
      rw [absSpectralGap_eq_one_of_subset h, sub_self, ENNReal.ofReal_zero]
      exact zero_le

end Spectrum

/-! ### The Gelfand limit -/

section Gelfand

open scoped Matrix.Norms.Operator

/-- The worst-case distance `κ.tvToStationary π t` to a finite measure `π` after `t` steps is half
the `L∞` operator norm (the largest absolute row sum) of `P ^ t - Π`. -/
theorem tvToStationary_eq_linfty_opNorm_div_two (κ : Kernel S S) [IsFiniteKernel κ] (π : Measure S)
    [IsFiniteMeasure π] (t : ℕ) :
    κ.tvToStationary π t = ‖κ.transitionMatrix ^ t - π.stationaryMatrix‖ / 2 := by
  -- Each row distance is the absolute row sum of `P ^ t - Π`.
  have hrow (x : S) : tvDist ((κ ^ t) x) π =
      ∑ y, ‖(κ.transitionMatrix ^ t - π.stationaryMatrix) x y‖ := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
    simp [← transitionMatrix_pow, transitionMatrix_apply]
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [tvToStationary_def, Matrix.linfty_opNorm_def]
  refine le_antisymm (tvToStationary_le_iff.2 fun x ↦ ?_) ?_
  · rw [hrow]
    gcongr
    have h := Finset.le_sup (f := fun i ↦ ∑ j, ‖(κ.transitionMatrix ^ t - π.stationaryMatrix) i j‖₊)
      (Finset.mem_univ x)
    rw [← Matrix.linfty_opNNNorm_def, ← NNReal.coe_le_coe, NNReal.coe_sum] at h
    simpa only [coe_nnNorm] using h
  · rw [div_le_iff₀ two_pos]
    refine Matrix.linfty_opNorm_le_of_sum_norm_le (mul_nonneg tvToStationary_nonneg zero_le_two)
      fun x ↦ ?_
    rw [← hrow]
    linarith [tvDist_pow_apply_div_two_le_tvToStationary κ (π := π) (t := t) x]

/-- **The Gelfand limit of the distance to stationarity.** For an irreducible Markov kernel on a
finite state space with an invariant probability measure `π`, the `t`-th root of the distance to
stationarity `d(t)` tends to `λ⋆ = 1 - γ⋆`, the largest modulus of a complex eigenvalue of the
transition matrix other than `1`. -/
theorem Invariant.tendsto_tvToStationary_rpow [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Tendsto (fun t : ℕ ↦ κ.tvToStationary π t ^ (1 / t : ℝ)) atTop
      (𝓝 (1 - κ.absSpectralGap)) := by
  set M := (κ.transitionMatrix - π.stationaryMatrix).map (algebraMap ℝ ℂ)
  have hlam0 : 0 ≤ 1 - κ.absSpectralGap := sub_nonneg.2 absSpectralGap_le_one
  -- Upper bound: Gelfand's formula for `M = P - Π`, whose spectral radius is `λ⋆`.
  have hgelfand : Tendsto (fun t : ℕ ↦ ‖M ^ t‖ ^ (1 / t : ℝ)) atTop
      (𝓝 (1 - κ.absSpectralGap)) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      ((spectralRadius_transitionMatrix_sub_stationaryMatrix (κ := κ) (π := π)) ▸
        spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
    rw [ENNReal.toReal_ofReal hlam0] at h
    exact h.congr fun t ↦ ENNReal.toReal_ofReal (by positivity)
  -- Lower bound: `λ⋆ ^ t ≤ 2 d(t)`, so `λ⋆ (1 / 2) ^ (1 / t) ≤ d(t) ^ (1 / t)`.
  have hlower : Tendsto (fun t : ℕ ↦ (1 - κ.absSpectralGap) * (1 / 2 : ℝ) ^ (1 / t : ℝ)) atTop
      (𝓝 (1 - κ.absSpectralGap)) := by
    have h : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (1 / t : ℝ)) atTop (𝓝 1) := by
      have h := (Real.continuousAt_const_rpow (a := (1 / 2 : ℝ)) (by norm_num)).tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
      rwa [Real.rpow_zero] at h
    simpa using h.const_mul (1 - κ.absSpectralGap)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hgelfand ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with t ht
    by_cases h : ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1
    · obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap h
      have hle := hπ.norm_pow_le_two_mul_tvToStationary hz hz1 t
      rw [hnorm] at hle
      calc (1 - κ.absSpectralGap) * (1 / 2 : ℝ) ^ (1 / t : ℝ)
          = ((1 - κ.absSpectralGap) ^ t * (1 / 2)) ^ (1 / t : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by norm_num), one_div (t : ℝ),
              Real.pow_rpow_inv_natCast hlam0 ht]
        _ ≤ κ.tvToStationary π t ^ (1 / t : ℝ) := by
            gcongr
            linarith
    · push Not at h
      rw [absSpectralGap_eq_one_of_subset h, sub_self, zero_mul]
      exact Real.rpow_nonneg tvToStationary_nonneg _
  · filter_upwards [eventually_ne_atTop 0] with t ht
    gcongr
    · exact tvToStationary_nonneg
    rw [tvToStationary_eq_linfty_opNorm_div_two,
      ← transitionMatrix_sub_stationaryMatrix_pow κ hπ ht, ← Matrix.map_pow,
      Matrix.linfty_opNorm_map_eq _ _ fun a ↦ by simp]
    linarith [norm_nonneg ((κ.transitionMatrix - π.stationaryMatrix) ^ t)]

end Gelfand

end ProbabilityTheory.Kernel
