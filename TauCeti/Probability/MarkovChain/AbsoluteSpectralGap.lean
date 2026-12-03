/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.Period
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Matrix.Stochastic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# The absolute spectral gap of a finite Markov chain

For a kernel `κ` on a finite state space, let `P` be its transition matrix, viewed as a complex
matrix. Write `λ⋆` for the largest modulus of a complex eigenvalue of `P` other than `1`, with
`λ⋆ = 0` when there is no such eigenvalue. The *absolute spectral gap* is `γ⋆ = 1 - λ⋆`, and its
inverse is the relaxation time of the chain, which controls the rate of convergence to
equilibrium.

For a Markov kernel every eigenvalue has modulus at most `1`, so `0 ≤ γ⋆ ≤ 1`, and an
eigenfunction for an eigenvalue other than `1` has mean zero under every stationary law. On a
single state the only eigenvalue is `1` and `γ⋆ = 1`.

For an irreducible chain, `γ⋆ > 0` exactly when the chain is aperiodic. If `κ` has period `m`,
every state `y` is reached from a fixed state in a number of steps that is well defined modulo
`m`, and raising an `m`-th root of unity `ζ` to that number gives an eigenfunction for `ζ`; for
`m ≥ 2` a primitive root gives an eigenvalue of modulus `1` other than `1`. Conversely, an
aperiodic irreducible chain has a power with positive entries, and an eigenvector of such a
power for an eigenvalue of modulus `1` is constant, so the only eigenvalue of modulus `1` is `1`.

## Main declarations

* `ProbabilityTheory.Kernel.absSpectralGap`: the absolute spectral gap `γ⋆`.
* `ProbabilityTheory.Kernel.norm_le_one_sub_absSpectralGap`: every eigenvalue other than `1` has
  modulus at most `1 - γ⋆`, and `exists_norm_eq_one_sub_absSpectralGap` attains this bound.
* `ProbabilityTheory.Kernel.absSpectralGap_nonneg`, `absSpectralGap_le_one`: `0 ≤ γ⋆ ≤ 1`.
* `ProbabilityTheory.Kernel.Invariant.integral_eq_zero_of_mulVec_eq_smul`: an eigenfunction for
  an eigenvalue other than `1` has mean zero under a stationary law.
* `ProbabilityTheory.Kernel.mem_spectrum_of_pow_period_eq_one`: for an irreducible chain, every
  root of unity whose order divides the period is an eigenvalue.
* `ProbabilityTheory.Kernel.IsAperiodic.eq_one_of_mem_spectrum_of_norm_eq_one`: for an irreducible
  aperiodic chain, `1` is the only eigenvalue of modulus `1`.
* `ProbabilityTheory.Kernel.absSpectralGap_pos_iff`: an irreducible chain has `γ⋆ > 0` exactly
  when it is aperiodic.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 12.1 (Lemma 12.1, Lemma 12.3 and
  Exercise 12.1).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] {κ : Kernel S S}

variable (κ) in
/-- The absolute spectral gap `γ⋆ = 1 - λ⋆` of a kernel on a finite state space, where `λ⋆` is the
largest modulus of a complex eigenvalue other than `1` of its transition matrix, and `λ⋆ = 0` when
there is no such eigenvalue. -/
def absSpectralGap : ℝ :=
  1 - sSup (norm '' (spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) \ {1}))

variable (κ) in
/-- The defining formula of the absolute spectral gap. -/
theorem absSpectralGap_def :
    κ.absSpectralGap =
      1 - sSup (norm '' (spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) \ {1})) :=
  (rfl)

/-- Every complex eigenvalue of the transition matrix other than `1` has modulus at most
`1 - γ⋆`. -/
theorem norm_le_one_sub_absSpectralGap {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) (hz1 : z ≠ 1) :
    ‖z‖ ≤ 1 - κ.absSpectralGap := by
  rw [absSpectralGap_def, sub_sub_cancel]
  exact le_csSup (((Matrix.finite_spectrum _).sdiff).image _).bddAbove ⟨z, ⟨hz, hz1⟩, rfl⟩

/-- If the transition matrix has a complex eigenvalue other than `1`, one of them has modulus
exactly `1 - γ⋆`. -/
theorem exists_norm_eq_one_sub_absSpectralGap
    (h : ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1) :
    ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1 ∧
      ‖z‖ = 1 - κ.absSpectralGap := by
  obtain ⟨z, hz, hz1⟩ := h
  obtain ⟨w, ⟨hw, hw1⟩, hmax⟩ := Set.Nonempty.csSup_mem
    (s := norm '' (spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) \ {1}))
    ⟨_, z, ⟨hz, hz1⟩, rfl⟩ (((Matrix.finite_spectrum _).sdiff).image _)
  exact ⟨w, hw, hw1, by rw [absSpectralGap_def, sub_sub_cancel, hmax]⟩

/-- If `1` is the only possible complex eigenvalue of the transition matrix, then `γ⋆ = 1`. -/
theorem absSpectralGap_eq_one_of_subset
    (h : spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) ⊆ {1}) :
    κ.absSpectralGap = 1 := by
  rw [absSpectralGap_def, Set.sdiff_eq_empty.2 h, Set.image_empty, Real.sSup_empty, sub_zero]

/-- The absolute spectral gap is at most `1`. -/
theorem absSpectralGap_le_one : κ.absSpectralGap ≤ 1 := by
  rw [absSpectralGap_def, sub_le_self_iff]
  exact Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg z

section Markov

variable [MeasurableSingletonClass S] [IsMarkovKernel κ]

/-- Every complex eigenvalue of the transition matrix of a Markov kernel has modulus at most
`1`. -/
theorem norm_le_one_of_mem_spectrum {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ 1 := by
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  exact Matrix.norm_le_one_of_map_mulVec_eq_smul_of_mem_rowStochastic
    κ.transitionMatrix_mem_rowStochastic hv hzv

/-- The absolute spectral gap of a Markov kernel is nonnegative. -/
theorem absSpectralGap_nonneg : 0 ≤ κ.absSpectralGap := by
  rw [absSpectralGap_def, sub_nonneg]
  exact Real.sSup_le (fun _ ⟨z, ⟨hz, _⟩, h⟩ ↦ h ▸ norm_le_one_of_mem_spectrum hz) zero_le_one

omit [DecidableEq S] in
/-- A constant eigenvector of the transition matrix of a Markov kernel has eigenvalue `1`. -/
private theorem eq_one_of_mulVec_eq_smul_of_apply_eq {v : S → ℂ} {z : ℂ} (hv : v ≠ 0)
    (hzv : κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ v = z • v) (hconst : ∀ x y, v x = v y) :
    z = 1 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hv
  have hv' : v = fun _ ↦ v x := funext fun y ↦ hconst y x
  have h := congrFun hzv x
  rw [hv', Matrix.map_mulVec_const_of_mem_rowStochastic κ.transitionMatrix_mem_rowStochastic]
    at h
  exact (mul_eq_right₀ hx).1 h.symm

/-- On a single state the only eigenvalue of a Markov kernel is `1`, so `γ⋆ = 1`. -/
@[simp]
theorem absSpectralGap_of_subsingleton [Subsingleton S] : κ.absSpectralGap = 1 :=
  absSpectralGap_eq_one_of_subset fun z hz ↦ by
    obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
    exact eq_one_of_mulVec_eq_smul_of_apply_eq hv hzv fun x y ↦ by rw [Subsingleton.elim x y]

end Markov

omit [DecidableEq S] in
/-- An eigenfunction of the transition matrix for an eigenvalue other than `1` has mean zero under
every finite stationary measure. -/
theorem Invariant.integral_eq_zero_of_mulVec_eq_smul [MeasurableSingletonClass S]
    [IsFiniteKernel κ] {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {v : S → ℂ}
    {z : ℂ} (hzv : κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ v = z • v) (hz1 : z ≠ 1) :
    ∫ x, v x ∂π = 0 := by
  set u : S → ℂ := fun x ↦ algebraMap ℝ ℂ (π.real {x})
  -- Stationarity is the row-vector identity `u ᵥ* P = u`.
  have hu : u ᵥ* κ.transitionMatrix.map (algebraMap ℝ ℂ) = u := by
    funext y
    have h := RingHom.map_vecMul (algebraMap ℝ ℂ) κ.transitionMatrix (fun x ↦ π.real {x}) y
    rw [(invariant_iff_vecMul_transitionMatrix κ π).1 hπ] at h
    exact h.symm
  have hmean : ∫ x, v x ∂π = u ⬝ᵥ v := by
    simp [integral_fintype Integrable.of_finite, u, dotProduct, Complex.real_smul]
  have h : z * (u ⬝ᵥ v) = u ⬝ᵥ v := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hzv, Matrix.dotProduct_mulVec, hu]
  rw [hmean]
  exact (mul_eq_zero.1 (by linear_combination h)).resolve_left (sub_ne_zero.2 hz1)

section Irreducible

variable [MeasurableSingletonClass S] [IsMarkovKernel κ] [IsIrreducible Measure.count κ]

/-- For an irreducible Markov kernel, every complex number `ζ` with `ζ ^ m = 1`, where `m` is the
period, is an eigenvalue of the transition matrix. -/
theorem mem_spectrum_of_pow_period_eq_one (x : S) {ζ : ℂ} (hζ : ζ ^ κ.period x = 1) :
    ζ ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)) := by
  -- An eigenvector is `y ↦ ζ ^ n y`, where `n y` is some number of steps in which the chain
  -- started at `x` reaches `y`; it is well defined modulo `m`.
  choose n hn using exists_pos_pow_apply_singleton (κ := κ) x
  -- Along a transition from `y` to `z`, the step count `n` increases by one modulo the period.
  have hstep (y z : S) (hyz : 0 < κ y {z}) : ζ ^ (n y + 1) = ζ ^ n z := by
    obtain ⟨c, hc⟩ := exists_pos_pow_apply_singleton (κ := κ) z x
    have h₁ : κ.period x ∣ n y + 1 + c := period_dvd_of_mem_returnLengths <| mem_returnLengths.2
      ⟨by lia, pow_add_apply_pos (pow_add_apply_pos (hn y) (by rwa [pow_one])) hc⟩
    have h₂ : κ.period x ∣ n z + c := by
      rcases (n z + c).eq_zero_or_pos with h | h
      · exact h ▸ dvd_zero _
      · exact period_dvd_of_mem_returnLengths
          (mem_returnLengths.2 ⟨h, pow_add_apply_pos (hn z) hc⟩)
    have hmod : n y + 1 ≡ n z [MOD κ.period x] := Nat.ModEq.add_right_cancel' c
      ((Nat.modEq_zero_iff_dvd.2 h₁).trans (Nat.modEq_zero_iff_dvd.2 h₂).symm)
    rw [pow_eq_pow_mod _ hζ, hmod, ← pow_eq_pow_mod _ hζ]
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow (period_ne_zero x)).symm.trans hζ)
  refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
    ⟨fun y ↦ ζ ^ n y, Function.ne_iff.2 ⟨x, pow_ne_zero _ hζ0⟩, funext fun y ↦ ?_⟩
  calc ∑ z, (algebraMap ℝ ℂ) (κ.transitionMatrix y z) * ζ ^ n z
      = ∑ z, (algebraMap ℝ ℂ) (κ.transitionMatrix y z) * ζ ^ (n y + 1) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rcases eq_zero_or_pos (κ y {z}) with h | h
        · simp [transitionMatrix_apply, measureReal_def, h]
        · rw [hstep y z h]
    _ = ζ * ζ ^ n y := by
        rw [← Finset.sum_mul, ← map_sum, sum_transitionMatrix_apply, map_one, one_mul, pow_succ']

/-- For an irreducible aperiodic Markov kernel, `1` is the only complex eigenvalue of the transition
matrix of modulus `1`. -/
theorem IsAperiodic.eq_one_of_mem_spectrum_of_norm_eq_one (hκ : κ.IsAperiodic) {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) (hz1 : ‖z‖ = 1) : z = 1 := by
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  -- Some power `κ ^ N` has a transition matrix with positive entries, and `v` is an eigenvector of
  -- it for `z ^ N`, of modulus `1`; so `v` is constant, and a constant eigenvector has eigenvalue
  -- `1`.
  obtain ⟨N, hN⟩ := (eventually_all.2 fun x ↦ eventually_all.2 fun y ↦
    hκ.eventually_pos_pow_apply_singleton x y).exists
  have hpos (x y : S) : 0 < (κ ^ N).transitionMatrix x y := by
    rw [transitionMatrix_apply, measureReal_def]
    exact ENNReal.toReal_pos (hN x y).ne' (measure_ne_top _ _)
  have hNv : (κ ^ N).transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ v = z ^ N • v := by
    rw [transitionMatrix_pow, Matrix.map_pow]
    exact Matrix.pow_mulVec_eq_pow_smul hzv N
  exact eq_one_of_mulVec_eq_smul_of_apply_eq hv hzv
    (Matrix.apply_eq_of_map_mulVec_eq_smul_of_pos (κ ^ N).transitionMatrix_mem_rowStochastic
      hpos (by rw [norm_pow, hz1, one_pow]) hNv)

/-- **Positivity of the absolute spectral gap.** An irreducible Markov kernel on a finite state
space has `γ⋆ > 0` exactly when it is aperiodic. -/
theorem absSpectralGap_pos_iff : 0 < κ.absSpectralGap ↔ κ.IsAperiodic := by
  refine ⟨fun h ↦ ?_, fun hκ ↦ ?_⟩
  · -- A state of period `m ≥ 2` makes a primitive `m`-th root of unity an eigenvalue.
    by_contra hκ
    obtain ⟨x, hx⟩ := not_forall.1 (mt isAperiodic_iff.2 hκ)
    have hm : 1 < κ.period x := by have := period_ne_zero (κ := κ) x; lia
    have hζ := Complex.isPrimitiveRoot_exp _ (period_ne_zero (κ := κ) x)
    have h1 := norm_le_one_sub_absSpectralGap
      (mem_spectrum_of_pow_period_eq_one x hζ.pow_eq_one) (hζ.ne_one hm)
    rw [hζ.norm'_eq_one (period_ne_zero (κ := κ) x)] at h1
    linarith
  · -- Every eigenvalue other than `1` has modulus less than `1`.
    by_cases h : ∃ z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ)), z ≠ 1
    · obtain ⟨z, hz, hz1, hnorm⟩ := exists_norm_eq_one_sub_absSpectralGap h
      have hlt : ‖z‖ < 1 := (norm_le_one_of_mem_spectrum hz).lt_of_ne fun h1 ↦
        hz1 (hκ.eq_one_of_mem_spectrum_of_norm_eq_one hz h1)
      linarith
    · push Not at h
      rw [absSpectralGap_eq_one_of_subset h]
      exact one_pos

end Irreducible

end ProbabilityTheory.Kernel
