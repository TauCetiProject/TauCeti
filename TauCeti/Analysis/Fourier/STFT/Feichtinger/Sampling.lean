/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Representative
public import TauCeti.Analysis.FunctionalSpaces.WienerAmalgam
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Wiener amalgam estimates and sampling in Feichtinger's algebra

A uniform bound on sums of translates of the Gaussian transfers by reconstruction
to a bound on sample sums. Applying this on the unit cubes in orthonormal coordinates
bounds the Wiener amalgam norms of the signal and its Fourier transform. In particular,
sampling on a translate of the integer grid defines a bounded map into `ℓ¹`, uniformly
in the translate and the orthonormal basis.

See Faulhuber, *Time-Frequency Analysis*, Definition 8.23 and Proposition 8.25, pp. 116–117.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped FourierTransform ENNReal InnerProductSpace lp

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

local notation "S₀" => FeichtingerAlgebra E
local notation "G" => TimeFrequencyAnalysis.unitGaussian E
local notation "γ" => SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 2 (volume : Measure E)

/-- A bound for finite samples of all translates of the Gaussian gives the same bound
times the Feichtinger norm for the corresponding samples of any signal. -/
theorem sum_norm_repr_le_of_unitGaussian (f : S₀) {α : Type*} (s : Finset α) (p : α → E)
    {C : ℝ} (hC : ∀ y : E, ∑ k ∈ s, ‖G (p k - y)‖ ≤ C) :
    ∑ k ∈ s, ‖repr f (p k)‖ ≤ C * ‖f‖ := by
  let a (k : α) (z : E × E) :=
    stft γ f.toL2 z * ((Real.fourierChar ⟪p k, z.2⟫_ℝ : ℂ) * G (p k - z.1))
  have hi (k : α) (_ : k ∈ s) : Integrable fun z ↦ ‖a k z‖ :=
    (integrable_repr_integrand f (p k)).norm
  calc
    _ ≤ ∑ k ∈ s, ∫ z, ‖a k z‖ := Finset.sum_le_sum fun k _ ↦ by
      rw [repr_apply]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * ‖stft γ f.toL2 z‖ := by
      rw [← integral_finsetSum s hi]
      refine integral_mono (integrable_finsetSum s hi) (f.integrable_stft.norm.const_mul C)
        fun z ↦ ?_
      simp only [a, norm_mul, Circle.norm_coe, one_mul, ← Finset.mul_sum]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, norm_eq_integral_norm_stft]

/-- The Wiener amalgam norm of every translate of the representative is bounded
by a dimension-dependent multiple of the Feichtinger norm. -/
theorem exists_wienerAmalgamENorm_repr_comp_add_right_le (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : OrthonormalBasis ι ℝ E) (x : E) (f : FeichtingerAlgebra E),
      wienerAmalgamENorm (fun y ↦ repr f (b.repr.symm y + x)) ≤ ENNReal.ofReal (C * ‖f‖) := by
  obtain ⟨C, hC, h⟩ := SchwartzMap.exists_wienerAmalgamENorm_comp_add_right_le
    (TimeFrequencyAnalysis.unitGaussian (EuclideanSpace ℝ ι))
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ b x f
  refine (wienerAmalgamENorm_le_ofReal_iff _ (mul_nonneg hC (norm_nonneg _))).2 fun s t ↦ ?_
  refine sum_norm_repr_le_of_unitGaussian f s _ fun z ↦ ?_
  refine le_trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_)
    ((wienerAmalgamENorm_le_ofReal_iff _ hC).1 (h (b.repr (x - z))) s t)
  have he (y : EuclideanSpace ℝ ι) :
      ‖b.repr.symm y + x - z‖ = ‖y + b.repr (x - z)‖ := by
    rw [add_sub_assoc, ← b.repr.norm_map (b.repr.symm y + (x - z)), map_add,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [unitGaussian_apply, finrank_eq_card_basis b.toBasis, finrank_euclideanSpace, he]

/-- The representative and its Fourier transform have Wiener amalgam norms whose sum
is bounded by a dimension-dependent multiple of the Feichtinger norm. -/
theorem exists_wienerAmalgamENorm_repr_add_wienerAmalgamENorm_repr_fourier_le
    (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : OrthonormalBasis ι ℝ E) (f : FeichtingerAlgebra E),
      wienerAmalgamENorm (fun y ↦ repr f (b.repr.symm y)) +
        wienerAmalgamENorm (fun y ↦ repr (𝓕 f) (b.repr.symm y)) ≤
          ENNReal.ofReal (C * ‖f‖) := by
  obtain ⟨C, hC, h⟩ := exists_wienerAmalgamENorm_repr_comp_add_right_le.{u, _} ι
  refine ⟨C + C, add_nonneg hC hC, ?_⟩
  intro E _ _ _ _ _ b f
  simpa only [add_zero, norm_fourier_eq, add_mul,
    ENNReal.ofReal_add (mul_nonneg hC (norm_nonneg _)) (mul_nonneg hC (norm_nonneg _))] using
    add_le_add (h b 0 f) (h b 0 (𝓕 f))

/-- Uniform finite sample bounds for arbitrary translates of the integer grid. -/
theorem exists_sum_norm_repr_sum_intCast_smul_add_le (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : OrthonormalBasis ι ℝ E) (x : E) (f : FeichtingerAlgebra E)
      (s : Finset (ι → ℤ)),
      ∑ k ∈ s, ‖repr f ((∑ i, (k i : ℝ) • b i) + x)‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := exists_wienerAmalgamENorm_repr_comp_add_right_le.{u, _} ι
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ b x f s
  simpa only [Pi.zero_apply, zero_add, ← b.sum_repr_symm, PiLp.toLp_apply] using
    (wienerAmalgamENorm_le_ofReal_iff _ (mul_nonneg hC (norm_nonneg f))).1
      (h b x f) s
      (fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)

/-- The samples of a Feichtinger signal on any translate of the integer grid
are absolutely summable. -/
theorem summable_norm_repr_sum_intCast_smul_add (b : OrthonormalBasis ι ℝ E)
    (x : E) (f : S₀) :
    Summable fun k : ι → ℤ ↦ ‖repr f ((∑ i, (k i : ℝ) • b i) + x)‖ := by
  obtain ⟨_, _, h⟩ := exists_sum_norm_repr_sum_intCast_smul_add_le.{u, _} ι
  exact summable_of_sum_le (fun _ ↦ norm_nonneg _) (h b x f)

/-- Sampling on the integer lattice of `b` translated by `x`, as a map into `ℓ¹`. -/
def sampling (b : OrthonormalBasis ι ℝ E) (x : E) : S₀ →L[ℂ] ℓ¹(ι → ℤ, ℂ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun f := ⟨fun k ↦ repr f ((∑ i, (k i : ℝ) • b i) + x),
        memℓp_gen (by simpa using summable_norm_repr_sum_intCast_smul_add b x f)⟩
      map_add' f g := lp.ext (by funext k; simp)
      map_smul' c f := lp.ext (by funext k; simp) }
    (by
      obtain ⟨C, hC, h⟩ := exists_sum_norm_repr_sum_intCast_smul_add_le.{u, _} ι
      refine ⟨C, fun f ↦ lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg f))
        fun s ↦ ?_⟩
      simpa using h b x f s)

@[simp] theorem sampling_apply (b : OrthonormalBasis ι ℝ E) (x : E) (f : S₀)
    (k : ι → ℤ) : sampling b x f k = repr f ((∑ i, (k i : ℝ) • b i) + x) := (rfl)

/-- The operator norm of sampling is bounded independently of the orthonormal basis
and the translate of the grid. -/
theorem exists_norm_sampling_le (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (b : OrthonormalBasis ι ℝ E) (x : E), ‖sampling b x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_repr_sum_intCast_smul_add_le.{u, _} ι
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ _ _ b x
  refine (sampling b x).opNorm_le_bound hC fun f ↦
    lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg f)) fun s ↦ ?_
  simpa using h b x f s

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra
