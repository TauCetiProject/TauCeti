/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Analysis.Fourier.Fejer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Torus.Convolution
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fejér means on the torus

The Fejér kernel of order `N` on the torus `𝕋ᵈ = (ℝ / ℤ)ᵈ` is the product
`K_N(x) = ∏ᵢ F_N(xᵢ)` of the Fejér kernels `TauCeti.fejerKernel` of the circle factors. It is
nonnegative, and its Fourier coefficients are the products of the triangular weights,
`K̂_N(k) = ∏ᵢ (N - |kᵢ|)₊ / N`. So `K_N` is a trigonometric polynomial with frequencies in the box
`[-N, N]ᵈ` and mass at most one, and its coefficients tend to one at every frequency.

The Fejér mean `σ_N f = K_N ⋆ f` of an integrable function `f` with values in a complex normed
space is therefore the trigonometric polynomial `∑ₖ eₖ • K̂_N(k) f̂(k)` over that box
(`UnitAddTorus.fejerMean_apply`). It multiplies every Fourier coefficient of `f` by a scalar
(`UnitAddTorus.mFourierCoeff_fejerMean`), so it keeps every constraint on the frequencies that
`f` occupies. Young's inequality makes it a contraction of `Lᵖ(𝕋ᵈ; E)` for `1 ≤ p ≤ ∞`, and for
`1 ≤ p < ∞` and complete `E` the Fejér means converge to `f` in `Lᵖ`
(`MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub`): they do on trigonometric polynomials,
whose coefficients are eventually multiplied by numbers tending to one, and these are dense.
This approximates an `Lᵖ` function by trigonometric polynomials whose frequencies lie where the
Fourier coefficients of the function do not vanish.

## Main declarations

* `UnitAddTorus.fejerKernel`: the Fejér kernel of the torus, with
  `UnitAddTorus.mFourierCoeff_fejerKernel`, the expansion `UnitAddTorus.ofReal_fejerKernel` and
  the total mass `UnitAddTorus.integral_fejerKernel`.
* `UnitAddTorus.fejerMean`: the Fejér mean, with the coefficient form
  `UnitAddTorus.fejerMean_apply`, the Fourier coefficients `UnitAddTorus.mFourierCoeff_fejerMean`,
  linearity, and the contraction `UnitAddTorus.eLpNorm_fejerMean_le`.
* `MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub`: Fejér means converge in `Lᵖ`.

## References

* L. Fejér, *Untersuchungen über Fouriersche Reihen*, Math. Ann. 58 (1904), 51–69.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press,
  2004, Chapter I, §2.
-/

public noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped Convolution ENNReal Topology

namespace UnitAddTorus

open TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The **Fejér kernel** of order `N` on the torus `𝕋ᵈ`: the product of the Fejér kernels of order
`N` of the circle factors. -/
def fejerKernel (N : ℕ) (x : UnitAddTorus d) : ℝ :=
  ∏ i, TauCeti.fejerKernel N (x i)

/-- The Fejér kernel of the torus is the product of the circle kernels of its coordinates. -/
theorem fejerKernel_def (N : ℕ) (x : UnitAddTorus d) :
    fejerKernel N x = ∏ i, TauCeti.fejerKernel N (x i) := by
  rw [fejerKernel]

/-- The Fejér kernel of the torus is nonnegative. -/
theorem fejerKernel_nonneg (N : ℕ) (x : UnitAddTorus d) : 0 ≤ fejerKernel N x :=
  Finset.prod_nonneg fun i _ ↦ TauCeti.fejerKernel_nonneg N (x i)

/-- The Fejér kernel of the torus is continuous. -/
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel (d := d) N) :=
  continuous_finsetProd _ fun i _ ↦ (TauCeti.continuous_fejerKernel N).comp (continuous_apply i)

/-- The Fejér kernel of order zero of a torus of positive dimension vanishes. -/
@[simp]
theorem fejerKernel_zero [Nonempty d] : fejerKernel (d := d) 0 = 0 := by
  funext x
  rw [fejerKernel_def, TauCeti.fejerKernel_zero, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary d)) rfl

/-- The Fejér kernel of order one of the torus is the constant one. -/
@[simp]
theorem fejerKernel_one : fejerKernel (d := d) 1 = 1 := by
  funext x
  simp [fejerKernel_def]

/-- At the origin the Fejér kernel of order `N` of the torus `𝕋ᵈ` takes the value `N ^ d`. -/
@[simp]
theorem fejerKernel_apply_zero (N : ℕ) :
    fejerKernel N (0 : UnitAddTorus d) = (N : ℝ) ^ Fintype.card d := by
  simp [fejerKernel_def]

/-- The Fejér kernel of positive order of the torus has total mass one. -/
theorem integral_fejerKernel {N : ℕ} (hN : 0 < N) : ∫ x : UnitAddTorus d, fejerKernel N x = 1 := by
  simp_rw [volume_eq_pi_haarAddCircle, fejerKernel_def]
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one fun _ _ ↦ TauCeti.integral_fejerKernel N hN

/-- The Fourier coefficients of the Fejér kernel of the torus are the products
`∏ᵢ (N - |kᵢ|)₊ / N` of the triangular weights of the circle kernel, with natural subtraction. -/
theorem mFourierCoeff_fejerKernel (N : ℕ) (k : d → ℤ) :
    mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k = ∏ i, ((N - (k i).natAbs : ℕ) : ℂ) / N := by
  have hprod (z : UnitAddTorus d) : mFourier (-k) z • (fejerKernel N z : ℂ) =
      ∏ i, AddCircle.fourier (-k i) (z i) • (TauCeti.fejerKernel N (z i) : ℂ) := by
    simp only [mFourier, ContinuousMap.coe_mk, fejerKernel_def, Complex.ofReal_prod, smul_eq_mul,
      Pi.neg_apply, Finset.prod_mul_distrib]
  rw [mFourierCoeff_eq_integral_volume, volume_eq_pi_haarAddCircle]
  simp_rw [hprod]
  refine (integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun i t ↦ AddCircle.fourier (-k i) t • (TauCeti.fejerKernel N t : ℂ))).trans ?_
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← TauCeti.fourierCoeff_fejerKernel (T := 1), AddCircle.fourierCoeff]

/-- The coefficients of the Fejér kernel vanish off the box `[-N, N]ᵈ`. -/
theorem mFourierCoeff_fejerKernel_eq_zero [DecidableEq d] {N : ℕ} {k : d → ℤ}
    (hk : k ∉ Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N) :
    mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k = 0 := by
  rw [Fintype.mem_piFinset] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  rw [mFourierCoeff_fejerKernel]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Finset.mem_Icc] at hi
  rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]

/-- **The Fejér kernel of the torus is a trigonometric polynomial** with frequencies in the box
`[-N, N]ᵈ` and coefficients `∏ᵢ (N - |kᵢ|)₊ / N`. -/
theorem ofReal_fejerKernel [DecidableEq d] (N : ℕ) (x : UnitAddTorus d) :
    (fejerKernel N x : ℂ) = ∑ k ∈ Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N,
      mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k * mFourier k x := by
  have hc : Continuous fun x : UnitAddTorus d ↦ (fejerKernel N x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fejerKernel N)
  have h := hc.eq_of_mFourierCoeff_eq (g := fun x ↦ ∑ k ∈ Fintype.piFinset fun _ ↦
    Finset.Icc (-(N : ℤ)) N, mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k * mFourier k x)
    (by fun_prop) fun k ↦ by
      rw [mFourierCoeff_sum_mul_mFourier]
      split_ifs with hk
      · rfl
      · exact mFourierCoeff_fejerKernel_eq_zero hk
  exact congrFun h x

/-- At every frequency the coefficients of the Fejér kernels of the torus tend to one. -/
theorem tendsto_mFourierCoeff_fejerKernel (k : d → ℤ) :
    Tendsto (fun N : ℕ ↦ mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k) atTop (𝓝 1) := by
  simp_rw [mFourierCoeff_fejerKernel]
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset d))]
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  have h := (tendsto_const_div_atTop_nhds_zero_nat (((k i).natAbs : ℕ) : ℂ)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ((eventually_ge_atTop ((k i).natAbs + 1)).mono fun N hN ↦ ?_)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [Nat.cast_sub (by omega), sub_div, div_self hN0]

/-- The Fejér kernel of the torus has `L¹` norm at most one. -/
theorem eLpNorm_one_fejerKernel_le_one (N : ℕ) :
    eLpNorm (fun x : UnitAddTorus d ↦ (fejerKernel N x : ℂ)) 1 volume ≤ 1 := by
  have hint : Integrable (fun x : UnitAddTorus d ↦ fejerKernel N x) :=
    (continuous_fejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcircle : ∫ x : UnitAddCircle, TauCeti.fejerKernel N x ∂AddCircle.haarAddCircle ≤ 1 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · exact (TauCeti.integral_fejerKernel N (Nat.pos_of_ne_zero hN)).le
  have hnorm (x : UnitAddTorus d) :
      ‖(fejerKernel N x : ℂ)‖ₑ = ENNReal.ofReal (fejerKernel N x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N x)]
  have hmeas : AEStronglyMeasurable (fun x : UnitAddTorus d ↦ (fejerKernel N x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  simp_rw [hnorm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (fejerKernel_nonneg N)),
    ENNReal.ofReal_le_one, volume_eq_pi_haarAddCircle]
  simp_rw [fejerKernel_def]
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ integral_nonneg (TauCeti.fejerKernel_nonneg N))
    fun _ _ ↦ hcircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Fejér mean** of order `N` of a function on the torus: its convolution with the Fejér
kernel `UnitAddTorus.fejerKernel N`. -/
def fejerMean (N : ℕ) (f : UnitAddTorus d → E) : UnitAddTorus d → E :=
  (fun x ↦ (fejerKernel N x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f

/-- The Fejér mean is the convolution with the Fejér kernel. -/
theorem fejerMean_def (N : ℕ) (f : UnitAddTorus d → E) :
    fejerMean N f = (fun x ↦ (fejerKernel N x : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f := by
  rw [fejerMean]

/-- **The Fejér mean of an integrable function is a trigonometric polynomial**: it multiplies the
Fourier coefficient of `f` at each frequency `k` of the box `[-N, N]ᵈ` by the coefficient of the
Fejér kernel. -/
theorem fejerMean_apply [DecidableEq d] {f : UnitAddTorus d → E} (hf : Integrable f) (N : ℕ)
    (x : UnitAddTorus d) :
    fejerMean N f x = ∑ k ∈ Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N,
      mFourier k x • mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k • mFourierCoeff f k := by
  rw [fejerMean]
  conv_lhs => rw [funext (ofReal_fejerKernel N)]
  rw [hf.convolution_sum_mul_mFourier_apply]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

/-- The Fejér means of an integrable function are continuous. -/
theorem continuous_fejerMean {f : UnitAddTorus d → E} (hf : Integrable f) (N : ℕ) :
    Continuous (fejerMean N f) := by
  classical
  rw [funext (fejerMean_apply hf N)]
  fun_prop

/-- **Fejér means are contractions of `Lᵖ(𝕋ᵈ; E)`**, for `1 ≤ p ≤ ∞`, by Young's inequality. -/
theorem eLpNorm_fejerMean_le (N : ℕ) (f : UnitAddTorus d → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fejerMean N f) p volume ≤ eLpNorm f p volume := by
  by_cases hf : AEStronglyMeasurable f volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  have hK : AEStronglyMeasurable (fun x : UnitAddTorus d ↦ (fejerKernel N x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).aestronglyMeasurable
  have hL : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := E)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_lsmul_le)
  calc eLpNorm (fejerMean N f) p volume
      ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := E)‖ₑ *
          eLpNorm (fun x ↦ (fejerKernel N x : ℂ)) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le _ hK hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume :=
        mul_le_mul_left (mul_le_mul' hL (eLpNorm_one_fejerKernel_le_one N)) _
    _ = eLpNorm f p volume := by rw [one_mul, one_mul]

/-- The Fejér mean of the zero function vanishes. -/
@[simp]
theorem fejerMean_zero (N : ℕ) : fejerMean N (0 : UnitAddTorus d → E) = 0 := by
  rw [fejerMean_def, convolution_zero]

/-- The Fejér mean of a scalar multiple is the scalar multiple of the Fejér mean. -/
@[simp]
theorem fejerMean_smul (N : ℕ) (c : ℂ) (f : UnitAddTorus d → E) :
    fejerMean N (c • f) = c • fejerMean N f := by
  rw [fejerMean_def, fejerMean_def, convolution_smul]

/-- The Fejér mean of a sum of integrable functions is the sum of their Fejér means. -/
@[simp]
theorem fejerMean_add {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (N : ℕ) : fejerMean N (f + g) = fejerMean N f + fejerMean N g := by
  classical
  funext x
  simp only [fejerMean_apply (hf.add hg), fejerMean_apply hf, fejerMean_apply hg, Pi.add_apply,
    mFourierCoeff_add hf hg, smul_add, Finset.sum_add_distrib]

/-- The Fejér mean of a difference of integrable functions is the difference of their Fejér
means. -/
@[simp]
theorem fejerMean_sub {f g : UnitAddTorus d → E} (hf : Integrable f) (hg : Integrable g)
    (N : ℕ) : fejerMean N (f - g) = fejerMean N f - fejerMean N g := by
  classical
  funext x
  simp only [fejerMean_apply (hf.sub hg), fejerMean_apply hf, fejerMean_apply hg, Pi.sub_apply,
    mFourierCoeff_sub hf hg, smul_sub, Finset.sum_sub_distrib]

/-- The Fejér mean of a finite sum of integrable functions is the sum of their Fejér means. -/
theorem fejerMean_finsetSum {ι : Type*} (s : Finset ι) {f : ι → UnitAddTorus d → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (N : ℕ) :
    fejerMean N (∑ i ∈ s, f i) = ∑ i ∈ s, fejerMean N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      fejerMean_add (hf i (Finset.mem_insert_self i s))
        (integrable_finsetSum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

variable [CompleteSpace E]

/-- **The Fejér mean multiplies every Fourier coefficient** of an integrable function by the
corresponding coefficient of the Fejér kernel. -/
@[simp]
theorem mFourierCoeff_fejerMean {f : UnitAddTorus d → E} (hf : Integrable f) (N : ℕ)
    (k : d → ℤ) : mFourierCoeff (fejerMean N f) k =
      mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) k • mFourierCoeff f k := by
  classical
  rw [funext (fejerMean_apply hf N), mFourierCoeff_sum_mFourier_smul]
  split_ifs with hk
  · rfl
  · rw [mFourierCoeff_fejerKernel_eq_zero hk, zero_smul]

/-- The Fejér means of a trigonometric polynomial multiply each of its coefficients by the
corresponding coefficient of the Fejér kernel. -/
theorem fejerMean_sum_mFourier_smul (N : ℕ) (s : Finset (d → ℤ)) (a : (d → ℤ) → E) :
    fejerMean N (fun x ↦ ∑ n ∈ s, mFourier n x • a n) =
      fun x ↦ ∑ n ∈ s, mFourier n x • mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) n • a n := by
  have hK : Integrable fun x : UnitAddTorus d ↦ (fejerKernel N x : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  funext x
  rw [fejerMean, hK.convolution_sum_mFourier_smul_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm, mul_smul]

/-- The Fejér means of a trigonometric polynomial converge to it in `Lᵖ(𝕋ᵈ; E)`, for every
exponent `p`, including `p = ∞`. -/
theorem tendsto_eLpNorm_fejerMean_sum_mFourier_smul_sub {p : ℝ≥0∞}
    (s : Finset (d → ℤ)) (a : (d → ℤ) → E) :
    Tendsto (fun N ↦ eLpNorm (fejerMean N (fun x ↦ ∑ n ∈ s, mFourier n x • a n) -
      fun x ↦ ∑ n ∈ s, mFourier n x • a n) p volume) atTop (𝓝 0) := by
  have hsub (N : ℕ) : fejerMean N (fun x ↦ ∑ n ∈ s, mFourier n x • a n) -
      (fun x ↦ ∑ n ∈ s, mFourier n x • a n) = fun x ↦ ∑ n ∈ s, mFourier n x •
        ((mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) n - 1) • a n) := by
    funext x
    simp [fejerMean_sum_mFourier_smul, sub_smul, smul_sub, Finset.sum_sub_distrib]
  have hlim : Tendsto (fun N ↦ ∑ n ∈ s,
      ‖(mFourierCoeff (fun x ↦ (fejerKernel N x : ℂ)) n - 1) • a n‖ₑ) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := s)]
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    have h := (((tendsto_mFourierCoeff_fejerKernel n).sub_const 1).smul_const (a n)).eNorm
    rwa [sub_self, zero_smul, eNorm_zero] at h
  simp_rw [hsub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun _ ↦ eLpNorm_sum_mFourier_smul_le_sum_eNorm s _

/-- **Fejér means converge in `Lᵖ(𝕋ᵈ; E)`**, `1 ≤ p < ∞`, for a complete space `E`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_fejerMean_sub {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {f : UnitAddTorus d → E} (hf : MemLp f p volume) :
    Tendsto (fun N ↦ eLpNorm (fejerMean N f - f) p volume) atTop (𝓝 0) := by
  classical
  have hp1 : 1 ≤ p := Fact.out
  have hint {g : UnitAddTorus d → E} (hg : MemLp g p volume) : Integrable g :=
    hg.integrable hp1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε3 : ε / 3 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨s, a, hfg⟩ := hf.exists_eLpNorm_sub_sum_mFourier_smul_le hp hε3
  set g : UnitAddTorus d → E := fun x ↦ ∑ n ∈ s, mFourier n x • a n
  have hgc : Continuous g := by fun_prop
  have hgLp : MemLp g p volume := hgc.memLp_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_fejerMean_sum_mFourier_smul_sub (p := p) s a)) (ε / 3) (by positivity)]
    with N hN
  have hdecomp : fejerMean N f - f = fejerMean N (f - g) + (fejerMean N g - g) + (g - f) := by
    rw [fejerMean_sub (hint hf) (hint hgLp)]
    abel
  calc eLpNorm (fejerMean N f - f) p volume
      ≤ eLpNorm (fejerMean N (f - g)) p volume + eLpNorm (fejerMean N g - g) p volume +
          eLpNorm (g - f) p volume := by
        rw [hdecomp]
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        exact eLpNorm_add_le hp1
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (eLpNorm_fejerMean_le N (f - g) hp1).trans hfg
        · rw [eLpNorm_sub_comm]
          exact hfg
    _ = ε := ENNReal.add_thirds ε

end UnitAddTorus
