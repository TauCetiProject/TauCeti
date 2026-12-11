/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.Martingale.TypeCotype.Matrix
import TauCeti.Probability.Martingale.TypeCotype.OnCover

/-!
# Real interpolation of martingale type and cotype

Let `(X₀, X₁)` be a compatible couple of real Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ < ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and let `S(X₀, X₁)` be the Lions–Peetre second mean space
`TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`, Lions and Peetre's description, up to equivalent
norms, of the real interpolation space `(X₀, X₁)_{θ,p}`. Martingale type and cotype interpolate:

* if `X₀` has martingale type `p₀` and `X₁` has martingale type `p₁`, each with equal inner and
  outer exponents and constants `C₀` and `C₁`, then `S(X₀, X₁)` has martingale type `p` with
  constant `2 C₀ ^ (1 - θ) C₁ ^ θ` (`TauCeti.martingaleTypeBound_meanSpace`);
* if `X₀` has martingale cotype `p₀` and `X₁` has martingale cotype `p₁`, then `S(X₀, X₁)` has
  martingale cotype `p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`
  (`TauCeti.martingaleCotypeBound_meanSpace`).

Both bounds are tested on finite probability spaces, and it suffices to test them on `Fin N` with
its discrete σ-algebra (`TauCeti.martingaleTypeBound_iff_fin`). There the conditional expectations
act on functions with values in every Banach space by one real matrix
(`TauCeti.condExp_ae_eq_sum_smul`), and so do the maps built from them:

* for cotype, the difference map `f ↦ (E₀ f, E₁ f - E₀ f, …, E_N f - E_{N-1} f)`, from
  `Lᵖ(Ω; X)` to `Lᵖ(Ω × {0, …, N}; X)`, has norm at most the cotype constant at the diagonal
  exponent, by conditional contraction;
* for type, the synthesis map `(u₀, …, u_N) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j` has norm at
  most twice the type constant
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`).

The matrices and these two bounds (`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`) do not depend on the
interpolation method. The matrices are bounded on `L^{p₀}` of `X₀` and on `L^{p₁}` of `X₁`, so
they are bounded on `Lᵖ` of the second mean space with the geometric mean of the two bounds
(`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`). The difference map sends the terminal
value of a martingale to its differences, and the synthesis map sends the differences back to the
terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244, and Proposition 2.4.17, p. 113.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section Exponent

variable {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}

/-- An interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁` with `0 < θ < 1` is finite when `p₀`
is. -/
private theorem ne_top_of_inv_eq (hθ : θ ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) : p ≠ ∞ :=
  fun h ↦ hp₀ ((eq_top_iff_of_inv_eq hθ hp).1 h).1

/-- An interpolated exponent of exponents `p₀, p₁ ≥ 1` with `p₀` finite has positive real part. -/
private theorem toReal_pos_of_inv_eq (hθ : θ ∈ Set.Ioo 0 1) (h₀ : 1 ≤ p₀) (h₁ : 1 ≤ p₁)
    (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le
    (one_le_of_inv_eq h₀ h₁ (Set.Ioo_subset_Icc_self hθ) hp)).ne' (ne_top_of_inv_eq hθ hp₀ hp)

/-- A finite exponent `r ≥ 1` has real part at least `1`. -/
private theorem one_le_toReal_of_ne_top {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) : 1 ≤ r.toReal := by
  simpa using ENNReal.toReal_mono hr (Fact.out : 1 ≤ r)

end Exponent

section Interpolation

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℝ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Set.Ioo 0 1)]
  {K : Type} [Finite K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}

/-- Martingale type interpolates, tested on a finite discrete probability space. -/
private theorem eLpNorm_le_jumpNorm_of_meanSpace (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) {f : ℕ → K → C.MeanSpace θ p₀ p₁}
    (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) p ν ≤ ↑(2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) * eLpNorm (jumpNorm f n p.toReal) p ν := by
  have := Fintype.ofFinite K
  classical
  have hJ := eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n
    (toReal_pos_of_inv_eq hθ.out hp₀.out hp₁.out hp₀' hp)
  rw [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ.out hp₀' hp)] at hJ
  -- The synthesis matrix applied to the differences, interpolated between the endpoints.
  have h₀' (u : K × Fin (n + 1) → X₀) := h₀.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F)
    (one_le_toReal_of_ne_top hp₀') n u
  have h₁' (u : K × Fin (n + 1) → X₁) := h₁.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F)
    (one_le_toReal_of_ne_top hp₁') n u
  rw [ENNReal.ofReal_toReal hp₀'] at h₀'
  rw [ENNReal.ofReal_toReal hp₁'] at h₁'
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν.prod Measure.count)
    (σ := ν) hp (fun x (z : K × Fin (n + 1)) ↦ diffCoeff ν F z.2 x z.1) h₀' h₁'
    (fun z ↦ jumpDiff f z.2 z.1)
  -- It sends the differences of the martingale to its terminal value.
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      hf.ae_condDiff_jumpDiff_eq] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  rw [eLpNorm_congr_ae hL, ← hJ] at key
  refine key.trans_eq ?_
  -- `(2 C₀) ^ (1 - θ) (2 C₁) ^ θ = 2 C₀ ^ (1 - θ) C₁ ^ θ`.
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
  rw [← ENNReal.coe_rpow_of_nonneg _ h1θ, ← ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le,
    ← ENNReal.coe_mul, NNReal.mul_rpow, NNReal.mul_rpow, mul_mul_mul_comm,
    ← NNReal.rpow_add two_ne_zero, sub_add_cancel, NNReal.rpow_one]

/-- Martingale cotype interpolates, tested on a finite discrete probability space. -/
private theorem eLpNorm_jumpNorm_le_of_meanSpace (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) {f : ℕ → K → C.MeanSpace θ p₀ p₁}
    (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  have := Fintype.ofFinite K
  classical
  have hJ := eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n
    (toReal_pos_of_inv_eq hθ.out hp₀.out hp₁.out hp₀' hp)
  rw [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ.out hp₀' hp)] at hJ
  -- The difference matrix applied to the terminal value, interpolated between the endpoints.
  have h₀' (u : K → X₀) := h₀.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F)
    (one_le_toReal_of_ne_top hp₀') n u
  have h₁' (u : K → X₁) := h₁.eLpNorm_sum_diffCoeff_smul_le (ν := ν) (F := F)
    (one_le_toReal_of_ne_top hp₁') n u
  rw [ENNReal.ofReal_toReal hp₀'] at h₀'
  rw [ENNReal.ofReal_toReal hp₁'] at h₁'
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν)
    (σ := ν.prod Measure.count) hp (fun (z : K × Fin (n + 1)) y ↦ diffCoeff ν F z.2 z.1 y)
    h₀' h₁' (f n)
  -- It sends the terminal value of the martingale to its differences.
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (hf.ae_condDiff_eq_jumpDiff (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  rw [eLpNorm_congr_ae hL, ← hJ] at key
  refine key.trans_eq ?_
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
  rw [← ENNReal.coe_rpow_of_nonneg _ h1θ, ← ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le,
    ← ENNReal.coe_mul]

end Interpolation

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Set.Ioo 0 1)]

/-- **Martingale type interpolates under the real method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale type `p₀` and `X₁`
has martingale type `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then
the Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` has martingale type `p` with
constant `2 C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_meanSpace (C : CompatibleCouple ℝ X₀ X₁ V) (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) :=
  martingaleTypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq Fact.out hp₀ hp)] using
      eLpNorm_le_jumpNorm_of_meanSpace (ν := ν) hp₀ hp₁ hp h₀ h₁ hf n

/-- **Martingale cotype interpolates under the real method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale cotype `p₀` and `X₁`
has martingale cotype `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`,
then the Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` has martingale cotype
`p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_meanSpace (C : CompatibleCouple ℝ X₀ X₁ V) (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq Fact.out hp₀ hp)] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp₀ hp₁ hp h₀ h₁ hf n

end TauCeti
