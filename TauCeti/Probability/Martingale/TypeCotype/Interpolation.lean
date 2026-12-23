/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Comparison
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Matrix
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.Probability.Martingale.TypeCotype.Matrix
import TauCeti.Probability.Martingale.TypeCotype.OnCover

/-!
# Real and complex interpolation of martingale type and cotype

Let `(X₀, X₁)` be a compatible couple of Banach spaces over a normed `ℝ`-algebra `𝕜`, such as
`ℝ` or `ℂ`, let `0 < θ < 1`, `1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`, and let
`S(X₀, X₁)` be the Lions–Peetre second mean space
`TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`, Lions and Peetre's description, up to equivalent
norms, of the real interpolation space `(X₀, X₁)_{θ,p}`. Martingale type and cotype interpolate:

* if `X₀` has martingale type `p₀` and `X₁` has martingale type `p₁`, each with equal inner and
  outer exponents and constants `C₀` and `C₁`, then `S(X₀, X₁)` has martingale type `p` with
  constant `2 C₀ ^ (1 - θ) C₁ ^ θ` (`TauCeti.martingaleTypeBound_meanSpace`);
* if `X₀` has martingale cotype `p₀` and `X₁` has martingale cotype `p₁`, then `S(X₀, X₁)` has
  martingale cotype `p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`
  (`TauCeti.martingaleCotypeBound_meanSpace`).

For cotype one endpoint exponent may also be infinite: since every Banach space has martingale
cotype `∞` with constant `2`, if `X₀` has martingale cotype `p₀ < ∞` then `S(X₀, X₁)` with
exponents `p₀` and `∞` has martingale cotype `p₀ / (1 - θ)` with constant `C₀ ^ (1 - θ) 2 ^ θ`,
whatever `X₁` is (`TauCeti.martingaleCotypeBound_meanSpace_top_right`), and symmetrically
(`TauCeti.martingaleCotypeBound_meanSpace_top_left`). When both exponents are infinite, so is
`p`, and the cotype `∞` bound holds in every Banach space
(`MeasureTheory.Martingale.eLpNorm_jumpMax_top_le`).

The second mean space is isomorphic to the real interpolation space `(X₀, X₁)_{θ,p}` of the
`K`-method (`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`), so all four statements hold for
`(X₀, X₁)_{θ,p}` with the constants multiplied by `48 max(1 / θ, 1 / (1 - θ))`
(`TauCeti.martingaleTypeBound_kMethodSpace`, `TauCeti.martingaleCotypeBound_kMethodSpace`,
`TauCeti.martingaleCotypeBound_kMethodSpace_top_right`,
`TauCeti.martingaleCotypeBound_kMethodSpace_top_left`). More generally, every type or cotype bound
of the second mean space transfers to `(X₀, X₁)_{θ,p}` with this factor
(`TauCeti.martingaleTypeBound_kMethodSpace_of_meanSpace`,
`TauCeti.martingaleCotypeBound_kMethodSpace_of_meanSpace`).

For a compatible couple of complex Banach spaces, the same four statements hold for the complex
interpolation space `[X₀, X₁]_θ` (`TauCeti.CompatibleCouple.ComplexMethodSpace θ`) with the same
constants as for `S(X₀, X₁)`: `TauCeti.martingaleTypeBound_complexMethodSpace`,
`TauCeti.martingaleCotypeBound_complexMethodSpace`,
`TauCeti.martingaleCotypeBound_complexMethodSpace_top_right` and
`TauCeti.martingaleCotypeBound_complexMethodSpace_top_left`. Here the cotype statements with an
infinite exponent concern the same space `[X₀, X₁]_θ`, since the complex method does not depend on
exponents.

Martingale type and cotype concern the underlying real Banach spaces, so the statements take real
normed space structures on `S(X₀, X₁)` and on `(X₀, X₁)_{θ,p}`, compatible with the scalar action
of `𝕜`, as instance arguments; for `𝕜 = ℝ` and `𝕜 = ℂ` they are found automatically.

Both bounds are tested on finite probability spaces, and it suffices to test them on `Fin N` with
its discrete σ-algebra (`TauCeti.martingaleTypeBound_iff_fin`). There the conditional expectations
act on functions with values in every Banach space by one real matrix
(`TauCeti.condExp_ae_eq_sum_smul`), and so do the maps built from them:

* for cotype, the difference map `f ↦ (E₀ f, E₁ f - E₀ f, …, E_N f - E_{N-1} f)`, from
  `Lᵖ(Ω; X)` to `Lᵖ(Ω × {0, …, N}; X)`, has norm at most the cotype constant at the diagonal
  exponent, and at most `2` at the exponent `∞`, by conditional contraction;
* for type, the synthesis map `(u₀, …, u_N) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j` has norm at
  most twice the type constant
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`).

The matrices and these two bounds (`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`) do not depend on the
interpolation method. The matrices are bounded on `L^{p₀}` of `X₀` and on `L^{p₁}` of `X₁`, so
they are bounded on `Lᵖ` of the second mean space with the geometric mean of the two bounds
(`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`), and likewise on `Lᵖ` of the complex
interpolation space (`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`). The
difference map sends the terminal value of a martingale to its differences, and the synthesis map
sends the differences back to the terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244, and Proposition 2.4.17, p. 113.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Chapter 4.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section Tests

variable {K : Type} [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {r : ℝ≥0∞}

/-- The synthesis matrix bound of `TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
stated at a finite exponent `r ≥ 1` of `ℝ≥0∞`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_type [Fact (1 ≤ r)] (hr : r ≠ ∞) {C : ℝ≥0}
    (h : MartingaleTypeBound X r.toReal r.toReal C) (n : ℕ) (u : K × Fin (n + 1) → X) :
    eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) r ν ≤
      ↑(2 * C) * eLpNorm u r (ν.prod Measure.count) := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

/-- The difference matrix bound of `TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`,
stated at a finite exponent `r ≥ 1` of `ℝ≥0∞`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_cotype [Fact (1 ≤ r)] (hr : r ≠ ∞) {C : ℝ≥0}
    (h : MartingaleCotypeBound X r.toReal r.toReal C) (n : ℕ) (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) r
      (ν.prod Measure.count) ≤ C * eLpNorm u r ν := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

omit [Fintype K] [IsProbabilityMeasure ν] [NormedSpace ℝ X] [CompleteSpace X] in
/-- At a finite exponent `r > 0`, the `Lʳ` seminorm of the jump norm is the `Lʳ(ν ⊗ count)`
seminorm of the differences. -/
private theorem eLpNorm_jumpNorm_eq [Finite K] (hr₀ : r ≠ 0) (hr : r ≠ ∞) (f : ℕ → K → X) (n : ℕ) :
    eLpNorm (jumpNorm f n r.toReal) r ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) r (ν.prod Measure.count) := by
  simpa only [ENNReal.ofReal_toReal hr] using
    eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n (ENNReal.toReal_pos hr₀ hr)

/-- **Type from the synthesis matrix.** If the synthesis matrix up to time `n` is bounded by `D`
from `Lʳ(ν ⊗ count; X)` to `Lʳ(ν; X)`, then the terminal value of a martingale is bounded by `D`
times the jump norm. -/
private theorem eLpNorm_le_jumpNorm_of_synthesis (hr₀ : r ≠ 0) (hr : r ≠ ∞) {D : ℝ≥0∞} {n : ℕ}
    (hD : ∀ u : K × Fin (n + 1) → X, eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) r ν ≤
      D * eLpNorm u r (ν.prod Measure.count))
    {f : ℕ → K → X} (hf : Martingale f F ν) :
    eLpNorm (f n) r ν ≤ D * eLpNorm (jumpNorm f n r.toReal) r ν := by
  classical
  -- The synthesis matrix sends the differences of the martingale to its terminal value.
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      hf.ae_condDiff_jumpDiff_eq] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  have key := hD fun z ↦ jumpDiff f z.2 z.1
  rwa [eLpNorm_congr_ae hL, ← eLpNorm_jumpNorm_eq hr₀ hr] at key

/-- **Cotype from the difference matrix.** If the difference matrix up to time `n` is bounded by
`D` from `Lʳ(ν; X)` to `Lʳ(ν ⊗ count; X)`, then the jump norm of a martingale is bounded by `D`
times its terminal value. -/
private theorem eLpNorm_jumpNorm_le_of_difference (hr₀ : r ≠ 0) (hr : r ≠ ∞) {D : ℝ≥0∞} {n : ℕ}
    (hD : ∀ u : K → X, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) r
      (ν.prod Measure.count) ≤ D * eLpNorm u r ν)
    {f : ℕ → K → X} (hf : Martingale f F ν) :
    eLpNorm (jumpNorm f n r.toReal) r ν ≤ D * eLpNorm (f n) r ν := by
  -- The difference matrix sends the terminal value of the martingale to its differences.
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (hf.ae_condDiff_eq_jumpDiff (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  have key := hD (f n)
  rwa [eLpNorm_congr_ae hL, ← eLpNorm_jumpNorm_eq hr₀ hr] at key

end Tests

section Interpolation

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Set.Ioo 0 1)]
  [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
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
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ.out) hp
  -- The synthesis matrix, interpolated between the endpoints.
  refine (eLpNorm_le_jumpNorm_of_synthesis (D := ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ (1 - θ) *
    ((2 * C₁ : ℝ≥0) : ℝ≥0∞) ^ θ) (one_pos.trans_le hp1).ne'
    (ne_top_of_inv_eq hθ.out hp₀' hp) (fun u ↦ ?_) hf).trans_eq ?_
  · have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν.prod Measure.count)
      (σ := ν) hp (fun x (z : K × Fin (n + 1)) ↦ algebraMap ℝ 𝕜 (diffCoeff ν F z.2 x z.1))
      (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₀' h₀ n)
      (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₁' h₁ n) u
    simpa only [algebraMap_smul] using key
  -- `(2 C₀) ^ (1 - θ) (2 C₁) ^ θ = 2 C₀ ^ (1 - θ) C₁ ^ θ`.
  rw [mul_comm 2 C₀, mul_comm 2 C₁, mul_comm 2 (C₀ ^ (1 - θ) * C₁ ^ θ)]
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.out.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le]
  rw [ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.out.1.le hθ.out.2.le]

omit [Finite K] in
/-- Martingale cotype interpolates, tested on a finite discrete probability space: if the
difference matrices up to time `n` are bounded on `L^{p₀}(ν; X₀)` with constant `C₀` and on
`L^{p₁}(ν; X₁)` with constant `C₁`, the jump norm of a martingale with values in the second mean
space is bounded at the interpolated exponent `p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
private theorem eLpNorm_jumpNorm_le_of_meanSpace [Fintype K] (hp_top : p ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0} {n : ℕ}
    (h₀ : ∀ u : K → X₀, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₀
      (ν.prod Measure.count) ≤ C₀ * eLpNorm u p₀ ν)
    (h₁ : ∀ u : K → X₁, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₁
      (ν.prod Measure.count) ≤ C₁ * eLpNorm u p₁ ν)
    {f : ℕ → K → C.MeanSpace θ p₀ p₁} (hf : Martingale f F ν) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ.out) hp
  -- The difference matrix, interpolated between the endpoints.
  refine (eLpNorm_jumpNorm_le_of_difference (D := (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ)
    (one_pos.trans_le hp1).ne' hp_top (fun u ↦ ?_)
    hf).trans_eq ?_
  · have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν)
      (σ := ν.prod Measure.count) hp
      (fun (z : K × Fin (n + 1)) y ↦ algebraMap ℝ 𝕜 (diffCoeff ν F z.2 z.1 y))
      (by simpa only [algebraMap_smul] using h₀) (by simpa only [algebraMap_smul] using h₁) u
    simpa only [algebraMap_smul] using key
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.out.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le]

end Interpolation

section RealMethod

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Set.Ioo 0 1)]

/-- **Martingale type interpolates under the real method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale type `p₀` and `X₁`
has martingale type `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then
the Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` has martingale type `p` with
constant `2 C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)] (hp₀ : p₀ ≠ ∞)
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
theorem martingaleCotypeBound_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq Fact.out hp₀ hp)] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) (ne_top_of_inv_eq Fact.out hp₀ hp) hp
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

/-- **Martingale cotype interpolates under the real method, with an infinite second exponent.**
Let `0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`. If `X₀` has martingale cotype `p₀`,
with equal inner and outer exponents and constant `C₀`, then for every Banach space `X₁` the
Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ ∞` has martingale cotype `p` with
constant `C₀ ^ (1 - θ) 2 ^ θ`. No hypothesis on `X₁` is needed: every Banach space has martingale
cotype `∞`, with constant `2` for the outer exponent `∞`. -/
theorem martingaleCotypeBound_meanSpace_top_right (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ ∞)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ ∞)]
    (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) {C₀ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ ∞) p.toReal p.toReal (C₀ ^ (1 - θ) * 2 ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hp]
  have hp_top : p ≠ ∞ := ne_top_of_inv_eq Fact.out hp₀ hp'
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp_top hp'
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u) hf

/-- **Martingale cotype interpolates under the real method, with an infinite first exponent.**
Let `0 < θ < 1`, `1 ≤ p₁ < ∞` and `1 / p = θ / p₁`. If `X₁` has martingale cotype `p₁`, with
equal inner and outer exponents and constant `C₁`, then for every Banach space `X₀` the
Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ ∞ p₁` has martingale cotype `p` with
constant `2 ^ (1 - θ) C₁ ^ θ`. No hypothesis on `X₀` is needed: every Banach space has martingale
cotype `∞`, with constant `2` for the outer exponent `∞`. -/
theorem martingaleCotypeBound_meanSpace_top_left (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ ∞ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ ∞ p₁)]
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ ∞ p₁) p.toReal p.toReal (2 ^ (1 - θ) * C₁ ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, hp]
  have hp_top : p ≠ ∞ := fun h ↦ hp₁ ((eq_top_iff_of_inv_eq Fact.out hp').1 h).2
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp_top hp'
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

/-! ### The `K`-method

The second mean space and the real interpolation space `(X₀, X₁)_{θ,p}` of the `K`-method are
isomorphic (`TauCeti.CompatibleCouple.MeanSpace.equivKMethodSpace`), so every type and cotype bound
transfers between them, at the cost of the factor `48 max(1 / θ, 1 / (1 - θ))`. -/

section KMethod

variable [Fact (1 ≤ p)]

/-- The distortion of the transfer from the second mean space to the `K`-method: the
antilipschitz constant `4 max(1 / θ, 1 / (1 - θ))` of the inverse isomorphism, times its norm,
which is at most `12`. -/
private theorem distortion_kMethodSpace_le (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (D : ℝ≥0) :
    4 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D *
        ‖(((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
          C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ)‖₊ ≤
      48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D :=
  calc _ ≤ 4 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D * 12 := by
        gcongr
        exact ContinuousLinearMap.opNNNorm_le_bound _ 12 fun z ↦ by
          rw [← NNReal.coe_le_coe]
          exact CompatibleCouple.MeanSpace.norm_equivKMethodSpace_symm_le hp z
    _ = 48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D := by ring

/-- **Martingale type transfers from the second mean space to the `K`-method.** For
`1 / p = (1 - θ) / p₀ + θ / p₁`, a martingale type bound with constant `D` on the second mean
space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` gives the bound with constant
`48 max(1 / θ, 1 / (1 - θ)) D` on the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem martingaleTypeBound_kMethodSpace_of_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {s r : ℝ} (hs : 0 < s)
    {D : ℝ≥0} (h : MartingaleTypeBound (C.MeanSpace θ p₀ p₁) s r D) :
    MartingaleTypeBound (C.KMethodSpace θ p) s r (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D) := by
  let L : C.KMethodSpace θ p →L[ℝ] C.MeanSpace θ p₀ p₁ :=
    ((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
      C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ
  exact (h.of_antilipschitz hs L
    (CompatibleCouple.MeanSpace.antilipschitz_equivKMethodSpace_symm hp)).mono hs le_rfl
    (distortion_kMethodSpace_le C hp D)

/-- **Martingale cotype transfers from the second mean space to the `K`-method.** For
`1 / p = (1 - θ) / p₀ + θ / p₁`, a martingale cotype bound with constant `D` on the second mean
space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` gives the bound with constant
`48 max(1 / θ, 1 / (1 - θ)) D` on the real interpolation space `(X₀, X₁)_{θ,p}`. -/
theorem martingaleCotypeBound_kMethodSpace_of_meanSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.MeanSpace θ p₀ p₁)] [IsScalarTower ℝ 𝕜 (C.MeanSpace θ p₀ p₁)]
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {s r : ℝ} (hs : 0 < s)
    {D : ℝ≥0} (h : MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) s r D) :
    MartingaleCotypeBound (C.KMethodSpace θ p) s r (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * D) := by
  let L : C.KMethodSpace θ p →L[ℝ] C.MeanSpace θ p₀ p₁ :=
    ((CompatibleCouple.MeanSpace.equivKMethodSpace C θ hp).symm :
      C.KMethodSpace θ p →L[𝕜] C.MeanSpace θ p₀ p₁).restrictScalars ℝ
  exact (h.of_antilipschitz hs L
    (CompatibleCouple.MeanSpace.antilipschitz_equivKMethodSpace_symm hp)).mono hs le_rfl
    (distortion_kMethodSpace_le C hp D)

/-- **Martingale type interpolates under the `K`-method.** Let `0 < θ < 1`, `1 ≤ p₀, p₁ < ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale type `p₀` and `X₁` has martingale type
`p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then the real
interpolation space `(X₀, X₁)_{θ,p}` has martingale type `p` with constant
`96 max(1 / θ, 1 / (1 - θ)) C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_kMethodSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (96 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne'
    (ne_top_of_inv_eq Fact.out hp₀ hp)
  exact (martingaleTypeBound_kMethodSpace_of_meanSpace C hp hpos
    (martingaleTypeBound_meanSpace C hp₀ hp₁ hp h₀ h₁)).mono hpos le_rfl (le_of_eq (by ring))

/-- **Martingale cotype interpolates under the `K`-method.** Let `0 < θ < 1`, `1 ≤ p₀, p₁ < ∞`
and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale cotype `p₀` and `X₁` has martingale
cotype `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then the real
interpolation space `(X₀, X₁)_{θ,p}` has martingale cotype `p` with constant
`48 max(1 / θ, 1 / (1 - θ)) C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_kMethodSpace (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ p₁)
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' (ne_top_of_inv_eq Fact.out hp₀ hp))
    (martingaleCotypeBound_meanSpace C hp₀ hp₁ hp h₀ h₁)

/-- **Martingale cotype interpolates under the `K`-method, with an infinite second exponent.**
Let `0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`. If `X₀` has martingale cotype `p₀`,
with equal inner and outer exponents and constant `C₀`, then for every Banach space `X₁` the real
interpolation space `(X₀, X₁)_{θ,p}` has martingale cotype `p` with constant
`48 max(1 / θ, 1 / (1 - θ)) C₀ ^ (1 - θ) 2 ^ θ`. -/
theorem martingaleCotypeBound_kMethodSpace_top_right (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹) {C₀ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (C₀ ^ (1 - θ) * 2 ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ ∞)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ p₀ ∞)
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hp]
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp'
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' (ne_top_of_inv_eq Fact.out hp₀ hp'))
    (martingaleCotypeBound_meanSpace_top_right C hp₀ hp h₀)

/-- **Martingale cotype interpolates under the `K`-method, with an infinite first exponent.**
Let `0 < θ < 1`, `1 ≤ p₁ < ∞` and `1 / p = θ / p₁`. If `X₁` has martingale cotype `p₁`, with
equal inner and outer exponents and constant `C₁`, then for every Banach space `X₀` the real
interpolation space `(X₀, X₁)_{θ,p}` has martingale cotype `p` with constant
`48 max(1 / θ, 1 / (1 - θ)) 2 ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_kMethodSpace_top_left (C : CompatibleCouple 𝕜 X₀ X₁ V)
    [NormedSpace ℝ (C.KMethodSpace θ p)] [IsScalarTower ℝ 𝕜 (C.KMethodSpace θ p)]
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.KMethodSpace θ p) p.toReal p.toReal
      (48 * (max θ⁻¹ (1 - θ)⁻¹).toNNReal * (2 ^ (1 - θ) * C₁ ^ θ)) := by
  let := NormedSpace.restrictScalars ℝ 𝕜 (C.MeanSpace θ ∞ p₁)
  have := IsScalarTower.restrictScalars ℝ 𝕜 (C.MeanSpace θ ∞ p₁)
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, hp]
  have hp_top : p ≠ ∞ := fun h ↦ hp₁ ((eq_top_iff_of_inv_eq Fact.out hp').1 h).2
  exact martingaleCotypeBound_kMethodSpace_of_meanSpace C hp'
    (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp_top)
    (martingaleCotypeBound_meanSpace_top_left C hp₁ hp h₁)

end KMethod

end RealMethod

/-! ### The complex method

For a compatible couple of complex Banach spaces, the complex interpolation space `[X₀, X₁]_θ`
does not depend on exponents, and the scalar matrices act on its finite `Lᵖ` spaces with the
geometric mean of the endpoint bounds
(`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`). So type and cotype interpolate
with the same constants as for the second mean space, with no further distortion. -/

section ComplexMethod

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [hp₀ : Fact (1 ≤ p₀)]
  [hp₁ : Fact (1 ≤ p₁)] {K : Type} [Fintype K] {mK : MeasurableSpace K}
  [DiscreteMeasurableSpace K] {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}

/-- Martingale cotype interpolates under the complex method, tested on a finite discrete
probability space: if the difference matrices up to time `n` are bounded on `L^{p₀}(ν; X₀)` with
constant `C₀` and on `L^{p₁}(ν; X₁)` with constant `C₁`, the jump norm of a martingale with values
in `[X₀, X₁]_θ` is bounded at the interpolated exponent `p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
private theorem eLpNorm_jumpNorm_le_of_complexMethodSpace (hθ : θ ∈ Set.Ioo 0 1) (hp_top : p ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0} {n : ℕ}
    (h₀ : ∀ u : K → X₀, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₀
      (ν.prod Measure.count) ≤ C₀ * eLpNorm u p₀ ν)
    (h₁ : ∀ u : K → X₁, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p₁
      (ν.prod Measure.count) ≤ C₁ * eLpNorm u p₁ ν)
    {f : ℕ → K → C.ComplexMethodSpace θ} (hf : Martingale f F ν) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ) hp
  -- The difference matrix, interpolated between the endpoints.
  refine (eLpNorm_jumpNorm_le_of_difference (D := (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ)
    (one_pos.trans_le hp1).ne' hp_top (fun u ↦ ?_) hf).trans_eq ?_
  · have key := CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le (ρ := ν)
      (σ := ν.prod Measure.count) hθ hp
      (fun (z : K × Fin (n + 1)) y ↦ algebraMap ℝ ℂ (diffCoeff ν F z.2 z.1 y))
      (by simpa only [algebraMap_smul] using h₀) (by simpa only [algebraMap_smul] using h₁) u
    simpa only [algebraMap_smul] using key
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le]

/-- **Martingale type interpolates under the complex method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale type `p₀` and `X₁`
has martingale type `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then
the complex interpolation space `[X₀, X₁]_θ` has martingale type `p` with constant
`2 C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_complexMethodSpace (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal
      (2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq Fact.out Fact.out (Set.Ioo_subset_Icc_self hθ) hp
  have hp_top : p ≠ ∞ := ne_top_of_inv_eq hθ hp₀ hp
  refine martingaleTypeBound_iff_fin.2 fun N ν _ F f hf n ↦ ?_
  rw [ENNReal.ofReal_toReal hp_top]
  -- The synthesis matrix, interpolated between the endpoints.
  refine (eLpNorm_le_jumpNorm_of_synthesis (D := ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ (1 - θ) *
    ((2 * C₁ : ℝ≥0) : ℝ≥0∞) ^ θ) (one_pos.trans_le hp1).ne' hp_top (fun u ↦ ?_) hf).trans_eq ?_
  · have key := CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le
      (ρ := ν.prod Measure.count) (σ := ν) hθ hp
      (fun x (z : Fin N × Fin (n + 1)) ↦ algebraMap ℝ ℂ (diffCoeff ν F z.2 x z.1))
      (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₀ h₀ n)
      (by simpa only [algebraMap_smul] using eLpNorm_sum_diffCoeff_smul_le_of_type hp₁ h₁ n) u
    simpa only [algebraMap_smul] using key
  -- `(2 C₀) ^ (1 - θ) (2 C₁) ^ θ = 2 C₀ ^ (1 - θ) C₁ ^ θ`.
  rw [mul_comm 2 C₀, mul_comm 2 C₁, mul_comm 2 (C₀ ^ (1 - θ) * C₁ ^ θ)]
  simp only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.2 hθ.2.le),
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le]
  rw [ENNReal.mul_rpow_one_sub_mul_mul_rpow hθ.1.le hθ.2.le]

/-- **Martingale cotype interpolates under the complex method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale cotype `p₀` and `X₁`
has martingale cotype `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`,
then the complex interpolation space `[X₀, X₁]_θ` has martingale cotype `p` with constant
`C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_complexMethodSpace (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal (ne_top_of_inv_eq hθ hp₀ hp)] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ (ne_top_of_inv_eq hθ hp₀ hp) hp
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

/-- **Martingale cotype interpolates under the complex method, with an infinite second
exponent.** Let `0 < θ < 1`, `1 ≤ p₀ < ∞` and `1 / p = (1 - θ) / p₀`. If `X₀` has martingale
cotype `p₀`, with equal inner and outer exponents and constant `C₀`, then for every Banach space
`X₁` the complex interpolation space `[X₀, X₁]_θ` has martingale cotype `p` with constant
`C₀ ^ (1 - θ) 2 ^ θ`. No hypothesis on `X₁` is needed: every Banach space has martingale cotype
`∞`, with constant `2` for the outer exponent `∞`. -/
theorem martingaleCotypeBound_complexMethodSpace_top_right (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹)
    {C₀ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (C₀ ^ (1 - θ) * 2 ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, hp]
  have hp_top : p ≠ ∞ := ne_top_of_inv_eq hθ hp₀ hp'
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ hp_top hp'
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₀ h₀ n)
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u) hf

/-- **Martingale cotype interpolates under the complex method, with an infinite first
exponent.** Let `0 < θ < 1`, `1 ≤ p₁ < ∞` and `1 / p = θ / p₁`. If `X₁` has martingale cotype
`p₁`, with equal inner and outer exponents and constant `C₁`, then for every Banach space `X₀`
the complex interpolation space `[X₀, X₁]_θ` has martingale cotype `p` with constant
`2 ^ (1 - θ) C₁ ^ θ`. No hypothesis on `X₀` is needed: every Banach space has martingale cotype
`∞`, with constant `2` for the outer exponent `∞`. -/
theorem martingaleCotypeBound_complexMethodSpace_top_left (C : CompatibleCouple ℂ X₀ X₁ V)
    (hθ : θ ∈ Set.Ioo 0 1) (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal θ * p₁⁻¹) {C₁ : ℝ≥0}
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.ComplexMethodSpace θ) p.toReal p.toReal (2 ^ (1 - θ) * C₁ ^ θ) := by
  have hp' : p⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, zero_add, hp]
  have hp_top : p ≠ ∞ := fun h ↦ hp₁ ((eq_top_iff_of_inv_eq hθ hp').1 h).2
  exact martingaleCotypeBound_iff_fin.2 fun _ ν _ F _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal hp_top] using
      eLpNorm_jumpNorm_le_of_complexMethodSpace (ν := ν) hθ hp_top hp'
        (fun u ↦ by simpa using eLpNorm_sum_diffCoeff_smul_top_le (ν := ν) (F := F) n u)
        (eLpNorm_sum_diffCoeff_smul_le_of_cotype hp₁ h₁ n) hf

end ComplexMethod

end TauCeti
