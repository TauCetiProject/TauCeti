/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Positive operators and random norms of scalar functions

Let `D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be a positive operator, `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`. For
independent coefficients `zᵢ` in `𝕜 = ℝ` or `ℂ` with a common law `ν` and a random moment
`1 ≤ r ≤ ∞`, write `H(a)` for the `Lʳ` norm of `∑ i, zᵢ aᵢ`, that is
`MeasureTheory.Measure.lawNorm ν r a`. The mixed norm of a finite tuple `f₁, …, fₙ` of functions in
`Lᵖ(μ)` is the `Lᵖ(μ)` norm of `s ↦ H(f₁(s), …, fₙ(s))`.

* `ContinuousLinearMap.IsPositiveOnLp.eLpNorm_lawNorm_ofReal_apply_le`: applying `D` to every
  member of a tuple of real functions multiplies the mixed norm by at most `‖D‖`, for every law
  with finite `r`-th moment. No relation between `p`, `q` and `r` is needed.
* `ContinuousLinearMap.IsPositiveOnLp.eLpNorm_lawNorm_apply_le_of_ae_norm_le`: for a
  field-symmetric law with finite `r`-th moment, such as signs, phases or, for `r < ∞`, standard
  Gaussians, the same bound holds for `𝕜`-valued functions when a different operator `Tᵢ` is
  applied to each `fᵢ`, provided that `|Tᵢ φ| ≤ D |φ|` almost everywhere for every `φ`.

The first estimate is the norm bound for the extension of `D` to functions with values in the
Banach space `Lʳ` of the coefficients, applied to `∑ i, fᵢ ⊗ zᵢ`. The second follows from it by the
contraction principle at each point of the two measure spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 170–172.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti
open scoped ENNReal TensorProduct

namespace ContinuousLinearMap

variable {𝕜 S R ι : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R] [Fintype ι]
  {μ : Measure S} {μ' : Measure R} {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q r : ℝ≥0∞}

/-- For a finite tuple `φ` of real functions in `Lᵖ(m)`, the norm of `∑ i, φ i ⊗ zᵢ` in
`Lᵖ(m; Lʳ)`, with `zᵢ` the coordinates of the product law, is the mixed norm of `φ`. -/
private theorem eNorm_tensorToLp_sum_tmul_synthesisLp [Fact (1 ≤ r)] [DecidableEq ι]
    (hr : MemLp id r ν) {X : Type*} [MeasurableSpace X] {m : Measure X} (φ : ι → Lp ℝ p m) :
    ‖Lp.tensorToLp ℝ (Lp 𝕜 r (Measure.pi fun _ : ι ↦ ν)) p m (∑ i, φ i ⊗ₜ synthesisLp (fun i : ι ↦
      hr.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i))
        (Pi.single i (1 : 𝕜)))‖ₑ =
      eLpNorm (fun x ↦ lawNorm ν r fun i ↦ (φ i x : 𝕜)) p m := by
  set L := synthesisLp (X := 𝕜) fun i : ι ↦
    hr.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  have hL (c : ι → ℝ) : ∑ i, c i • L (Pi.single i 1) = L fun i ↦ (c i : 𝕜) := by
    simp_rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), ← map_smul, ← _root_.map_sum,
      ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Finset.univ_sum_single fun i ↦ (c i : 𝕜)]
  simp only [_root_.map_sum, Lp.tensorToLp_tmul]
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ φ fun i ↦
    L (Pi.single i 1)] with x hx
  rw [hx, hL, eNorm_synthesisLp_coordinates hr]

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] {D : Lp ℝ p μ →L[ℝ] Lp ℝ q μ'}

/-- **Positive operators bound mixed random norms.** Let `D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be a positive
operator, `p < ∞`, and let `ν` be a probability law on `𝕜` with finite `r`-th moment,
`1 ≤ r ≤ ∞`. Applying `D` to every member of a finite tuple of real functions multiplies the
`Lᵖ(μ)` norm of the pointwise `r`-th random norms by at most `‖D‖`. -/
theorem IsPositiveOnLp.eLpNorm_lawNorm_ofReal_apply_le (hD : D.IsPositiveOnLp) (hp : p ≠ ∞)
    (hr₁ : 1 ≤ r) (hr : MemLp id r ν) (f : ι → Lp ℝ p μ) :
    eLpNorm (fun t ↦ lawNorm ν r fun i ↦ (D (f i) t : 𝕜)) q μ' ≤
      ‖D‖ₑ * eLpNorm (fun s ↦ lawNorm ν r fun i ↦ (f i s : 𝕜)) p μ := by
  classical
  have : Fact (1 ≤ r) := ⟨hr₁⟩
  have hext := hD.hasTensorExtension (Lp 𝕜 r (Measure.pi fun _ : ι ↦ ν)) hp
  rw [← eNorm_tensorToLp_sum_tmul_synthesisLp hr, ← eNorm_tensorToLp_sum_tmul_synthesisLp hr]
  -- The extension of `D` sends `∑ i, f i ⊗ zᵢ` to `∑ i, D (f i) ⊗ zᵢ`.
  have hsum (z : ι → Lp 𝕜 r (Measure.pi fun _ : ι ↦ ν)) :
      Lp.tensorToLp ℝ _ q μ' (∑ i, D (f i) ⊗ₜ z i) =
        tensorExtension (Lp 𝕜 r (Measure.pi fun _ : ι ↦ ν)) D
          (Lp.tensorToLp ℝ _ p μ (∑ i, f i ⊗ₜ z i)) := by
    rw [hext.tensorExtension_tensorToLp]
    simp only [_root_.map_sum, LinearMap.rTensor_tmul, coe_coe]
  rw [hsum]
  refine (le_opENorm _ _).trans ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (hD.norm_tensorExtension_le hp)

/-- **Domination by a positive operator.** Let `D : Lᵖ(μ; ℝ) → L^q(μ'; ℝ)` be positive, `p < ∞`,
and let `Tᵢ : Lᵖ(μ) → L^q(μ')` be finitely many operators over `𝕜` with `|Tᵢ φ| ≤ D |φ|` almost
everywhere for every `φ`. For a field-symmetric probability law with finite `r`-th moment,
`1 ≤ r ≤ ∞`, applying `Tᵢ` to the `i`-th member of a tuple multiplies the `Lᵖ(μ)` norm of the
pointwise `r`-th random norms by at most `‖D‖`. -/
theorem IsPositiveOnLp.eLpNorm_lawNorm_apply_le_of_ae_norm_le (hD : D.IsPositiveOnLp)
    (hp : p ≠ ∞) (hν : SymmetricLaw 𝕜 id ν) (hr₁ : 1 ≤ r) (hr : MemLp id r ν)
    {T : ι → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q μ'}
    (hT : ∀ i φ, ∀ᵐ t ∂μ', ‖T i φ t‖ ≤ D (Lp.normLp φ) t) (f : ι → Lp 𝕜 p μ) :
    eLpNorm (fun t ↦ lawNorm ν r fun i ↦ T i (f i) t) q μ' ≤
      ‖D‖ₑ * eLpNorm (fun s ↦ lawNorm ν r fun i ↦ f i s) p μ := by
  -- The random norm of a scalar tuple is monotone in the moduli of the entries.
  have hmono {a b : ι → 𝕜} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) : lawNorm ν r a ≤ lawNorm ν r b := by
    simpa only [smul_eq_mul, mul_one] using lawNorm_smul_mono hν hr₁ hab (1 : ι → 𝕜)
  calc eLpNorm (fun t ↦ lawNorm ν r fun i ↦ T i (f i) t) q μ'
      ≤ eLpNorm (fun t ↦ lawNorm ν r fun i ↦ (D (Lp.normLp (f i)) t : 𝕜)) q μ' := by
        refine eLpNorm_mono_eNorm_ae (measurable_lawNorm_apply fun i ↦
          Lp.stronglyMeasurable _).aestronglyMeasurable ?_
        filter_upwards [ae_all_iff.2 fun i ↦ hT i (f i)] with t ht
        simp only [eNorm_eq_self]
        exact hmono fun i ↦ (ht i).trans (by simpa using le_abs_self _)
    _ ≤ ‖D‖ₑ * eLpNorm (fun s ↦ lawNorm ν r fun i ↦ (Lp.normLp (f i) s : 𝕜)) p μ :=
        hD.eLpNorm_lawNorm_ofReal_apply_le hp hr₁ hr _
    _ ≤ ‖D‖ₑ * eLpNorm (fun s ↦ lawNorm ν r fun i ↦ f i s) p μ := by
        gcongr
        refine eLpNorm_mono_eNorm_ae (measurable_lawNorm_apply fun i ↦
          RCLike.continuous_ofReal.comp_stronglyMeasurable
            (Lp.stronglyMeasurable _)).aestronglyMeasurable ?_
        filter_upwards [ae_all_iff.2 fun i ↦ Lp.coeFn_normLp (f i)] with s hs
        simp only [eNorm_eq_self]
        exact hmono fun i ↦ by rw [hs i, RCLike.norm_ofReal, abs_norm]

end ContinuousLinearMap
