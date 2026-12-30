/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal
public import TauCeti.Analysis.Normed.Module.TypeCotype.Biorthogonal
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Complex interpolation of cotype and mask constants

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Let `ν` be a law on `ℂ` whose
independent copies `z₁, …, zₙ` have common biorthogonal tests `bᵢ` at `p₀` and `p₁`. Suppose the
projections `f ↦ ∑ᵢ zᵢ ⊗ E(conj(bᵢ) f)` have norm at most `K₀` on `L^{p₀}(X₀)` and at most `K₁` on
`L^{p₁}(X₁)`, for every `n`. Random signs and uniform complex phases are biorthogonal to themselves
at every exponent, and standard Gaussian variables at every exponent strictly between one and
infinity (`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`,
`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`). For random signs or uniform
complex phases with `bᵢ = zᵢ` and `1 < pₖ < ∞`, a finite bound on the projection norms on
`L^{pₖ}(Xₖ)` uniform in `n` is equivalent to K-convexity of `Xₖ`.

* `TauCeti.TypeCotype.cot_complexMethodSpace_le`: if `1 / q = (1 - θ) / q₀ + θ / q₁` with `q < ∞`,
  then the cotype `q` constant of `[X₀, X₁]_θ` with moment `p` is at most
  `(K₀ c₀) ^ (1 - θ) (K₁ c₁) ^ θ`, where `cₖ` is the cotype `qₖ` constant of `Xₖ` with moment `pₖ`.
  `TauCeti.TypeCotype.cotypeAt_complexMethodSpace_le` is the bound for a fixed number of vectors.
* `TauCeti.TypeCotype.maskConst_complexMethodSpace_le`: for a σ-finite law, the
  contraction constant and the triangular contraction constant of `[X₀, X₁]_θ` with moment `p` are
  at most `(K₀² M₀) ^ (1 - θ) (K₁² M₁) ^ θ`, where `Mₖ` is the constant of `Xₖ` with moment `pₖ`.

Cotype and mask inequalities are estimates between coefficient sums. They are bounds for operators
defined on random sums only, and these operators do not interpolate by themselves, since the random
sums over `[X₀, X₁]_θ` need not be the interpolation space of the random sums over `X₀` and `X₁`.
The projection onto the random sums extends them to the whole Bochner space
(`TauCeti.CompatibleCouple.eLpNorm_sum_smul_complexMethodSpace_le`), and this is how `K₀` and `K₁`
enter. A mask acts on double random sums. The projection onto these is the product of two
projections onto single random sums, so its norm is at most the square by Fubini's theorem
(`TauCeti.BiorthogonalAt.norm_truncation_prod_le`).

The uniform constants take values in `[0, ∞]` and may be infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) {ν : Measure ℂ}
  {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {θ : ℝ}

/-- **Interpolating cotype at a fixed length.** The cotype constant of `[X₀, X₁]_θ` for `n` vectors
is at most the geometric mean of those of `X₀` and `X₁`, each multiplied by the norm of the
projection onto the sums of `n` independent copies of the law. The sequence exponents `q₀, q₁` and
the moments `p₀, p₁` are independent of each other. -/
theorem cotypeAt_complexMethodSpace_le {n : ℕ} {β : Fin n → (Fin n → ℂ) → ℂ}
    (h₀ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) β p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) β p₁
      (Measure.pi fun _ ↦ ν))
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hq_top : q ≠ ∞) :
    cotypeAt (C.ComplexMethodSpace θ) ν q p n ≤
      (‖h₀.truncation X₀ Finset.univ‖ₑ * cotypeAt X₀ ν q₀ p₀ n) ^ (1 - θ) *
        (‖h₁.truncation X₁ Finset.univ‖ₑ * cotypeAt X₁ ν q₁ p₁ n) ^ θ := by
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  rw [cotypeAt_def]
  refine iSup_le fun y ↦ ENNReal.div_le_of_le_mul ?_
  -- The coordinates of `ℓ^q` are the indicators of points for the counting measure.
  have h := C.eLpNorm_sum_smul_complexMethodSpace_le h₀ h₁ (t := Finset.univ)
    (ν := (Measure.count : Measure (Fin n))) (γ := fun i j : Fin n ↦ if j = i then (1 : ℂ) else 0)
    (r₀ := q₀) (r₁ := q₁) (M₀ := cotypeAt X₀ ν q₀ p₀ n) (M₁ := cotypeAt X₁ ν q₁ p₁ n)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ .of_discrete) (fun x ↦ ?_) (fun x ↦ ?_)
    hθ hp hp_top hq hq_top y
  · simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      eLpNorm_count_eq_enorm_toLp, ofReal_norm, ← lawNorm_def] using h
  all_goals
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      eLpNorm_count_eq_enorm_toLp, ← lawNorm_def]
    rw [← ofReal_norm]
  · exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₀ x
  · exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₁ x

/-- **Interpolating cotype.** Let the projections onto the sums of independent copies of the law be
bounded by `K₀` on `L^{p₀}(X₀)` and by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Write `cₖ`
for the cotype `qₖ` constant of `Xₖ` with moment `pₖ`. For `1 / q = (1 - θ) / q₀ + θ / q₁`, the
cotype `q` constant of `[X₀, X₁]_θ` with moment `p` is at most `(K₀ c₀) ^ (1 - θ) * (K₁ c₁) ^ θ`
in `[0, ∞]`. When this bound is finite, `[X₀, X₁]_θ` has cotype `q` for the given law and moment. -/
theorem cot_complexMethodSpace_le {β : ∀ n, Fin n → (Fin n → ℂ) → ℂ}
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₁
      (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hq_top : q ≠ ∞) :
    cot (C.ComplexMethodSpace θ) ν q p ≤
      (K₀ * cot X₀ ν q₀ p₀) ^ (1 - θ) * (K₁ * cot X₁ ν q₁ p₁) ^ θ := by
  rw [cot_def]
  refine iSup_le fun n ↦ (cotypeAt_complexMethodSpace_le C (h₀ n) (h₁ n) hθ hp hp_top hq
    hq_top).trans ?_
  have hθ₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le
  gcongr
  exacts [hK₀ n, cotypeAt_le_cot n, hθ.1.le, hK₁ n, cotypeAt_le_cot n]

/-- **Interpolating mask constants.** Let the projections onto sums of independent copies of a
σ-finite law with common biorthogonal tests be bounded by `K₀` on `L^{p₀}(X₀)` and
by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Then the contraction constant and the
triangular contraction constant of `[X₀, X₁]_θ` are at most the geometric means of `K₀² M₀` and
`K₁² M₁`, where `M₀` and `M₁` are the constants of `X₀` and `X₁` for the same mask. -/
theorem maskConst_complexMethodSpace_le [SigmaFinite ν]
    {β : ∀ n, Fin n → (Fin n → ℂ) → ℂ}
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₁
      (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (M : Mask) :
    maskConst (C.ComplexMethodSpace θ) M ν p ≤
      (K₀ ^ 2 * maskConst X₀ M ν p₀) ^ (1 - θ) * (K₁ ^ 2 * maskConst X₁ M ν p₁) ^ θ := by
  refine maskConst_le_of_forall fun n y a ha ↦ ?_
  rw [doubleNorm_smul_eq_eLpNorm_sum, doubleNorm_eq_eLpNorm_sum]
  refine C.eLpNorm_sum_mul_smul_complexMethodSpace_le (h₀ n) (h₁ n) (hK₀ n) (hK₁ n)
    (M₀ := maskConst X₀ M ν p₀) (M₁ := maskConst X₁ M ν p₁) (a := a)
    (fun x ↦ ?_) (fun x ↦ ?_) hθ hp hp_top y
  · rw [← doubleNorm_smul_eq_eLpNorm_sum, ← doubleNorm_eq_eLpNorm_sum]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (h₀ n) ha x
  · rw [← doubleNorm_smul_eq_eLpNorm_sum, ← doubleNorm_eq_eLpNorm_sum]
    exact doubleNorm_smul_le_maskConst_mul_of_biorthogonalAt (h₁ n) ha x

end TauCeti.TypeCotype
