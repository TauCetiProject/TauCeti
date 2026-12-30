/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Mask
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Product
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.FirstChaos.Product.Truncation

/-!
# Complex interpolation of cotype and mask constants

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces, let `0 < θ < 1`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` with `1 ≤ p₀, p₁ ≤ ∞` and `p < ∞`. Let `ν` be a law on `ℂ` whose
independent copies `z₁, …, zₙ` are biorthogonal to themselves at `p₀` and `p₁`, and suppose that the
projections `f ↦ ∑ᵢ zᵢ ⊗ E(conj(zᵢ) f)` have norm at most `K₀` on `L^{p₀}(X₀)` and at most `K₁` on
`L^{p₁}(X₁)`, for every `n`. Random signs and uniform complex phases are biorthogonal to themselves
at every exponent, and standard Gaussian variables at every exponent strictly between one and
infinity (`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`,
`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`). For random signs or uniform
complex phases and `1 < pₖ < ∞`, a finite bound on the projection norms on `L^{pₖ}(Xₖ)` uniform
in `n` is equivalent to K-convexity of `Xₖ`.

* `TauCeti.TypeCotype.cot_complexMethodSpace_le`: if `1 / q = (1 - θ) / q₀ + θ / q₁` with `q < ∞`,
  then the cotype `q` constant of `[X₀, X₁]_θ` with moment `p` is at most
  `(K₀ c₀) ^ (1 - θ) (K₁ c₁) ^ θ`, where `cₖ` is the cotype `qₖ` constant of `Xₖ` with moment `pₖ`.
  `TauCeti.TypeCotype.cotypeAt_complexMethodSpace_le` is the bound for a fixed number of vectors.
* `TauCeti.TypeCotype.maskConst_complexMethodSpace_le`: for a symmetric law on the unit circle, the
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

All constants take values in `[0, ∞]` and may be infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.15–7.4.17 and 7.5.16–7.5.17, pp. 118–121 and 141–142.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.TypeCotype

section Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure ℂ} {n : ℕ} {s : ℝ≥0∞}

/-- The finite cotype inequality at a fixed length, for a law whose independent copies are
biorthogonal to themselves. Unlike for general laws, the constant may be infinite, since a vanishing
random norm forces the coefficients to vanish. -/
private theorem ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt [CompleteSpace E]
    [IsProbabilityMeasure ν] {q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)]
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) s
      (Measure.pi fun _ ↦ ν)) (x : Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s n * lawNorm ν s x := by
  classical
  rcases eq_or_ne (lawNorm ν s x) 0 with h0 | h0
  · have hsum : ∑ i, (ContinuousLinearMap.toSpanSingleton ℂ (x i)).compLp
        ((h.memLp_left i).toLp fun z : Fin n → ℂ ↦ z i) = 0 := by
      rw [← synthesisLp_eq_sum_compLp h.memLp_left, ← eNorm_eq_zero, enorm_synthesisLp,
        jointSumNorm_def, ← lawNorm_def, h0]
    have hx : x = 0 := funext fun j ↦ by
      rw [← integral_conj_smul_sum_toSpanSingleton_compLp _ _ h.integral_toLp_mul_conj x j, hsum]
      simp
    simp [hx]
  · refine (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ?_)).1 (div_le_cotypeAt x)
    rw [lawNorm_def]
    exact (memLp_sum_smul_const h.memLp_left x).eLpNorm_ne_top

/-- The `ℓ^q` norm of a tuple is the norm of a coefficient sum in the indicators of points, for the
counting measure. -/
private theorem eLpNorm_count_sum_ite_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] (x : Fin n → E) :
    eLpNorm (fun j ↦ ∑ i, (if j = i then 1 else 0 : ℂ) • x i) q Measure.count =
      ENNReal.ofReal ‖WithLp.toLp q x‖ := by
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ofReal_norm, eLpNorm_count_eq_enorm_toLp]

/-- The double random norm is the norm of a coefficient sum in the products of a row and a column
coordinate. -/
private theorem doubleNorm_eq_eLpNorm_sum (x : Fin n × Fin n → E) :
    doubleNorm ν s x = eLpNorm (fun z : (Fin n → ℂ) × (Fin n → ℂ) ↦
      ∑ k, (z.1 k.1 * z.2 k.2) • x k) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  simp only [doubleNorm_def, Fintype.sum_prod_type]

/-- The mask inequality as an estimate between coefficient sums in products of coordinates. -/
private theorem eLpNorm_sum_mul_smul_le_maskConst_mul [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) {M : Mask} {a : Fin n × Fin n → ℂ} (ha : M.Allowed a)
    (x : Fin n × Fin n → E) :
    eLpNorm (fun z : (Fin n → ℂ) × (Fin n → ℂ) ↦ ∑ k, (a k * (z.1 k.1 * z.2 k.2)) • x k) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) ≤
      maskConst E M ν s * eLpNorm (fun z : (Fin n → ℂ) × (Fin n → ℂ) ↦
        ∑ k, (z.1 k.1 * z.2 k.2) • x k) s
          ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  have h := doubleNorm_smul_le_maskConst_mul (s := s) hν x ha
  rw [doubleNorm_eq_eLpNorm_sum, doubleNorm_eq_eLpNorm_sum] at h
  simpa only [Pi.smul_apply', smul_smul, mul_comm (a _)] using h

/-- The norm of the finite projection for double random sums is at most the square of the norm for
single random sums. -/
private theorem enorm_truncation_prod_univ_le {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [SFinite μ] [Fact (1 ≤ s)] {a b : Fin n → S → ℂ} (h : BiorthogonalAt a b s μ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {K : ℝ≥0∞}
    (hK : ‖h.truncation E Finset.univ‖ₑ ≤ K) :
    ‖(h.prod h).truncation E Finset.univ‖ₑ ≤ K ^ 2 := by
  have hle := h.norm_truncation_prod_le h (E := E) Finset.univ Finset.univ
  rw [Finset.univ_product_univ] at hle
  calc ‖(h.prod h).truncation E Finset.univ‖ₑ
      = ENNReal.ofReal ‖(h.prod h).truncation E Finset.univ‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖h.truncation E Finset.univ‖ * ‖h.truncation E Finset.univ‖) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ‖h.truncation E Finset.univ‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (norm_nonneg (h.truncation E Finset.univ)), ofReal_norm, sq]
    _ ≤ K ^ 2 := by gcongr

end Test

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T2Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) {ν : Measure ℂ} [IsProbabilityMeasure ν]
  {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] {θ : ℝ}

/-- **Interpolating cotype at a fixed length.** The cotype constant of `[X₀, X₁]_θ` for `n` vectors
is at most the geometric mean of those of `X₀` and `X₁`, each multiplied by the norm of the
projection onto the sums of `n` independent copies of the law. The sequence exponents `q₀, q₁` and
the moments `p₀, p₁` are independent of each other. -/
theorem cotypeAt_complexMethodSpace_le {n : ℕ}
    (h₀ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₁
      (Measure.pi fun _ ↦ ν))
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hq_top : q ≠ ∞) :
    cotypeAt (C.ComplexMethodSpace θ) ν q p n ≤
      (‖h₀.truncation X₀ Finset.univ‖ₑ * cotypeAt X₀ ν q₀ p₀ n) ^ (1 - θ) *
        (‖h₁.truncation X₁ Finset.univ‖ₑ * cotypeAt X₁ ν q₁ p₁ n) ^ θ := by
  rw [cotypeAt_def]
  refine iSup_le fun y ↦ ENNReal.div_le_of_le_mul ?_
  -- The coordinates of `ℓ^q` are the indicators of points for the counting measure.
  have h := C.eLpNorm_sum_smul_complexMethodSpace_le h₀ h₁ (t := Finset.univ)
    (ν := (Measure.count : Measure (Fin n))) (γ := fun i j : Fin n ↦ if j = i then (1 : ℂ) else 0)
    (r₀ := q₀) (r₁ := q₁) (M₀ := cotypeAt X₀ ν q₀ p₀ n) (M₁ := cotypeAt X₁ ν q₁ p₁ n)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ .of_discrete) (fun x ↦ ?_) (fun x ↦ ?_)
    hθ hp hp_top hq hq_top y
  · rwa [eLpNorm_count_sum_ite_smul, ← lawNorm_def] at h
  · rw [eLpNorm_count_sum_ite_smul, ← lawNorm_def]
    exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₀ x
  · rw [eLpNorm_count_sum_ite_smul, ← lawNorm_def]
    exact ofReal_norm_toLp_le_cotypeAt_mul_of_biorthogonalAt h₁ x

/-- **Interpolating cotype.** Let the projections onto the sums of independent copies of the law be
bounded by `K₀` on `L^{p₀}(X₀)` and by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Write `cₖ`
for the cotype `qₖ` constant of `Xₖ` with moment `pₖ`. For `1 / q = (1 - θ) / q₀ + θ / q₁`, the
cotype `q` constant of `[X₀, X₁]_θ` with moment `p` is at most `(K₀ c₀) ^ (1 - θ) * (K₁ c₁) ^ θ`
in `[0, ∞]`. When this bound is finite, `[X₀, X₁]_θ` has cotype `q` for the given law and moment. -/
theorem cot_complexMethodSpace_le
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₁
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

/-- Interpolation of an estimate for double sums that multiplies the coefficients by a scalar array.
The projection for double sums enters with the square of the norm for single sums. -/
private theorem eLpNorm_sum_mul_smul_complexMethodSpace_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [SFinite μ] {n : ℕ} {α β : Fin n → S → ℂ} (h₀ : BiorthogonalAt α β p₀ μ)
    (h₁ : BiorthogonalAt α β p₁ μ) {K₀ K₁ M₀ M₁ : ℝ≥0∞}
    (hK₀ : ‖h₀.truncation X₀ Finset.univ‖ₑ ≤ K₀) (hK₁ : ‖h₁.truncation X₁ Finset.univ‖ₑ ≤ K₁)
    {a : Fin n × Fin n → ℂ}
    (hM₀ : ∀ x : Fin n × Fin n → X₀,
      eLpNorm (fun z : S × S ↦ ∑ k, (a k * (α k.1 z.1 * α k.2 z.2)) • x k) p₀ (μ.prod μ) ≤
        M₀ * eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • x k) p₀ (μ.prod μ))
    (hM₁ : ∀ x : Fin n × Fin n → X₁,
      eLpNorm (fun z : S × S ↦ ∑ k, (a k * (α k.1 z.1 * α k.2 z.2)) • x k) p₁ (μ.prod μ) ≤
        M₁ * eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • x k) p₁ (μ.prod μ))
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (y : Fin n × Fin n → C.ComplexMethodSpace θ) :
    eLpNorm (fun z : S × S ↦ ∑ k, (a k * (α k.1 z.1 * α k.2 z.2)) • y k) p (μ.prod μ) ≤
      (K₀ ^ 2 * M₀) ^ (1 - θ) * (K₁ ^ 2 * M₁) ^ θ *
        eLpNorm (fun z : S × S ↦ ∑ k, (α k.1 z.1 * α k.2 z.2) • y k) p (μ.prod μ) := by
  refine (C.eLpNorm_sum_smul_complexMethodSpace_le (h₀.prod h₀) (h₁.prod h₁) (t := Finset.univ)
    (γ := fun (k : Fin n × Fin n) (z : S × S) ↦ a k * (α k.1 z.1 * α k.2 z.2))
    (fun k _ ↦ ((h₀.prod h₀).memLp_left k).const_mul (a k))
    (fun k _ ↦ ((h₁.prod h₁).memLp_left k).const_mul (a k)) hM₀ hM₁ hθ hp hp_top hp hp_top
    y).trans ?_
  have hθ₀ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le
  gcongr
  · exact enorm_truncation_prod_univ_le h₀ X₀ hK₀
  · exact hθ.1.le
  · exact enorm_truncation_prod_univ_le h₁ X₁ hK₁

/-- **Interpolating mask constants.** Let the law be symmetric and carried by the unit circle, and
let the projections onto the sums of independent copies of it be bounded by `K₀` on `L^{p₀}(X₀)` and
by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Then the contraction constant and the
triangular contraction constant of `[X₀, X₁]_θ` are at most the geometric means of `K₀² M₀` and
`K₁² M₁`, where `M₀` and `M₁` are the constants of `X₀` and `X₁` for the same mask. -/
theorem maskConst_complexMethodSpace_le [ν.IsNegInvariant] (hν : ∀ᵐ z ∂ν, ‖z‖ = 1)
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i z ↦ z i) p₁
      (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (M : Mask) :
    maskConst (C.ComplexMethodSpace θ) M ν p ≤
      (K₀ ^ 2 * maskConst X₀ M ν p₀) ^ (1 - θ) * (K₁ ^ 2 * maskConst X₁ M ν p₁) ^ θ := by
  refine maskConst_le_of_forall fun n y a ha ↦ ?_
  have hmask : doubleNorm ν p (a • y) = eLpNorm (fun z : (Fin n → ℂ) × (Fin n → ℂ) ↦
      ∑ k, (a k * (z.1 k.1 * z.2 k.2)) • y k) p
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
    simp only [doubleNorm_eq_eLpNorm_sum, Pi.smul_apply', smul_smul, mul_comm (a _)]
  rw [hmask, doubleNorm_eq_eLpNorm_sum]
  exact eLpNorm_sum_mul_smul_complexMethodSpace_le C (h₀ n) (h₁ n) (hK₀ n) (hK₁ n)
    (eLpNorm_sum_mul_smul_le_maskConst_mul hν ha) (eLpNorm_sum_mul_smul_le_maskConst_mul hν ha)
    hθ hp hp_top y

end TauCeti.TypeCotype
