/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.Schatten
import TauCeti.Analysis.Complex.VerticalStrip.PowerBounds
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bilinear
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Complex interpolation of Schatten classes in finite dimension

Let `E`, `F` be finite-dimensional complex Hilbert spaces, `1 ≤ p₀, p₁ ≤ ∞`, `0 ≤ θ ≤ 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`. Then the complex interpolation space of the Schatten couple
`(S_{p₀}(E, F), S_{p₁}(E, F))` is `S_p(E, F)` with equal norms:

`[S_{p₀}(E, F), S_{p₁}(E, F)]_θ = S_p(E, F)`.

This is the matrix case of the interpolation theorem for noncommutative `Lᵖ` spaces (Pisier–Xu,
§2). Combined with the complex interpolation of Bochner spaces it identifies the intermediate
spaces of the couples `(L^{p₀}(S_{p₀}), L^{p₁}(S_{p₁}))`, which is how estimates proved at
dyadic exponents, such as Cotlar's bound for the Hilbert transform on `L^{2ⁿ}(S_{2ⁿ})`, pass to
the exponents in between.

## Main declarations

* `TauCeti.CompatibleCouple.schattenInter`: an operator into a finite-dimensional space, as an
  element of `S_{p₀} ∩ S_{p₁}`.
* `TauCeti.CompatibleCouple.norm_ofInter_schattenInter`: `‖X‖_{[S_{p₀}, S_{p₁}]_θ} = ‖X‖_p`.
* `TauCeti.CompatibleCouple.schattenComplexMethodEquiv`: the linear isometric equivalence
  `[S_{p₀}(E, F), S_{p₁}(E, F)]_θ ≃ₗᵢ[ℂ] S_p(E, F)`, lying over the identity of `E →L[ℂ] F`
  (`TauCeti.CompatibleCouple.toContinuousLinearMap_schattenComplexMethodEquiv_apply`,
  `TauCeti.CompatibleCouple.sumSpaceEmbed_toSum_schattenComplexMethodEquiv_symm_apply`).
* `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_eq_toReal_schattenGauge`: the norm of
  `[S_{p₀}, S_{p₁}]_θ` is the Schatten `p` gauge of the represented operator.

## The argument

For `‖X‖_θ ≤ ‖X‖_p` with `p < ∞`, write `X = U Σ V*` through the right singular basis `(vᵢ)` of `X`
and put `r(z) = 1 + (z - θ) k`, where the slope `k` is chosen so that `1 / pⱼ = r(j) / p`. The
family `X_z = ∑ᵢ σᵢ ^ ((z - θ) k) X Pᵢ`, with `Pᵢ` the projection onto `vᵢ`, is a finite sum of
entire functions times fixed operators with `X_θ = X`, and `X_{j + i t}` has the singular values
`σᵢ ^ r(j)` (`TauCeti.schattenGauge_toContinuousLinearMap_comp_toLin_diagonal_rightSingularBasis`),
so `‖X_{j + i t}‖_{pⱼ} ≤ ‖X‖_p ^ r(j)` (`TauCeti.eLpNorm_le_eLpNorm_rpow` for the counting
measure). Stein's interpolation theorem for the analytic family `λ ↦ λ X_z` out of the trivial
couple `(ℂ, ℂ)` (`TauCeti.CompatibleCouple.isBoundedAnalyticFamily_toSpanSingletonFamily`) gives
the bound. For
`p = ∞`, every endpoint with a positive weight is `∞`, and the log-convexity bound
`‖X‖_θ ≤ ‖X‖_{p₀} ^ (1 - θ) ‖X‖_{p₁} ^ θ` on the intersection suffices.

For the reverse inequality pick, by trace duality, `Y` with `‖Y‖_{p'} ≤ 1` and `tr (Y X) = ‖X‖_p`
(`TauCeti.exists_schattenGauge_le_one_and_trace_comp_eq`). Hölder's inequality at both endpoints
(`TauCeti.norm_trace_comp_le_schattenGauge_mul_schattenGauge`) makes the trace pairing a bilinear
map of norm one from the couples `(S_{p₀}, S_{p₁})` and `(S_{p₀'}, S_{p₁'})` to `(ℂ, ℂ)`, and the
conjugate exponents interpolate in the same way. Calderón's bilinear interpolation theorem and the
first inequality for `Y` then give `‖X‖_p ≤ ‖X‖_θ ‖Y‖_{[S_{p₀'}, S_{p₁'}]_θ} ≤ ‖X‖_θ`.

## References

* G. Pisier and Q. Xu, *Non-commutative `Lᵖ`-spaces*, *Handbook of the Geometry of Banach
  Spaces*, Vol. 2, North-Holland, 2003, §2.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Theorems 4.4.1 and 5.1.1.
-/

public noncomputable section

open Complex Set Module MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple

open TauCeti.Complex.HadamardThreeLines

/-! ### Operators into a finite-dimensional space as elements of the intersection -/

section Inter

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [FiniteDimensional 𝕜 F]
  (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- An operator into a finite-dimensional space lies in every Schatten class, so it is an element
of the intersection `S_{p₀} ∩ S_{p₁}` of the Schatten couple. -/
def schattenInter : (E →L[𝕜] F) →ₗ[𝕜] (schatten 𝕜 E F p₀ p₁).inter where
  toFun X := ⟨(⟨X, mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional p₀ X⟩,
    ⟨X, mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional p₁ X⟩), by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p₀ p₁}

@[simp]
theorem toContinuousLinearMap_fst_schattenInter (X : E →L[𝕜] F) :
    ((schattenInter p₀ p₁ X : SchattenClass 𝕜 p₀ E F × SchattenClass 𝕜 p₁ E F).1
      ).toContinuousLinearMap = X :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_snd_schattenInter (X : E →L[𝕜] F) :
    ((schattenInter p₀ p₁ X : SchattenClass 𝕜 p₀ E F × SchattenClass 𝕜 p₁ E F).2
      ).toContinuousLinearMap = X :=
  (rfl)

theorem toContinuousLinearMap_interFst_schattenInter (X : E →L[𝕜] F) :
    ((schatten 𝕜 E F p₀ p₁).interFst (schattenInter p₀ p₁ X)).toContinuousLinearMap = X := by
  simp

theorem toContinuousLinearMap_interSnd_schattenInter (X : E →L[𝕜] F) :
    ((schatten 𝕜 E F p₀ p₁).interSnd (schattenInter p₀ p₁ X)).toContinuousLinearMap = X := by
  simp

/-- The `S_{p₀}` component of `X ∈ S_{p₀} ∩ S_{p₁}` has norm `‖X‖_{p₀}`. -/
theorem norm_interFst_schattenInter (X : E →L[𝕜] F) :
    ‖(schatten 𝕜 E F p₀ p₁).interFst (schattenInter p₀ p₁ X)‖ = (schattenGauge p₀ X).toReal := by
  rw [OperatorGauge.Carrier.norm_def, toContinuousLinearMap_interFst_schattenInter,
    schattenOperatorGauge_apply]

/-- The `S_{p₁}` component of `X ∈ S_{p₀} ∩ S_{p₁}` has norm `‖X‖_{p₁}`. -/
theorem norm_interSnd_schattenInter (X : E →L[𝕜] F) :
    ‖(schatten 𝕜 E F p₀ p₁).interSnd (schattenInter p₀ p₁ X)‖ = (schattenGauge p₁ X).toReal := by
  rw [OperatorGauge.Carrier.norm_def, toContinuousLinearMap_interSnd_schattenInter,
    schattenOperatorGauge_apply]

/-- Every element of the intersection is the operator it represents. -/
@[simp]
theorem schattenInter_toContinuousLinearMap_fst (x : (schatten 𝕜 E F p₀ p₁).inter) :
    schattenInter p₀ p₁
      (x : SchattenClass 𝕜 p₀ E F × SchattenClass 𝕜 p₁ E F).1.toContinuousLinearMap = x := by
  have hx := mem_schatten_inter_iff.1 x.property
  ext1
  refine Prod.ext (OperatorGauge.Carrier.toContinuousLinearMap_injective ?_)
    (OperatorGauge.Carrier.toContinuousLinearMap_injective ?_)
  · simp
  · simp [hx]

/-- In finite dimension `S_{p₀} ∩ S_{p₁}` consists of all operators. -/
theorem schattenInter_surjective :
    Function.Surjective (schattenInter (𝕜 := 𝕜) (E := E) (F := F) p₀ p₁) :=
  fun x ↦ ⟨_, schattenInter_toContinuousLinearMap_fst x⟩

/-- The element `X ∈ S_{p₀} ∩ S_{p₁}` represents `X` in the sum space. -/
theorem sumSpaceEmbed_fstToSum_interFst_schattenInter (X : E →L[𝕜] F) :
    (schatten 𝕜 E F p₀ p₁).sumSpaceEmbed
      ((schatten 𝕜 E F p₀ p₁).fstToSum ((schatten 𝕜 E F p₀ p₁).interFst
        (schattenInter p₀ p₁ X))) = X := by
  rw [sumSpaceEmbed_fstToSum, schatten_embed₀, toContinuousLinearMap_interFst_schattenInter]

end Inter

/-! ### The analytic family -/

section Family

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- `X D`, where `D` is the diagonal operator with entries `c` in the right singular basis of
`X`. -/
private def diagOp (X : E →L[ℂ] F) (c : Fin (finrank ℂ E) → ℂ) : E →L[ℂ] F :=
  LinearMap.toContinuousLinearMap ((X : E →ₗ[ℂ] F) ∘ₗ
    Matrix.toLin (X : E →ₗ[ℂ] F).rightSingularBasis.toBasis
      (X : E →ₗ[ℂ] F).rightSingularBasis.toBasis (Matrix.diagonal c))

/-- `X D` is linear in the diagonal entries of `D`. -/
private theorem sum_smul_diagOp_single (X : E →L[ℂ] F) (c : Fin (finrank ℂ E) → ℂ) :
    ∑ i, c i • diagOp X (Pi.single i 1) = diagOp X c := by
  set b := (X : E →ₗ[ℂ] F).rightSingularBasis
  have hD : Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal c) =
      ∑ i, c i • Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (Pi.single i 1)) := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [Matrix.toLin_diagonal_apply_self, Pi.single_apply]
  ext x
  simp [diagOp, b, hD, map_sum, map_smul]

private theorem diagOp_one (X : E →L[ℂ] F) : diagOp X 1 = X := by
  ext x
  simp [diagOp]

end Family

/-! ### The inclusion `S_p ⊆ [S_{p₀}, S_{p₁}]_θ` -/

section ComplexMethod

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

/-- On a line where `1 / q = r / p` with `r = 1 + (re z - θ) k ≥ 0`, the member
`X D_z` of the analytic family, `D_z` diagonal with entries `σᵢ ^ ((z - θ) k)`, has
`‖X D_z‖_q ≤ ‖X‖_p ^ r`. -/
private theorem toReal_schattenGauge_diagOp_expSubMulLog_le {k : ℝ} {z : ℂ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hr : 0 ≤ 1 + (z.re - θ) * k)
    (hq : q⁻¹ = ENNReal.ofReal (1 + (z.re - θ) * k) * p⁻¹) (X : E →L[ℂ] F) :
    (schattenGauge q
      (diagOp X fun i ↦ expSubMulLog θ k ((X : E →ₗ[ℂ] F).singularValues i) z)).toReal ≤
      (schattenGauge p X).toReal ^ (1 + (z.re - θ) * k) := by
  rw [diagOp, schattenGauge_toContinuousLinearMap_comp_toLin_diagonal_rightSingularBasis,
    ENNReal.toReal_ofReal (norm_nonneg _), toReal_schattenGauge_eq_norm_toLp p X]
  set σ : Fin (finrank ℂ E) → ℝ := fun i ↦ (X : E →ₗ[ℂ] F).singularValues i
  -- the bound for the counting measure on the index set
  have h := eLpNorm_le_eLpNorm_rpow (μ := Measure.count) hr (f := σ)
    (u := fun i ↦ ‖expSubMulLog θ k (σ i) z‖ * σ i) .of_discrete hq (.of_forall fun i ↦ by
      have hσ := LinearMap.singularValues_nonneg (X : E →ₗ[ℂ] F) i
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hσ), Real.norm_of_nonneg hσ]
      exact norm_expSubMulLog_mul_le θ k hσ z)
  rw [eLpNorm_count_eq_enorm_toLp, eLpNorm_count_eq_enorm_toLp, ← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

omit [FiniteDimensional ℂ E] in
/-- The boundary operators `λ ↦ λ ∑ᵢ aᵢ Yᵢ` of an analytic family into `S_{p₀}` have norm
`‖∑ᵢ aᵢ Yᵢ‖_{p₀}`. -/
private theorem norm_toSpanSingleton_sum_smul_interFst_apply {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (Y : ι → E →L[ℂ] F) (c : ℂ) :
    ‖ContinuousLinearMap.toSpanSingleton ℂ
      (∑ i, a i • (schatten ℂ E F p₀ p₁).interFst (schattenInter p₀ p₁ (Y i))) c‖ =
      (schattenGauge p₀ (∑ i, a i • Y i)).toReal * ‖c‖ := by
  rw [← norm_interFst_schattenInter (p₁ := p₁), ContinuousLinearMap.toSpanSingleton_apply,
    norm_smul, mul_comm]
  simp [map_sum, map_smul]

omit [FiniteDimensional ℂ E] in
/-- The boundary operators `λ ↦ λ ∑ᵢ aᵢ Yᵢ` of an analytic family into `S_{p₁}` have norm
`‖∑ᵢ aᵢ Yᵢ‖_{p₁}`. -/
private theorem norm_toSpanSingleton_sum_smul_interSnd_apply {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (Y : ι → E →L[ℂ] F) (c : ℂ) :
    ‖ContinuousLinearMap.toSpanSingleton ℂ
      (∑ i, a i • (schatten ℂ E F p₀ p₁).interSnd (schattenInter p₀ p₁ (Y i))) c‖ =
      (schattenGauge p₁ (∑ i, a i • Y i)).toReal * ‖c‖ := by
  rw [← norm_interSnd_schattenInter (p₀ := p₀), ContinuousLinearMap.toSpanSingleton_apply,
    norm_smul, mul_comm]
  simp [map_sum, map_smul]

/-- At `z = θ` the analytic family `λ ↦ λ X D_z`, `D_z` diagonal with entries `σᵢ ^ ((z - θ) k)`,
takes `1` to `X`. -/
private theorem toSpanSingletonFamily_diagOp_self_apply_fstToSum_one (k : ℝ) (X : E →L[ℂ] F) :
    toSpanSingletonFamily (schatten ℂ E F p₀ p₁) Finset.univ
      (fun i : Fin (finrank ℂ E) ↦ expSubMulLog θ k ((X : E →ₗ[ℂ] F).singularValues i))
      (fun i ↦ schattenInter p₀ p₁ (diagOp X (Pi.single i 1))) θ ((refl ℂ ℂ).fstToSum 1) =
      (schatten ℂ E F p₀ p₁).fstToSum
        ((schatten ℂ E F p₀ p₁).interFst (schattenInter p₀ p₁ X)) := by
  rw [toSpanSingletonFamily_apply_fstToSum, one_smul]
  conv_rhs => rw [← diagOp_one X, ← sum_smul_diagOp_single]
  simp [map_sum]

/-- `‖X‖_{[S_{p₀}, S_{p₁}]_θ} ≤ ‖X‖_p` for `0 ≤ θ ≤ 1` and a finite interpolated exponent `p`. -/
private theorem norm_ofInter_schattenInter_le_of_ne_top (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (X : E →L[ℂ] F) :
    ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ ≤ (schattenGauge p X).toReal := by
  obtain ⟨k, hr₀, hr₁, hq₀, hq₁⟩ := exists_inv_eq_ofReal_mul_inv_of_inv_eq
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne' (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'
    hp_top hθ hp
  -- the exponent `r(z) = 1 + (re z - θ) k` on the lines `re z = 0` and `re z = 1`
  have hre₀ (t : ℝ) : ((t : ℂ) * I).re = 0 := by simp
  have hre₁ (t : ℝ) : (1 + (t : ℂ) * I).re = 1 := by simp
  rw [show 1 - θ * k = 1 + (0 - θ) * k by ring] at hr₀ hq₀
  set C := schatten ℂ E F p₀ p₁
  set φ : Fin (finrank ℂ E) → ℂ → ℂ :=
    fun i ↦ expSubMulLog θ k ((X : E →ₗ[ℂ] F).singularValues i)
  set x : Fin (finrank ℂ E) → C.inter := fun i ↦ schattenInter p₀ p₁ (diagOp X (Pi.single i 1))
  -- the bounded analytic family `λ ↦ λ X D_z`, `D_z` diagonal with entries `σᵢ ^ ((z - θ) k)`
  have hT := isBoundedAnalyticFamily_toSpanSingletonFamily C Finset.univ φ x
    (fun i ↦ differentiable_expSubMulLog θ k _)
    (fun i ↦ ⟨_, fun z hz ↦ norm_expSubMulLog_le hθ k _ hz⟩)
  set N := (schattenGauge p X).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have h₀ (t : ℝ) (c : ℂ) : ‖ContinuousLinearMap.toSpanSingleton ℂ
      (∑ i, φ i (t * I) • C.interFst (x i)) c‖ ≤
        N ^ (1 + (0 - θ) * k) * ‖c‖ := by
    have h := toReal_schattenGauge_diagOp_expSubMulLog_le (z := t * I) (by rwa [hre₀])
      (by rwa [hre₀]) X
    rw [hre₀] at h
    rw [norm_toSpanSingleton_sum_smul_interFst_apply, sum_smul_diagOp_single]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg c)
  have h₁ (t : ℝ) (c : ℂ) : ‖ContinuousLinearMap.toSpanSingleton ℂ
      (∑ i, φ i (1 + t * I) • C.interSnd (x i)) c‖ ≤
        N ^ (1 + (1 - θ) * k) * ‖c‖ := by
    have h := toReal_schattenGauge_diagOp_expSubMulLog_le (z := 1 + t * I) (by rwa [hre₁])
      (by rwa [hre₁]) X
    rw [hre₁] at h
    rw [norm_toSpanSingleton_sum_smul_interSnd_apply, sum_smul_diagOp_single]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg c)
  -- at `z = θ` the family takes `1` to `X`
  set one : (refl ℂ ℂ).inter := ⟨(1, 1), by simp [mem_inter_iff]⟩
  have hv : ComplexMethodSpace.analyticFamilyMap θ hT (ComplexMethodSpace.ofInter θ one) =
      ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X) := by
    have hone : (refl ℂ ℂ).interFst one = 1 := by rw [interFst_apply]
    ext1
    rw [ComplexMethodSpace.toSum_analyticFamilyMap, ComplexMethodSpace.toSum_ofInter hθ,
      ComplexMethodSpace.toSum_ofInter hθ, hone]
    exact toSpanSingletonFamily_diagOp_self_apply_fstToSum_one k X
  rw [← hv]
  refine (ComplexMethodSpace.norm_analyticFamilyMap_le hT hθ (by positivity) (by positivity) h₀ h₁
    _).trans ?_
  -- the exponents average to `(1 - θ) r(0) + θ r(1) = 1`, and `‖1‖_θ ≤ 1`
  rw [Real.rpow_rpow_mul_rpow_rpow_of_add_eq hN one_ne_zero (by ring), Real.rpow_one]
  exact mul_le_of_le_one_right hN
    ((ComplexMethodSpace.norm_ofInter_le hθ one).trans (by simp [one]))

/-- **The inclusion `S_p ⊆ [S_{p₀}, S_{p₁}]_θ`** in finite dimension:
`‖X‖_{[S_{p₀}, S_{p₁}]_θ} ≤ ‖X‖_p` for `0 ≤ θ ≤ 1` and `1 / p = (1 - θ) / p₀ + θ / p₁`. -/
theorem norm_ofInter_schattenInter_le (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (X : E →L[ℂ] F) :
    ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ ≤ (schattenGauge p X).toReal := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- `p₀ = ∞` unless `θ = 1`, and `p₁ = ∞` unless `θ = 0`; use log-convexity on `S_{p₀} ∩ S_{p₁}`
    obtain ⟨h₀, h₁⟩ : (1 ≤ θ ∨ p₀ = ∞) ∧ (θ ≤ 0 ∨ p₁ = ∞) := by simpa using hp.symm
    have ha (h : θ < 1) : (schattenGauge p₀ X).toReal = (schattenGauge ∞ X).toReal := by
      obtain rfl : p₀ = ∞ := h₀.resolve_left (not_le.2 h)
      rfl
    have hb (h : 0 < θ) : (schattenGauge p₁ X).toReal = (schattenGauge ∞ X).toReal := by
      obtain rfl : p₁ = ∞ := h₁.resolve_left (not_le.2 h)
      rfl
    refine (ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow hθ _).trans_eq ?_
    rw [norm_interFst_schattenInter, norm_interSnd_schattenInter]
    rcases hθ.1.eq_or_lt with rfl | hθ₀
    · simp [ha zero_lt_one]
    rcases hθ.2.eq_or_lt with rfl | hθ₁
    · simp [hb zero_lt_one]
    rw [ha hθ₁, hb hθ₀, ← Real.rpow_add' ENNReal.toReal_nonneg (by simp), sub_add_cancel,
      Real.rpow_one]
  · exact norm_ofInter_schattenInter_le_of_ne_top hθ hp hp_top X

/-! ### The reverse inequality and the identification -/

/-- The trace pairing `(x, y) ↦ tr (y x)` of `S_{p₀} ∩ S_{p₁}` and `S_{q₀} ∩ S_{q₁}`, with values in
the intersection of the trivial couple `(ℂ, ℂ)`. -/
private def tracePairing (q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (hpq₀ : p₀.HolderConjugate q₀) :
    (schatten ℂ E F p₀ p₁).inter →L[ℂ] (schatten ℂ F E q₀ q₁).inter →L[ℂ] (refl ℂ ℂ).inter :=
  (ContinuousLinearMap.compL ℂ (schatten ℂ F E q₀ q₁).inter ℂ (refl ℂ ℂ).inter
    (((ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ)).codRestrict _
      fun c ↦ by simp [mem_inter_iff])).comp
  (LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (fun x y ↦ LinearMap.trace ℂ E
      ((((schatten ℂ F E q₀ q₁).interFst y).toContinuousLinearMap : F →ₗ[ℂ] E) ∘ₗ
        (((schatten ℂ E F p₀ p₁).interFst x).toContinuousLinearMap : E →ₗ[ℂ] F)))
      (fun x x' y ↦ by simp [LinearMap.comp_add])
      (fun c x y ↦ by simp [LinearMap.comp_smul])
      (fun x y y' ↦ by simp [LinearMap.add_comp])
      (fun c x y ↦ by simp [LinearMap.smul_comp])) 1 fun x y ↦ by
    rw [LinearMap.mk₂_apply, one_mul]
    refine (norm_trace_comp_le_schattenGauge_mul_schattenGauge hpq₀ _ _).trans ?_
    rw [← schattenOperatorGauge_apply, ← schattenOperatorGauge_apply,
      ← OperatorGauge.Carrier.norm_def, ← OperatorGauge.Carrier.norm_def]
    exact mul_le_mul (norm_interFst_le _ x) (norm_interFst_le _ y) (norm_nonneg _)
      (norm_nonneg _))

private theorem interFst_tracePairing (q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (hpq₀ : p₀.HolderConjugate q₀) (x : (schatten ℂ E F p₀ p₁).inter)
    (y : (schatten ℂ F E q₀ q₁).inter) :
    (refl ℂ ℂ).interFst (tracePairing q₀ q₁ hpq₀ x y) = LinearMap.trace ℂ E
      ((((schatten ℂ F E q₀ q₁).interFst y).toContinuousLinearMap : F →ₗ[ℂ] E) ∘ₗ
        (((schatten ℂ E F p₀ p₁).interFst x).toContinuousLinearMap : E →ₗ[ℂ] F)) := by
  -- the defining formula of `tracePairing`, an equation lemma for this file's own definition
  rw [interFst_apply]
  rfl

private theorem interSnd_tracePairing (q₀ q₁ : ℝ≥0∞) [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (hpq₀ : p₀.HolderConjugate q₀) (x : (schatten ℂ E F p₀ p₁).inter)
    (y : (schatten ℂ F E q₀ q₁).inter) :
    (refl ℂ ℂ).interSnd (tracePairing q₀ q₁ hpq₀ x y) = LinearMap.trace ℂ E
      ((((schatten ℂ F E q₀ q₁).interSnd y).toContinuousLinearMap : F →ₗ[ℂ] E) ∘ₗ
        (((schatten ℂ E F p₀ p₁).interSnd x).toContinuousLinearMap : E →ₗ[ℂ] F)) := by
  have hx := mem_schatten_inter_iff.1 x.property
  have hy := mem_schatten_inter_iff.1 y.property
  have h := (refl ℂ ℂ).embed₀_interFst (tracePairing q₀ q₁ hpq₀ x y)
  rw [refl_embed₀, refl_embed₁, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h
  rw [← h, interFst_tracePairing, interSnd_apply, interSnd_apply, ← hx, ← hy, interFst_apply,
    interFst_apply]

/-- Hölder's inequality at the two endpoints bounds the trace pairing by one. -/
private theorem norm_tracePairing_le {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (hpq₀ : p₀.HolderConjugate q₀) (hpq₁ : p₁.HolderConjugate q₁) :
    (∀ x y, ‖(refl ℂ ℂ).interFst (tracePairing q₀ q₁ hpq₀ x y)‖ ≤
      1 * (‖(schatten ℂ E F p₀ p₁).interFst x‖ * ‖(schatten ℂ F E q₀ q₁).interFst y‖)) ∧
    ∀ x y, ‖(refl ℂ ℂ).interSnd (tracePairing q₀ q₁ hpq₀ x y)‖ ≤
      1 * (‖(schatten ℂ E F p₀ p₁).interSnd x‖ * ‖(schatten ℂ F E q₀ q₁).interSnd y‖) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [interFst_tracePairing, one_mul, OperatorGauge.Carrier.norm_def,
      OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, schattenOperatorGauge_apply]
    exact norm_trace_comp_le_schattenGauge_mul_schattenGauge hpq₀ _ _
  · rw [interSnd_tracePairing, one_mul, OperatorGauge.Carrier.norm_def,
      OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, schattenOperatorGauge_apply]
    exact norm_trace_comp_le_schattenGauge_mul_schattenGauge hpq₁ _ _

/-- **The inclusion `[S_{p₀}, S_{p₁}]_θ ⊆ S_p`** in finite dimension:
`‖X‖_p ≤ ‖X‖_{[S_{p₀}, S_{p₁}]_θ}` for `0 ≤ θ ≤ 1` and `1 / p = (1 - θ) / p₀ + θ / p₁`. -/
theorem schattenGauge_le_norm_ofInter_schattenInter (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (X : E →L[ℂ] F) :
    (schattenGauge p X).toReal ≤ ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ := by
  -- the conjugate exponents, which interpolate in the same way
  have hpq₀ := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p₀)
  have hpq₁ := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p₁)
  have hpq := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  have : Fact (1 ≤ p₀.conjExponent) := ⟨hpq₀.symm.one_le⟩
  have : Fact (1 ≤ p₁.conjExponent) := ⟨hpq₁.symm.one_le⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨hpq.symm.one_le⟩
  have hq := inv_conjExponent_eq_of_inv_eq (Fact.out : 1 ≤ p₀) (Fact.out : 1 ≤ p₁) hθ hp
  -- a norming operator `Y` for `X`, with `‖Y‖_{p'} ≤ 1` and `tr (Y X) = ‖X‖_p`
  obtain ⟨Y, hY, htr⟩ := exists_schattenGauge_le_one_and_trace_comp_eq hpq X
  set T := tracePairing p₀.conjExponent p₁.conjExponent hpq₀ (E := E) (F := F) (p₁ := p₁)
  obtain ⟨hT₀, hT₁⟩ := norm_tracePairing_le (E := E) (F := F) hpq₀ hpq₁
  have hY' : ‖ComplexMethodSpace.ofInter θ
      (schattenInter p₀.conjExponent p₁.conjExponent Y)‖ ≤ 1 :=
    (norm_ofInter_schattenInter_le hθ hq Y).trans
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hY))
  -- the trace pairing interpolates with norm one, by Calderón's bilinear theorem
  have hbil := ComplexMethodSpace.bilin_ofInter_ofInter hθ zero_le_one zero_le_one hT₀ hT₁
    (schattenInter p₀ p₁ X) (schattenInter p₀.conjExponent p₁.conjExponent Y)
  have hnorm := ComplexMethodSpace.opNorm_bilin_le hθ zero_le_one zero_le_one hT₀ hT₁
  have hval : ‖ComplexMethodSpace.ofInter θ (T (schattenInter p₀ p₁ X)
      (schattenInter p₀.conjExponent p₁.conjExponent Y))‖ = (schattenGauge p X).toReal := by
    rw [ComplexMethodSpace.norm_refl, ComplexMethodSpace.toSum_ofInter hθ,
      ← norm_refl_sumSpaceEmbed, sumSpaceEmbed_fstToSum, interFst_tracePairing,
      toContinuousLinearMap_interFst_schattenInter, toContinuousLinearMap_interFst_schattenInter,
      htr]
    simp
  rw [← hval, ← hbil]
  calc ‖ComplexMethodSpace.bilin θ T (ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X))
        (ComplexMethodSpace.ofInter θ (schattenInter p₀.conjExponent p₁.conjExponent Y))‖
      ≤ ‖ComplexMethodSpace.bilin θ T‖ *
          ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ *
          ‖ComplexMethodSpace.ofInter θ (schattenInter p₀.conjExponent p₁.conjExponent Y)‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ 1 * ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ * 1 := by
        gcongr
        simpa using hnorm
    _ = ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ := by ring

/-- **Complex interpolation of Schatten classes** in finite dimension: for `0 ≤ θ ≤ 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, the norm of `X` in `[S_{p₀}, S_{p₁}]_θ` is its Schatten
`p` gauge. -/
theorem norm_ofInter_schattenInter (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (X : E →L[ℂ] F) :
    ‖ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X)‖ = (schattenGauge p X).toReal :=
  (norm_ofInter_schattenInter_le hθ hp X).antisymm
    (schattenGauge_le_norm_ofInter_schattenInter hθ hp X)

variable (p₀ p₁) in
/-- In finite dimension every element of `[S_{p₀}, S_{p₁}]_θ` comes from an operator. -/
private theorem ofInter_schattenInter_surjective (θ : ℝ) :
    Function.Surjective fun X : E →L[ℂ] F ↦
      ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ X) := by
  set L := (ComplexMethodSpace.ofInter (C := schatten ℂ E F p₀ p₁) θ).toLinearMap ∘ₗ
    schattenInter p₀ p₁
  -- the range is that of `ofInter`, which is dense, and it is finite-dimensional, hence closed
  have hrange : Set.range L = Set.range (ComplexMethodSpace.ofInter θ) := by
    ext u
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨X, rfl⟩ := schattenInter_surjective x
      exact ⟨X, rfl⟩
  have hdense : DenseRange L := by
    rw [DenseRange, hrange]
    exact ComplexMethodSpace.denseRange_ofInter θ
  have hclosed : IsClosed (Set.range L) := by
    rw [← LinearMap.coe_range]
    exact (LinearMap.range L).isClosed_of_finiteDimensional
  exact Set.range_eq_univ.1 (hclosed.closure_eq ▸ hdense.closure_range)

variable (p₀ p₁) in
/-- **Complex interpolation of Schatten classes** in finite dimension: for `0 ≤ θ ≤ 1` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, the complex interpolation space of the Schatten couple is
`S_p` with equal norms, `[S_{p₀}(E, F), S_{p₁}(E, F)]_θ = S_p(E, F)`. The equivalence lies over
the identity of `E →L[ℂ] F`
(`TauCeti.CompatibleCouple.toContinuousLinearMap_schattenComplexMethodEquiv_apply`). -/
def schattenComplexMethodEquiv (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    (schatten ℂ E F p₀ p₁).ComplexMethodSpace θ ≃ₗᵢ[ℂ] SchattenClass ℂ p E F :=
  (LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ComplexMethodSpace.ofInter θ).toLinearMap ∘ₗ schattenInter p₀ p₁ ∘ₗ
        (OperatorGauge.Carrier.toContinuousLinearMapL _).toLinearMap
      norm_map' := fun A ↦ by
        simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
          OperatorGauge.Carrier.toContinuousLinearMapL_apply, norm_ofInter_schattenInter hθ hp,
          OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply] }
    fun u ↦ by
      obtain ⟨X, rfl⟩ := ofInter_schattenInter_surjective p₀ p₁ θ u
      exact ⟨⟨X, mem_finiteSubmodule_schattenOperatorGauge_of_finiteDimensional p X⟩, by simp⟩).symm

/-- The element of `[S_{p₀}, S_{p₁}]_θ` corresponding to `A ∈ S_p` is `A`, as an element of
`S_{p₀} ∩ S_{p₁}`. -/
@[simp]
theorem schattenComplexMethodEquiv_symm_apply (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (A : SchattenClass ℂ p E F) :
    (schattenComplexMethodEquiv p₀ p₁ hθ hp).symm A =
      ComplexMethodSpace.ofInter θ (schattenInter p₀ p₁ A.toContinuousLinearMap) := by
  rw [schattenComplexMethodEquiv, LinearIsometryEquiv.symm_symm]
  exact (congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) A).trans (by simp)

/-- The element of `[S_{p₀}, S_{p₁}]_θ` corresponding to `A ∈ S_p` represents the same operator. -/
theorem sumSpaceEmbed_toSum_schattenComplexMethodEquiv_symm_apply (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (A : SchattenClass ℂ p E F) :
    (schatten ℂ E F p₀ p₁).sumSpaceEmbed
      (ComplexMethodSpace.toSum ((schattenComplexMethodEquiv p₀ p₁ hθ hp).symm A)) =
      A.toContinuousLinearMap := by
  rw [schattenComplexMethodEquiv_symm_apply, ComplexMethodSpace.toSum_ofInter hθ,
    sumSpaceEmbed_fstToSum_interFst_schattenInter]

/-- The element of `S_p` corresponding to `u ∈ [S_{p₀}, S_{p₁}]_θ` is the operator that `u`
represents in the sum space. -/
@[simp]
theorem toContinuousLinearMap_schattenComplexMethodEquiv_apply (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (schatten ℂ E F p₀ p₁).ComplexMethodSpace θ) :
    (schattenComplexMethodEquiv p₀ p₁ hθ hp u).toContinuousLinearMap =
      (schatten ℂ E F p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  have h := sumSpaceEmbed_toSum_schattenComplexMethodEquiv_symm_apply hθ hp
    (schattenComplexMethodEquiv p₀ p₁ hθ hp u)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

/-- The norm of `[S_{p₀}, S_{p₁}]_θ` is the Schatten `p` gauge of the represented operator, for
`0 ≤ θ ≤ 1` and `1 / p = (1 - θ) / p₀ + θ / p₁`. -/
theorem ComplexMethodSpace.norm_eq_toReal_schattenGauge (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (schatten ℂ E F p₀ p₁).ComplexMethodSpace θ) :
    ‖u‖ = (schattenGauge p
      ((schatten ℂ E F p₀ p₁).sumSpaceEmbed (ComplexMethodSpace.toSum u))).toReal := by
  obtain ⟨X, rfl⟩ := ofInter_schattenInter_surjective p₀ p₁ θ u
  rw [norm_ofInter_schattenInter hθ hp, ComplexMethodSpace.toSum_ofInter hθ,
    sumSpaceEmbed_fstToSum_interFst_schattenInter]

end ComplexMethod

end TauCeti.CompatibleCouple
