/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic

/-!
# Finite biorthogonal projections on Bochner spaces

For scalar coordinates `aᵢ ∈ L^p` and tests `bᵢ ∈ L^q` at conjugate exponents, the operator
`finiteBiorthogonalProjection` sends `F` to the finite sum `∑ᵢ aᵢ ∫ conj(bᵢ) • F`.
If the scalar families are biorthogonal, this is a bounded projection onto the space of
finite sums `∑ᵢ aᵢ xᵢ` with vector coefficients. This range is closed even though it need
not be finite dimensional. The operator norm is at most `∑ᵢ ‖aᵢ‖_p ‖bᵢ‖_q`.

The measure and the laws of the coordinates are arbitrary. Both endpoint pairs `(1, ∞)`
and `(∞, 1)` are included. No representation theorem for the dual of the Banach target is
needed: scalar biorthogonality suffices.

The construction uses Mathlib's `ContinuousLinearMap.lpPairing` for the vector moments
and `ContinuousLinearMap.compLpL₂` for multiplication of a scalar coordinate by a vector.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and Remark 6.3.6, pp. 29–33.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [ENNReal.HolderConjugate q p]

/-- The finite coordinate operator associated with scalar coordinates and conjugate-exponent
tests. It is a projection when `∫ aᵢ conj(bⱼ) = δᵢⱼ`. -/
def finiteBiorthogonalProjection (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ) :
    Lp E p μ →L[𝕜] Lp E p μ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact ∑ i, (((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂ p μ).flip
    (a i)).comp ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).lpPairing μ q p
      (star (b i)))

variable (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ)

/-- The coordinate operator is the sum of the scalar coordinates times their vector moments. -/
theorem finiteBiorthogonalProjection_apply (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =
      ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜
        (∫ ω, conj (b i ω) • F ω ∂μ)).compLp (a i) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  simp only [finiteBiorthogonalProjection, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lsmul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  exact integral_congr_ae ((Lp.coeFn_star (b i)).mono fun ω hω ↦ by simp [hω])

/-- A samplewise representative of the finite coordinate operator. -/
theorem coeFn_finiteBiorthogonalProjection (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =ᵐ[μ]
      fun ω ↦ ∑ i, a i ω • (∫ η, conj (b i η) • F η ∂μ) := by
  rw [finiteBiorthogonalProjection_apply]
  exact Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ a _

/-- Over an empty index type the finite coordinate operator is zero. -/
@[simp]
theorem finiteBiorthogonalProjection_of_isEmpty [IsEmpty ι] :
    finiteBiorthogonalProjection a b (E := E) = 0 := by
  ext1 F
  simp [finiteBiorthogonalProjection_apply]

/-- Hölder's inequality bounds the finite coordinate operator by the sum of the products of
the coordinate and test norms. This bound does not require biorthogonality. -/
theorem norm_finiteBiorthogonalProjection_le :
    ‖finiteBiorthogonalProjection a b (E := E)‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  unfold finiteBiorthogonalProjection
  apply norm_sum_le_of_le Finset.univ
  intro i _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  · have h : ‖((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂
        p μ).flip‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_flip]
      exact (ContinuousLinearMap.norm_compLpL₂_le _).trans (by
        rw [ContinuousLinearMap.opNorm_flip]
        exact ContinuousLinearMap.opNorm_lsmul_le)
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ h (a i)
  · simpa only [one_mul, norm_star] using
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).lpPairing μ q p).le_of_opNorm_le
        ((ContinuousLinearMap.norm_lpPairing_le _).trans ContinuousLinearMap.opNorm_lsmul_le)
        (star (b i))

variable [DecidableEq ι]

/-- A biorthogonal coordinate operator fixes each scalar coordinate times an arbitrary vector. -/
@[simp]
theorem finiteBiorthogonalProjection_toSpanSingleton_compLp
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (j : ι) (x : E) :
    finiteBiorthogonalProjection a b ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j)) =
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j) := by
  rw [finiteBiorthogonalProjection_apply]
  have hm (i : ι) :
      (∫ ω, conj (b i ω) • ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j)) ω ∂μ) =
        if j = i then x else 0 := by
    rw [Lp.integral_smul_toSpanSingleton_compLp, hab]
    split_ifs <;> simp
  simp_rw [hm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

omit [Fact (1 ≤ p)] in
/-- Testing a finite coefficient sum against a biorthogonal test recovers its coefficient. -/
theorem integral_conj_smul_sum_toSpanSingleton_compLp
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (x : ι → E) (j : ι) :
    (∫ ω, conj (b j ω) •
      (∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) ω ∂μ) = x j := by
  have hint (i : ι) : Integrable (fun ω ↦ (a i ω * conj (b j ω)) • x i) μ := by
    apply Integrable.smul_const
    exact memLp_one_iff_integrable.mp ((Lp.memLp (a i)).mul (Lp.memLp (b j)).star)
  calc
    _ = ∫ ω, ∑ i, (a i ω * conj (b j ω)) • x i ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ a x] with ω hsum
      simp only [hsum, Finset.smul_sum, smul_smul, mul_comm]
    _ = ∑ i, (∫ ω, a i ω * conj (b j ω) ∂μ) • x i := by
      rw [integral_finsetSum _ (fun i _ ↦ hint i)]
      simp_rw [integral_smul_const]
    _ = x j := by simp [hab]

/-- The projection preserves every moment against its biorthogonal tests. -/
@[simp]
theorem integral_conj_smul_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) (j : ι) :
    (∫ ω, conj (b j ω) • (finiteBiorthogonalProjection a b F) ω ∂μ) =
      ∫ ω, conj (b j ω) • F ω ∂μ := by
  rw [finiteBiorthogonalProjection_apply,
    integral_conj_smul_sum_toSpanSingleton_compLp a b hab]

/-- The kernel consists exactly of functions whose moments against all the tests vanish. -/
theorem mem_ker_finiteBiorthogonalProjection_iff
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) :
    F ∈ (finiteBiorthogonalProjection a b).ker ↔
      ∀ i, (∫ ω, conj (b i ω) • F ω ∂μ) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h i
    rw [← integral_conj_smul_finiteBiorthogonalProjection a b hab F i, h]
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero E p μ] with ω hω
      rw [hω]
      simp only [Pi.zero_apply, smul_zero])
  · intro h
    simp [finiteBiorthogonalProjection_apply, h]

/-- The finite biorthogonal coordinate operator is idempotent. -/
theorem isIdempotentElem_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsIdempotentElem (finiteBiorthogonalProjection a b (E := E)) := by
  ext F : 1
  simp only [mul_apply_eq_comp]
  rw [finiteBiorthogonalProjection_apply a b F]
  simp only [map_sum, finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab]

/-- The range of the projection is exactly the space of finite coefficient sums. -/
theorem mem_range_finiteBiorthogonalProjection_iff
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) :
    F ∈ (finiteBiorthogonalProjection a b).range ↔
      ∃ x : ι → E, ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i) = F := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨fun i ↦ ∫ ω, conj (b i ω) • G ω ∂μ,
      (finiteBiorthogonalProjection_apply a b G).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i), ?_⟩
    simp only [ContinuousLinearMap.coe_coe, map_sum,
      finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab]

/-- The range of the projection is the submodule spanned by the elementary tensors. -/
theorem range_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    (finiteBiorthogonalProjection a b (E := E)).range =
      Submodule.span 𝕜 {F | ∃ i x, F = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i)} := by
  apply le_antisymm
  · intro F hF
    obtain ⟨x, rfl⟩ := (mem_range_finiteBiorthogonalProjection_iff a b hab F).mp hF
    exact Submodule.sum_mem _ (fun i _ ↦ Submodule.subset_span ⟨i, x i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro F ⟨i, x, rfl⟩
    exact ⟨_, finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab i x⟩

omit [Fintype ι] in
/-- The span of the elementary tensors is closed, even for an infinite-dimensional Banach target. -/
theorem isClosed_span_toSpanSingleton_compLp [Finite ι]
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsClosed (Submodule.span 𝕜 {F : Lp E p μ |
      ∃ i x, F = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i)} : Set (Lp E p μ)) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [← range_finiteBiorthogonalProjection a b hab]
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isIdempotentElem_finiteBiorthogonalProjection a b hab (E := E))

end TauCeti
