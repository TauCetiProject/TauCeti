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
  {μ : Measure Ω} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [ENNReal.HolderConjugate q p]

/-- The finite coordinate operator associated with scalar coordinates and conjugate-exponent
tests. It is a projection when `∫ aᵢ conj(bⱼ) = δᵢⱼ`. -/
def finiteBiorthogonalProjection (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ) :
    Lp E p μ →L[𝕜] Lp E p μ :=
  ∑ i, (((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂ p μ).flip
    (a i)).comp ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).lpPairing μ q p
      (star (b i)))

variable (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ)

/-- The coordinate operator is the sum of the scalar coordinates times their vector moments. -/
theorem finiteBiorthogonalProjection_apply (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =
      ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜
        (∫ ω, conj (b i ω) • F ω ∂μ)).compLp (a i) := by
  simp only [finiteBiorthogonalProjection, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lsmul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  exact integral_congr_ae ((Lp.coeFn_star (b i)).mono fun ω hω ↦ by simp [hω])

/-- A samplewise representative of the finite coordinate operator. -/
theorem finiteBiorthogonalProjection_ae_eq (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =ᵐ[μ]
      fun ω ↦ ∑ i, a i ω • (∫ η, conj (b i η) • F η ∂μ) := by
  rw [finiteBiorthogonalProjection_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜
      (∫ η, conj (b i η) • F η ∂μ)).compLp (a i)),
    ae_all_iff.2 (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜
      (∫ η, conj (b i η) • F η ∂μ)).coeFn_compLp (a i))] with ω hsum hterm
  exact hsum.trans (Finset.sum_congr rfl fun i _ ↦ hterm i)

/-- Hölder's inequality bounds the finite coordinate operator by the sum of the products of
the coordinate and test norms. This bound does not require biorthogonality. -/
theorem norm_finiteBiorthogonalProjection_le :
    ‖finiteBiorthogonalProjection a b (E := E)‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ by positivity)
  intro F
  rw [finiteBiorthogonalProjection_apply]
  calc
    _ ≤ ∑ i, ‖a i‖ * ‖∫ ω, conj (b i ω) • F ω ∂μ‖ := by
      exact (norm_sum_le _ _).trans_eq (by simp only [Lp.norm_toSpanSingleton_compLp])
    _ ≤ ∑ i, ‖a i‖ * (‖b i‖ * ‖F‖) := by
      apply Finset.sum_le_sum
      intro i _
      gcongr
      have h := (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).norm_lpPairing_apply_apply_le
        (star (b i)) F
      rw [ContinuousLinearMap.lpPairing_eq_integral] at h
      have heq : (∫ ω, (star (b i) : Lp 𝕜 q μ) ω • F ω ∂μ) =
          ∫ ω, conj (b i ω) • F ω ∂μ :=
        integral_congr_ae ((Lp.coeFn_star (b i)).mono fun ω hω ↦ by simp [hω])
      simp only [ContinuousLinearMap.lsmul_apply, heq, norm_star] at h
      exact h.trans (by
        calc
          _ ≤ 1 * ‖b i‖ * ‖F‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_lsmul_le
          _ = _ := by ring)
    _ = (∑ i, ‖a i‖ * ‖b i‖) * ‖F‖ := by simp [Finset.sum_mul, mul_assoc]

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
    calc
      _ = (∫ ω, a j ω * conj (b i ω) ∂μ) • x := by
        rw [← integral_smul_const]
        apply integral_congr_ae
        filter_upwards [(ContinuousLinearMap.toSpanSingleton 𝕜 x).coeFn_compLp (a j)] with ω hω
        simp [hω, smul_smul, mul_comm]
      _ = _ := by rw [hab]; split_ifs <;> simp
  simp_rw [hm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

/-- A biorthogonal coordinate operator fixes every finite coefficient sum. -/
theorem finiteBiorthogonalProjection_sum
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (x : ι → E) :
    finiteBiorthogonalProjection a b (∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp
      (a i)) = ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i) := by
  simp only [map_sum, finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab]

/-- The finite biorthogonal coordinate operator is idempotent. -/
theorem isIdempotentElem_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsIdempotentElem (finiteBiorthogonalProjection a b (E := E)) := by
  ext F : 1
  simp only [mul_apply_eq_comp]
  rw [finiteBiorthogonalProjection_apply a b F, finiteBiorthogonalProjection_sum a b hab]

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
    exact ⟨_, finiteBiorthogonalProjection_sum a b hab x⟩

/-- The finite coefficient space is closed, even for an infinite-dimensional Banach target. -/
theorem isClosed_range_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsClosed ((finiteBiorthogonalProjection a b (E := E)).range : Set (Lp E p μ)) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isIdempotentElem_finiteBiorthogonalProjection a b hab)

end TauCeti
