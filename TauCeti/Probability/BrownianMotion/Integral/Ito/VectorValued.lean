/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# Itô integrals of integrands with values in an inner-product space

Let `E` be a real inner-product space and `W` a real process. An `E`-valued process `I` is an Itô
integral of the `E`-valued integrand `H` against `W` when, for every vector `v`, the real process
`⟪v, I⟫` is an Itô integral of `⟪v, H⟫` (`TauCeti.Probability.IsVectorItoIntegral`). This is the
coordinate-free form of the integral; for finite-dimensional `E` it is equivalent to asking it of
the coordinates in one orthonormal basis, and it is transported along continuous linear maps.

Against a pre-Brownian motion relative to the filtration, the `E`-valued integral of a predictable
integrand with finite expected square energy exists, is unique up to indistinguishability, and
satisfies the isometry `E⟪I_T, J_T⟫ = E ∫_(0,T] ⟪H, K⟫`, in particular `E‖I_T‖² = E ∫_(0,T] ‖H‖²`.

## Main results

* `TauCeti.Probability.isVectorItoIntegral_iff_orthonormalBasis`: the definition may be checked
  on the vectors of one orthonormal basis.
* `TauCeti.Probability.IsVectorItoIntegral.map`: a continuous linear map `L` sends an integral of
  `H` to an integral of `L ∘ H`, in particular along linear isometries.
* `TauCeti.Probability.IsVectorItoIntegral.indistinguishable`: uniqueness up to
  indistinguishability.
* `TauCeti.Probability.exists_isVectorItoIntegral`: existence, as a predictable process.
* `TauCeti.Probability.IsVectorItoIntegral.integral_inner` and
  `TauCeti.Probability.IsVectorItoIntegral.integral_norm_sq`: the Itô isometry.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace TauCeti.Probability

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {H I J K : ℝ≥0 → Ω → E}

/-- `I` is an **Itô integral of the `E`-valued integrand `H`** against the real process `W`: for
every vector `v`, the real process `⟪v, I⟫` is an Itô integral of `⟪v, H⟫` against `W`. For
finite-dimensional `E` it suffices to check the vectors of one orthonormal basis
(`TauCeti.Probability.isVectorItoIntegral_iff_orthonormalBasis`). -/
def IsVectorItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (H I : ℝ≥0 → Ω → E) : Prop :=
  ∀ v : E, IsItoIntegral ℱ P W (fun t ω ↦ ⟪v, H t ω⟫_ℝ) (fun t ω ↦ ⟪v, I t ω⟫_ℝ)

/-- **Coordinates in an orthonormal basis.** An `E`-valued process is an Itô integral of `H` if
and only if its coordinates in one orthonormal basis are Itô integrals of the coordinates of
`H`. -/
theorem isVectorItoIntegral_iff_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    IsVectorItoIntegral ℱ P W H I ↔
      ∀ k, IsItoIntegral ℱ P W (fun t ω ↦ ⟪b k, H t ω⟫_ℝ) (fun t ω ↦ ⟪b k, I t ω⟫_ℝ) := by
  refine ⟨fun h k ↦ h (b k), fun h v ↦ ?_⟩
  have hs := IsItoIntegral.finsetSum Finset.univ fun k _ ↦ (h k).smul ⟪v, b k⟫_ℝ
  have hexp (x : E) : ∑ k, ⟪v, b k⟫_ℝ * ⟪b k, x⟫_ℝ = ⟪v, x⟫_ℝ := b.sum_inner_mul_inner v x
  convert hs using 1 <;> funext t ω <;>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp]

/-- **Transport along continuous linear maps.** If `I` is an Itô integral of `H`, then `L ∘ I` is
an Itô integral of `L ∘ H` for every continuous linear map `L : E →L[ℝ] F`, in particular for
every linear isometry. -/
theorem IsVectorItoIntegral.map [CompleteSpace E] (hI : IsVectorItoIntegral ℱ P W H I)
    (L : E →L[ℝ] F) :
    IsVectorItoIntegral ℱ P W (fun t ω ↦ L (H t ω)) (fun t ω ↦ L (I t ω)) := fun w ↦ by
  -- The functional `⟪w, L ·⟫` is the pairing with a vector of `E`, by the Riesz representation.
  have hu (x : E) : ⟪(InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ w).comp L), x⟫_ℝ =
      ⟪w, L x⟫_ℝ := by
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simpa only [hu] using hI ((InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ w).comp L))

/-- **Uniqueness.** Against a pre-Brownian motion relative to the filtration, two `E`-valued Itô
integrals of the same integrand are indistinguishable. -/
theorem IsVectorItoIntegral.indistinguishable [FiniteDimensional ℝ E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsVectorItoIntegral ℱ P W H I)
    (hJ : IsVectorItoIntegral ℱ P W H J) : I ≡ᵐ[P] J := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :=
    ⟨stdOrthonormalBasis ℝ E⟩
  have h : ∀ k, ∀ᵐ ω ∂P, ∀ t, ⟪b k, I t ω⟫_ℝ = ⟪b k, J t ω⟫_ℝ := fun k ↦
    isItoIntegral_unique hW (hI (b k)) (hJ (b k))
  filter_upwards [ae_all_iff.2 h] with ω hω t
  rw [← b.sum_repr' (I t ω), ← b.sum_repr' (J t ω)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hω k t]

/-- The pairing of a predictable integrand with finite expected square energy with a fixed vector
is Brownian-integrable. -/
theorem brownianIntegrable_inner (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) (v : E) :
    BrownianIntegrable ℱ P fun t ω ↦ ⟪v, H t ω⟫_ℝ where
  isStronglyPredictable := (stronglyMeasurable_const (b := v)).inner hH
  memLp T := by
    have h : MemLp (Function.uncurry fun t ω ↦ ⟪v, H t ω⟫_ℝ) 2 ((timeMeasure T).prod P) :=
      (hH₂ T).const_inner v
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def] using h

/-- **Existence.** Against a pre-Brownian motion relative to the filtration with almost surely
continuous paths, a predictable integrand with values in a finite-dimensional inner-product space
and finite expected square energy on every finite horizon has a predictable Itô integral. No usual
conditions on the filtration are assumed. -/
theorem exists_isVectorItoIntegral [FiniteDimensional ℝ E] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    ∃ I : ℝ≥0 → Ω → E, IsVectorItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :=
    ⟨stdOrthonormalBasis ℝ E⟩
  choose I hI hIp _ using fun k ↦
    (brownianIntegrable_inner hH hH₂ (b k)).exists_isItoIntegral hW hWc
  have hcoord (k : Fin (Module.finrank ℝ E)) (x : Fin (Module.finrank ℝ E) → ℝ) :
      ⟪b k, ∑ j, x j • b j⟫_ℝ = x k := by
    simp only [inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨fun t ω ↦ ∑ j, I j t ω • b j,
    (isVectorItoIntegral_iff_orthonormalBasis b).2 fun k ↦ ?_, ?_⟩
  · simpa only [hcoord] using hI k
  · have hsum : (Function.uncurry fun t ω ↦ ∑ j, I j t ω • b j) =
        ∑ j, fun p ↦ Function.uncurry (I j) p • b j := by
      funext p
      simp [Finset.sum_apply, Function.uncurry]
    unfold IsStronglyPredictable
    rw [hsum]
    exact Finset.stronglyMeasurable_sum _ fun j _ ↦ (hIp j).smul_const (b j)

/-- **The Itô isometry, in inner-product form.** Against a pre-Brownian motion relative to the
filtration, `E`-valued Itô integrals `I` of `H` and `J` of `K`, for predictable integrands with
finite expected square energy, satisfy `E⟪I_T, J_T⟫ = E ∫_(0,T] ⟪H, K⟫` at every horizon `T`. -/
theorem IsVectorItoIntegral.integral_inner [FiniteDimensional ℝ E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (hK : IsStronglyPredictable ℱ K)
    (hK₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry K) 2 ((timeMeasure T).prod P))
    (hI : IsVectorItoIntegral ℱ P W H I) (hJ : IsVectorItoIntegral ℱ P W K J) (T : ℝ≥0) :
    ∫ ω, ⟪I T ω, J T ω⟫_ℝ ∂P = ∫ p, ⟪H p.1 p.2, K p.1 p.2⟫_ℝ ∂(timeMeasure T).prod P := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :=
    ⟨stdOrthonormalBasis ℝ E⟩
  have hsum (x y : E) : ⟪x, y⟫_ℝ = ∑ k, ⟪b k, x⟫_ℝ * ⟪b k, y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  have hHk k := brownianIntegrable_inner hH hH₂ (b k)
  have hKk k := brownianIntegrable_inner hK hK₂ (b k)
  have hΩ k : Integrable (fun ω ↦ ⟪b k, I T ω⟫_ℝ * ⟪b k, J T ω⟫_ℝ) P :=
    ((hI (b k)).memLp hW (hHk k) T).integrable_mul ((hJ (b k)).memLp hW (hKk k) T)
  have hT k : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪b k, H p.1 p.2⟫_ℝ * ⟪b k, K p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    ((hHk k).memLp_timeMeasure T).integrable_mul ((hKk k).memLp_timeMeasure T)
  rw [integral_congr_ae (g := fun ω ↦ ∑ k, ⟪b k, I T ω⟫_ℝ * ⟪b k, J T ω⟫_ℝ)
      (Filter.Eventually.of_forall fun ω ↦ hsum (I T ω) (J T ω)),
    integral_congr_ae (μ := (timeMeasure T).prod P)
      (g := fun p : ℝ≥0 × Ω ↦ ∑ k, ⟪b k, H p.1 p.2⟫_ℝ * ⟪b k, K p.1 p.2⟫_ℝ)
      (Filter.Eventually.of_forall fun p : ℝ≥0 × Ω ↦ hsum (H p.1 p.2) (K p.1 p.2)),
    integral_finsetSum _ fun k _ ↦ hΩ k, integral_finsetSum _ fun k _ ↦ hT k]
  exact Finset.sum_congr rfl fun k _ ↦
    IsItoIntegral.integral_mul hW (hHk k) (hKk k) (hI (b k)) (hJ (b k)) T

/-- **The Itô isometry.** Against a pre-Brownian motion relative to the filtration, an `E`-valued
Itô integral `I` of a predictable integrand `H` with finite expected square energy satisfies
`E‖I_T‖² = E ∫_(0,T] ‖H‖²` at every horizon `T`. -/
theorem IsVectorItoIntegral.integral_norm_sq [FiniteDimensional ℝ E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (hI : IsVectorItoIntegral ℱ P W H I) (T : ℝ≥0) :
    ∫ ω, ‖I T ω‖ ^ 2 ∂P = ∫ p, ‖H p.1 p.2‖ ^ 2 ∂(timeMeasure T).prod P := by
  simpa only [real_inner_self_eq_norm_sq] using hI.integral_inner hW hH hH₂ hH hH₂ hI T

end TauCeti.Probability
