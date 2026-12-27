/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local

/-!
# Itô integrals of integrands with values in an inner-product space

Let `E` be a real inner-product space and `W` a real process. An `E`-valued process `I` is an Itô
integral of the `E`-valued integrand `H` against `W` when, for every vector `v`, the real process
`⟪v, I⟫` is an Itô integral of `⟪v, H⟫` (`TauCeti.Probability.IsVectorItoIntegral`). This is a
weak, scalarwise condition: its exceptional null sets may depend on `v`, so for non-separable `E`
it need not determine `I` up to indistinguishability. It is linear in the pair `(H, I)`, it is
stable under indistinguishable changes of `I` and, for s-finite `P`, under replacement of `H` by a
predictable process agreeing with it `(dt × P)`-almost everywhere on each finite horizon, and, when
`E` is complete, it is transported along continuous linear maps. For finite-dimensional `E` it is
equivalent to asking it of the coordinates in one orthonormal basis.

For separable `E`, against a pre-Brownian motion relative to the filtration, the `E`-valued
integral is unique up to indistinguishability. For finite-dimensional `E` it has almost surely
continuous paths.
For an integrand with finite expected square energy it is square integrable and satisfies the
isometry `E⟪I_T, J_T⟫ = E ∫_(0,T] ⟪H, K⟫`, in particular `E‖I_T‖² = E ∫_(0,T] ‖H‖²`. If moreover
`W` has almost surely continuous paths, every predictable integrand whose paths almost surely have
finite square energy on every finite horizon has a predictable integral.

## Main results

* `TauCeti.Probability.isVectorItoIntegral_iff` and
  `TauCeti.Probability.IsVectorItoIntegral.const_inner`: the defining property.
* `TauCeti.Probability.IsVectorItoIntegral.zero`, `add`, `neg`, `sub`, `smul`, `congr` and
  `congr_integrand`: linearity and congruence.
* `OrthonormalBasis.isVectorItoIntegral_iff`: for finite-dimensional `E`, the definition may be
  checked on the vectors of one orthonormal basis.
* `TauCeti.Probability.IsVectorItoIntegral.map`: for complete `E`, a continuous linear map `L`
  sends an integral of `H` to an integral of `L ∘ H`, in particular along linear isometries.
* `TauCeti.Probability.isVectorItoIntegral_unique`: for separable `E`, uniqueness up to
  indistinguishability.
* `TauCeti.Probability.IsVectorItoIntegral.ae_continuous` and
  `TauCeti.Probability.IsVectorItoIntegral.memLp`: for finite-dimensional `E`, almost sure path
  continuity and square integrability.
* `TauCeti.Probability.exists_isVectorItoIntegral`: for finite-dimensional `E`, existence as a
  predictable process under almost surely finite pathwise square energy;
  `TauCeti.Probability.exists_isVectorItoIntegral_of_memLp` under finite expected square energy.
* `TauCeti.Probability.IsVectorItoIntegral.integral_inner` and
  `TauCeti.Probability.IsVectorItoIntegral.integral_norm_sq`: for finite-dimensional `E`, the Itô
  isometry.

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
every vector `v`, the real process `⟪v, I⟫` is an Itô integral of `⟪v, H⟫` against `W`. This is a
weak, scalarwise condition, whose exceptional null sets may depend on `v`: for non-separable `E`
it need not determine `I` up to indistinguishability. For separable `E`, against a pre-Brownian
motion relative to the filtration, it is unique up to indistinguishability
(`TauCeti.Probability.isVectorItoIntegral_unique`). For any `W`, it suffices to check the vectors
of one orthonormal basis (`OrthonormalBasis.isVectorItoIntegral_iff`). -/
def IsVectorItoIntegral (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (H I : ℝ≥0 → Ω → E) : Prop :=
  ∀ v : E, IsItoIntegral ℱ P W (fun t ω ↦ ⟪v, H t ω⟫_ℝ) (fun t ω ↦ ⟪v, I t ω⟫_ℝ)

/-- The defining property of an `E`-valued Itô integral: its pairing with every vector is an Itô
integral of the pairing of the integrand. -/
theorem isVectorItoIntegral_iff :
    IsVectorItoIntegral ℱ P W H I ↔
      ∀ v : E, IsItoIntegral ℱ P W (fun t ω ↦ ⟪v, H t ω⟫_ℝ) (fun t ω ↦ ⟪v, I t ω⟫_ℝ) :=
  (Iff.rfl)

/-- The pairing of an `E`-valued Itô integral with a fixed vector `v` is an Itô integral of the
pairing of the integrand with `v`. -/
theorem IsVectorItoIntegral.const_inner (hI : IsVectorItoIntegral ℱ P W H I) (v : E) :
    IsItoIntegral ℱ P W (fun t ω ↦ ⟪v, H t ω⟫_ℝ) (fun t ω ↦ ⟪v, I t ω⟫_ℝ) :=
  hI v

namespace IsVectorItoIntegral

/-! ### Linearity and congruence -/

/-- The zero process is an `E`-valued Itô integral of the zero integrand. -/
@[simp]
theorem zero : IsVectorItoIntegral ℱ P W (0 : ℝ≥0 → Ω → E) 0 := fun v ↦ by
  simpa only [Pi.zero_def, inner_zero_right] using IsItoIntegral.zero (ℱ := ℱ) (P := P) (W := W)

/-- Adding two integrands adds their `E`-valued Itô integrals. -/
theorem add (hI : IsVectorItoIntegral ℱ P W H I) (hJ : IsVectorItoIntegral ℱ P W K J) :
    IsVectorItoIntegral ℱ P W (H + K) (I + J) := fun v ↦ by
  simpa only [Pi.add_def, inner_add_right] using (hI v).add (hJ v)

/-- Scaling an integrand by a constant scales its `E`-valued Itô integral. -/
theorem smul (hI : IsVectorItoIntegral ℱ P W H I) (c : ℝ) :
    IsVectorItoIntegral ℱ P W (c • H) (c • I) := fun v ↦ by
  simpa only [Pi.smul_def, smul_eq_mul, inner_smul_right] using (hI v).smul c

/-- Negating an integrand negates its `E`-valued Itô integral. -/
theorem neg (hI : IsVectorItoIntegral ℱ P W H I) :
    IsVectorItoIntegral ℱ P W (-H) (-I) := fun v ↦ by
  simpa only [Pi.neg_def, inner_neg_right] using (hI v).neg

/-- Subtracting two integrands subtracts their `E`-valued Itô integrals. -/
theorem sub (hI : IsVectorItoIntegral ℱ P W H I) (hJ : IsVectorItoIntegral ℱ P W K J) :
    IsVectorItoIntegral ℱ P W (H - K) (I - J) := fun v ↦ by
  simpa only [Pi.sub_def, inner_sub_right] using (hI v).sub (hJ v)

/-- An `E`-valued Itô integral may be replaced by any indistinguishable process. -/
theorem congr (hI : IsVectorItoIntegral ℱ P W H I) (hIJ : I ≡ᵐ[P] J) :
    IsVectorItoIntegral ℱ P W H J := fun v ↦
  (hI v).congr (hIJ.fun_comp (⟪v, ·⟫_ℝ))

/-- For an `SFinite` measure `P`, replacing the integrand by a predictable process agreeing
`(dt × P)`-a.e. on each finite horizon preserves `IsVectorItoIntegral`. -/
theorem congr_integrand [SFinite P] (hI : IsVectorItoIntegral ℱ P W H I)
    (hK : IsStronglyPredictable ℱ K)
    (hHK : ∀ t : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure t).prod P] Function.uncurry K) :
    IsVectorItoIntegral ℱ P W K I := fun v ↦
  (hI v).congr_integrand (hK.continuous_comp (continuous_const.inner continuous_id))
    fun t ↦ (hHK t).fun_comp (⟪v, ·⟫_ℝ)

/-- **Transport along continuous linear maps.** If `E` is complete and `I` is an Itô integral of
`H`, then `L ∘ I` is an Itô integral of `L ∘ H` for every continuous linear map `L : E →L[ℝ] F`,
in particular for every linear isometry. The target `F` need not be complete. -/
theorem map [CompleteSpace E] (hI : IsVectorItoIntegral ℱ P W H I) (L : E →L[ℝ] F) :
    IsVectorItoIntegral ℱ P W (fun t ω ↦ L (H t ω)) (fun t ω ↦ L (I t ω)) := fun w ↦ by
  -- The functional `⟪w, L ·⟫` is the pairing with a vector of `E`, by the Riesz representation.
  have hu (x : E) : ⟪(InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ w).comp L), x⟫_ℝ =
      ⟪w, L x⟫_ℝ := by
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simpa only [hu] using hI ((InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ w).comp L))

/-- Under finite expected square energy of `H`, the pairing of the integrand of an `E`-valued Itô
integral with a fixed vector is Brownian-integrable; its predictability comes from the integral. -/
private theorem brownianIntegrable_const_inner (hI : IsVectorItoIntegral ℱ P W H I)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) (v : E) :
    BrownianIntegrable ℱ P fun t ω ↦ ⟪v, H t ω⟫_ℝ :=
  (hI v).isStronglyPredictable.brownianIntegrable_of_memLp_timeMeasure fun T ↦
    (hH₂ T).const_inner v

end IsVectorItoIntegral

/-- **Coordinates in an orthonormal basis.** An `E`-valued process is an Itô integral of `H` if
and only if its coordinates in one finite orthonormal basis are Itô integrals of the coordinates
of `H`. -/
theorem _root_.OrthonormalBasis.isVectorItoIntegral_iff {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    IsVectorItoIntegral ℱ P W H I ↔
      ∀ k, IsItoIntegral ℱ P W (fun t ω ↦ ⟪b k, H t ω⟫_ℝ) (fun t ω ↦ ⟪b k, I t ω⟫_ℝ) := by
  refine ⟨fun h k ↦ h (b k), fun h v ↦ ?_⟩
  have hs := IsItoIntegral.finsetSum Finset.univ fun k _ ↦ (h k).smul ⟪v, b k⟫_ℝ
  have hexp (x : E) : ∑ k, ⟪v, b k⟫_ℝ * ⟪b k, x⟫_ℝ = ⟪v, x⟫_ℝ := b.sum_inner_mul_inner v x
  convert hs using 1 <;> funext t ω <;>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp]

/-- Existence of a predictable `E`-valued Itô integral from pathwise square-integrable coordinates
in a finite orthonormal basis. -/
private theorem exists_isVectorItoIntegral_of_coord {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hH : ∀ k, LocallyBrownianIntegrable ℱ P fun t ω ↦ ⟪b k, H t ω⟫_ℝ) :
    ∃ I : ℝ≥0 → Ω → E, IsVectorItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I := by
  -- Each coordinate has a strongly progressive continuous integral, hence a predictable version.
  have hk k : ∃ I : ℝ≥0 → Ω → ℝ,
      IsItoIntegral ℱ P W (fun t ω ↦ ⟪b k, H t ω⟫_ℝ) I ∧ IsStronglyPredictable ℱ I := by
    obtain ⟨I, hI, hIp, -⟩ := (hH k).exists_isItoIntegral hW hWc
    obtain ⟨J, hJ, -, hJI⟩ :=
      hIp.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous hI.ae_continuous
    exact ⟨J, hI.congr hJI.symm, hJ⟩
  choose I hI hIp using hk
  refine ⟨fun t ω ↦ ∑ j, I j t ω • b j, b.isVectorItoIntegral_iff.2 fun k ↦ ?_, ?_⟩
  · simpa only [b.orthonormal.inner_right_fintype] using hI k
  · refine IsStronglyPredictable.of_stronglyMeasurable_uncurry ?_
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (hIp j).stronglyMeasurable_uncurry.smul_const (b j)

/-! ### Uniqueness for separable `E` -/

/-- **Uniqueness.** For separable `E`, against a pre-Brownian motion relative to the filtration,
two `E`-valued Itô integrals of the same integrand are indistinguishable. -/
theorem isVectorItoIntegral_unique [TopologicalSpace.SeparableSpace E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsVectorItoIntegral ℱ P W H I)
    (hJ : IsVectorItoIntegral ℱ P W H J) : I ≡ᵐ[P] J := by
  -- Pair with a dense sequence of vectors, so that there are only countably many null sets.
  have h n : ∀ᵐ ω ∂P, ∀ t, ⟪TopologicalSpace.denseSeq E n, I t ω⟫_ℝ =
      ⟪TopologicalSpace.denseSeq E n, J t ω⟫_ℝ :=
    isItoIntegral_unique hW (hI _) (hJ _)
  filter_upwards [ae_all_iff.2 h] with ω hω t
  exact (TopologicalSpace.denseRange_denseSeq E).eq_of_inner_right ℝ fun n ↦ hω n t

/-- For separable `E`, against a pre-Brownian motion relative to the filtration, the `E`-valued Itô
integrals of an integrand are exactly the processes indistinguishable from one of them. -/
theorem isVectorItoIntegral_iff_indist [TopologicalSpace.SeparableSpace E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsVectorItoIntegral ℱ P W H I) :
    IsVectorItoIntegral ℱ P W H J ↔ I ≡ᵐ[P] J :=
  ⟨isVectorItoIntegral_unique hW hI, hI.congr⟩

/-! ### Finite-dimensional `E` -/

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- For finite-dimensional `E`, almost every path of an `E`-valued Itô integral is continuous. -/
theorem IsVectorItoIntegral.ae_continuous (hI : IsVectorItoIntegral ℱ P W H I) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω := by
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [ae_all_iff.2 fun k ↦ (hI (b k)).ae_continuous] with ω hω
  exact (continuous_finsetSum _ fun k _ ↦ (hω k).smul continuous_const).congr fun t ↦
    b.sum_repr' (I t ω)

/-- For finite-dimensional `E`, against a pre-Brownian motion relative to the filtration, an
`E`-valued Itô integral of an integrand with finite expected square energy on every finite horizon
is square integrable at every time. -/
theorem IsVectorItoIntegral.memLp (hI : IsVectorItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) (t : ℝ≥0) :
    MemLp (I t) 2 P := by
  let b := stdOrthonormalBasis ℝ E
  refine (memLp_finsetSum Finset.univ fun k _ ↦ ((hI (b k)).memLp hW
    (hI.brownianIntegrable_const_inner hH₂ (b k)) t).continuousLinearMap_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (b k))).ae_eq (.of_forall fun ω ↦ ?_)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, b.sum_repr']

/-- **Existence.** For finite-dimensional `E`, against a pre-Brownian motion relative to the
filtration with almost surely continuous paths, a predictable `E`-valued integrand whose paths
almost surely have finite square energy on every finite horizon has a predictable Itô integral. No
usual conditions on the filtration are assumed. -/
theorem exists_isVectorItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun t ↦ H t ω) 2 (timeMeasure T)) :
    ∃ I : ℝ≥0 → Ω → E, IsVectorItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I := by
  exact exists_isVectorItoIntegral_of_coord (stdOrthonormalBasis ℝ E) hW hWc fun k ↦
    IsStronglyPredictable.locallyBrownianIntegrable_of_ae_memLp_timeMeasure
      (hH.continuous_comp (continuous_const.inner continuous_id))
      (hH₂.mono fun ω hω T ↦ (hω T).const_inner _)

/-- **Existence under finite expected energy.** For finite-dimensional `E`, against a pre-Brownian
motion relative to the filtration with almost surely continuous paths, a predictable `E`-valued
integrand with finite expected square energy on every finite horizon has a predictable Itô
integral. -/
theorem exists_isVectorItoIntegral_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hH : IsStronglyPredictable ℱ H)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    ∃ I : ℝ≥0 → Ω → E, IsVectorItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact exists_isVectorItoIntegral_of_coord (stdOrthonormalBasis ℝ E) hW hWc fun k ↦
    (hH.brownianIntegrable_const_inner hH₂ _).locallyBrownianIntegrable

/-- **The Itô isometry, in inner-product form.** For finite-dimensional `E`, against a
pre-Brownian motion relative to the filtration, `E`-valued Itô integrals `I` of `H` and `J` of
`K`, for integrands with finite expected square energy, satisfy `E⟪I_T, J_T⟫ = E ∫_(0,T] ⟪H, K⟫`
at every horizon `T`. -/
theorem IsVectorItoIntegral.integral_inner (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (hK₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry K) 2 ((timeMeasure T).prod P))
    (hI : IsVectorItoIntegral ℱ P W H I) (hJ : IsVectorItoIntegral ℱ P W K J) (T : ℝ≥0) :
    ∫ ω, ⟪I T ω, J T ω⟫_ℝ ∂P = ∫ p, ⟪H p.1 p.2, K p.1 p.2⟫_ℝ ∂(timeMeasure T).prod P := by
  let b := stdOrthonormalBasis ℝ E
  have hsum (x y : E) : ⟪x, y⟫_ℝ = ∑ k, ⟪b k, x⟫_ℝ * ⟪b k, y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  have hHk k := hI.brownianIntegrable_const_inner hH₂ (b k)
  have hKk k := hJ.brownianIntegrable_const_inner hK₂ (b k)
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

/-- **The Itô isometry.** For finite-dimensional `E`, against a pre-Brownian motion relative to
the filtration, an `E`-valued Itô integral `I` of an integrand `H` with finite expected square
energy satisfies `E‖I_T‖² = E ∫_(0,T] ‖H‖²` at every horizon `T`. -/
theorem IsVectorItoIntegral.integral_norm_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH₂ : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (hI : IsVectorItoIntegral ℱ P W H I) (T : ℝ≥0) :
    ∫ ω, ‖I T ω‖ ^ 2 ∂P = ∫ p, ‖H p.1 p.2‖ ^ 2 ∂(timeMeasure T).prod P := by
  simpa only [real_inner_self_eq_norm_sq] using hI.integral_inner hW hH₂ hH₂ hI T

end FiniteDimensional

end TauCeti.Probability
