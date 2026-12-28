/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import Mathlib.Probability.Process.LocalProperty
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Martingale.Local.Exponential
import TauCeti.Probability.Martingale.Local.InitialMultiplier
import TauCeti.Probability.Martingale.Local.Version

/-!
# Lévy's characterization of Brownian motion

A continuous local martingale `M` with quadratic variation `t` is a Brownian motion if it starts at
zero, and in general `M - M₀` is a Brownian motion. That it has quadratic variation `t` is expressed
by saying that `M ^ 2 - t` is a local martingale. The independence of the increments from the past
is part of the conclusion.

The filtration need not be complete or right-continuous, and the paths are continuous only almost
surely. The conclusion is that the process is a pre-Brownian motion relative to the filtration:
together with the assumed continuity of its paths, this says that it is a Brownian motion.

## Main results

* `MeasureTheory.StronglyAdapted.isFilteredPreBrownianReal_of_locally_martingale`: an adapted real
  process which starts at zero.
* `MeasureTheory.StronglyAdapted.isFilteredPreBrownianReal_sub_of_locally_martingale`: an adapted
  real process with any initial value.
* `MeasureTheory.StronglyAdapted.isFilteredPreBrownianVector_of_locally_martingale` and
  `MeasureTheory.StronglyAdapted.isFilteredPreBrownianVector_sub_of_locally_martingale`: a family of
  adapted real processes, starting at zero or anywhere, whose products `M i * M j` for `i ≠ j` are
  local martingales.
* `MeasureTheory.StronglyAdapted.isFilteredPreBrownian_sub_of_locally_martingale_inner`: a process
  in a finite-dimensional real inner product space.
* `MeasureTheory.StronglyAdapted.isFilteredPreBrownian_sub_of_locally_martingale_cexp`: the same if
  the processes `exp (i ⟪X, u⟫ + ‖u‖ ^ 2 t / 2)` are local martingales, without continuity of the
  paths.
* `ProbabilityTheory.Locally.exists_isStronglyPredictable_indist_isFilteredPreBrownianReal` and
  `ProbabilityTheory.Locally.exists_isStronglyPredictable_indist_isFilteredPreBrownianReal_sub`: a
  real process which is not assumed to be adapted has a predictable version `B`. If the process
  starts at zero, then `B` is a Brownian motion, and in general `B - B 0` is one.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 3.3.16.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, Theorem 3.6.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal RealInnerProductSpace

namespace MeasureTheory.StronglyAdapted

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X : ℝ≥0 → Ω → E}

/-- **Brownian motion from its exponentials.** Let `X` be an adapted process in a finite-dimensional
real inner product space. If `exp (i ⟪X, u⟫ + ‖u‖ ^ 2 t / 2)` is a local martingale for every vector
`u`, then `X - X 0` is a pre-Brownian motion relative to the filtration. No regularity of the paths
is assumed, and the filtration need not be complete or right-continuous. -/
theorem isFilteredPreBrownian_sub_of_locally_martingale_cexp [IsProbabilityMeasure P]
    (hX : StronglyAdapted 𝓕 X)
    (h : ∀ u : E, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ Complex.exp (⟪X t ω, u⟫ * Complex.I + ‖u‖ ^ 2 / 2 * t)) P) :
    IsFilteredPreBrownian 𝓕 (fun t ω ↦ X t ω - X 0 ω) P := by
  have key ⦃s t : ℝ≥0⦄ (hst : s ≤ t) :
      HasLaw (X t - X s) ((stdGaussian E).map fun x : E ↦ √((t - s : ℝ≥0) : ℝ) • x) P ∧
        Indep (.comap (X t - X s) inferInstance) (𝓕 s) P := by
    refine hasLaw_and_indep_of_setIntegral_cexp_inner_eq fun A hA u ↦ ?_
    have hc : ((t - s : ℝ≥0) : ℝ) = 2 * ((t - s) / 2) := by
      rw [NNReal.coe_sub hst]
      ring
    have hc0 : (0 : ℝ) ≤ (t - s) / 2 := div_nonneg (sub_nonneg.2 (by exact_mod_cast hst)) two_pos.le
    have hXu : StronglyAdapted 𝓕 fun t ω ↦ ⟪X t ω, u⟫ :=
      fun t ↦ (hX t).inner stronglyMeasurable_const
    have hint := hXu.setIntegral_cexp_sub_eq (c := ‖u‖ ^ 2) (by simpa using h u) hst hA
    simp only [Pi.sub_apply, inner_sub_left]
    rw [hint, charFun_map_smul, hc, TauCeti.charFun_stdGaussian_sqrt_smul hc0]
    congr 2
    push_cast
    ring
  have hY : Adapted 𝓕 fun t ω ↦ X t ω - X 0 ω := fun t ↦
    (hX.adapted t).fun_sub (hX.adapted.measurable_le (zero_le (a := t)))
  have hindep ⦃s t : ℝ≥0⦄ (hst : s ≤ t) : Indep
      (.comap ((fun ω ↦ X t ω - X 0 ω) - fun ω ↦ X s ω - X 0 ω) inferInstance) (𝓕 s) P := by
    simpa only [Pi.sub_def, sub_sub_sub_cancel_right] using (key hst).2
  exact ⟨(hY.hasIndepIncrements hindep).isPreBrownian_of_hasLaw fun t ↦ by
    simpa only [tsub_zero, Pi.sub_def] using (key (zero_le (a := t))).1, hY, hindep⟩

/-- **Lévy's characterization, coordinate-free.** Let `X` be an adapted process in a
finite-dimensional real inner product space with almost surely continuous paths. If `⟪X, u⟫` and
`⟪X, u⟫ ^ 2 - ‖u‖ ^ 2 t` are local martingales for every vector `u`, then `X - X 0` is a
pre-Brownian motion relative to the filtration. The filtration need not be complete or
right-continuous. -/
theorem isFilteredPreBrownian_sub_of_locally_martingale_inner [IsProbabilityMeasure P]
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hM : ∀ u : E, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ ⟪X t ω, u⟫) P)
    (hN : ∀ u : E, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
      (fun t ω ↦ ⟪X t ω, u⟫ ^ 2 - ‖u‖ ^ 2 * t) P) :
    IsFilteredPreBrownian 𝓕 (fun t ω ↦ X t ω - X 0 ω) P := by
  refine hX.isFilteredPreBrownian_sub_of_locally_martingale_cexp fun u ↦ ?_
  have hXu : StronglyAdapted 𝓕 fun t ω ↦ ⟪X t ω, u⟫ := fun t ↦ (hX t).inner stronglyMeasurable_const
  have := hXu.locally_martingale_cexp (A := fun t _ ↦ ‖u‖ ^ 2 * t)
    (fun t ↦ stronglyMeasurable_const) (hc.mono fun ω hω ↦ by fun_prop)
    (.of_forall fun _ ↦ by fun_prop) (.of_forall fun _ s t hst ↦ by dsimp only; gcongr)
    (hM u) (hN u) Complex.I
  simpa [neg_div, mul_comm, mul_left_comm, div_eq_mul_inv] using this

/-- **Lévy's characterization of Brownian motion, any initial value.** Let `M` be an adapted real
process with almost surely continuous paths. If `M` and `M ^ 2 - t` are local martingales, then `M -
M 0` is a pre-Brownian motion relative to the filtration. The filtration need not be complete or
right-continuous, and `M 0` need not be integrable. -/
theorem isFilteredPreBrownianReal_sub_of_locally_martingale [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - t) P) :
    IsFilteredPreBrownianReal 𝓕 (fun t ω ↦ M t ω - M 0 ω) P := by
  have h : IsFilteredPreBrownian 𝓕 (fun t ω ↦ M t ω - M 0 ω) P := by
    refine hM.isFilteredPreBrownian_sub_of_locally_martingale_inner hc (fun u ↦ ?_) fun u ↦ ?_
    · simpa using hMl.martingale_smul_initial (stronglyMeasurable_const (b := u))
    · simpa [mul_pow, mul_sub] using
        hNl.martingale_smul_initial (stronglyMeasurable_const (b := u ^ 2))
  exact ⟨isPreBrownian_real_iff.1 h.toIsPreBrownian, h.adapted, h.indep_sub⟩

/-- **Lévy's characterization of Brownian motion.** Let `M` be an adapted real process with almost
surely continuous paths which almost surely starts at zero. If `M` and `M ^ 2 - t` are local
martingales, that is, if `M` is a local martingale with quadratic variation `t`, then `M` is a
pre-Brownian motion relative to the filtration. In particular its increments are independent of the
past. The filtration need not be complete or right-continuous. -/
theorem isFilteredPreBrownianReal_of_locally_martingale [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hMl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P)
    (hNl : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - t) P) :
    IsFilteredPreBrownianReal 𝓕 M P :=
  (hM.isFilteredPreBrownianReal_sub_of_locally_martingale hc hMl hNl).congr hM.adapted
    fun t ↦ h0.mono fun ω hω ↦ by simp [hω]

/-- The case of finitely many coordinates of
`MeasureTheory.StronglyAdapted.isFilteredPreBrownianVector_sub_of_locally_martingale`. -/
private theorem isFilteredPreBrownianVector_sub_of_locally_martingale_of_finite
    [IsProbabilityMeasure P] {ι : Type*} [Finite ι] {M : ι → ℝ≥0 → Ω → ℝ}
    (hM : ∀ i, StronglyAdapted 𝓕 (M i))
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (M i · ω))
    (hMl : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - t) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P) :
    IsFilteredPreBrownianVector 𝓕 (fun i t ω ↦ M i t ω - M i 0 ω) P := by
  classical
  have := Fintype.ofFinite ι
  let X (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 (M · t ω)
  have hinner (u : EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) : ⟪X t ω, u⟫ = ∑ i, u i * M i t ω := by
    simp [X, PiLp.inner_apply]
  have hcov (f : ℝ≥0 → ℝ) (s t : ℝ≥0) (hst : s ⋖ t) : f t = f s :=
    (not_covBy_of_denselyOrdered hst).elim
  have hX : StronglyAdapted 𝓕 X := fun t ↦
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp_stronglyMeasurable (.of_eval fun i ↦ hM i t)
  have hcX : ∀ᵐ ω ∂P, Continuous (X · ω) := (ae_all_iff.2 hc).mono fun ω h ↦
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp (continuous_pi h)
  have hsmul {Y : ℝ≥0 → Ω → ℝ} (hY : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 Y P) (a : ℝ) :
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ a * Y t ω) P := by
    simpa only [smul_eq_mul] using hY.martingale_smul_initial (stronglyMeasurable_const (b := a))
  have h : IsFilteredPreBrownian 𝓕 (fun t ω ↦ X t ω - X 0 ω) P := by
    refine hX.isFilteredPreBrownian_sub_of_locally_martingale_inner hcX (fun u ↦ ?_) fun u ↦ ?_
    · simp only [hinner]
      exact locally_martingale_finsetSum (fun i _ t ↦ (hM i t).const_mul _)
        (fun i _ ↦ (hc i).mono fun ω h ↦ h.const_mul _)
        (fun i _ ↦ .of_forall fun ω ↦ hcov fun t ↦ u i * M i t ω)
        fun i _ ↦ hsmul (hMl i) (u i)
    · have hprod (p : ι × ι) : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕
          (fun t ω ↦ M p.1 t ω * M p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0) P := by
        rcases eq_or_ne p.1 p.2 with hp | hp
        · simpa [hp, ← sq] using hsq p.2
        · simpa [hp] using hmul hp
      -- the square of the sum minus `‖u‖ ^ 2 t`, as a sum over the pairs of coordinates
      have hsum (t : ℝ≥0) (ω : Ω) : (∑ i, u i * M i t ω) ^ 2 - (∑ i, u i ^ 2) * t = ∑ p : ι × ι,
          (u p.1 * u p.2) * (M p.1 t ω * M p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0) := by
        simp [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, ← Finset.sum_mul, mul_sub,
          mul_mul_mul_comm]
      simp only [hinner, EuclideanSpace.real_norm_sq_eq, hsum]
      refine locally_martingale_finsetSum (fun p _ t ↦ ?_) (fun p _ ↦ ?_)
        (fun p _ ↦ .of_forall fun ω ↦ hcov fun t ↦
          (u p.1 * u p.2) * (M p.1 t ω * M p.2 t ω - if p.1 = p.2 then (t : ℝ) else 0)) fun p _ ↦ ?_
      · exact (((hM p.1 t).fun_mul (hM p.2 t)).fun_sub stronglyMeasurable_const).const_mul _
      · filter_upwards [hc p.1, hc p.2] with ω h1 h2
        split_ifs <;> fun_prop
      · exact hsmul (hprod p) (u p.1 * u p.2)
  simpa only [EuclideanSpace.basisFun_inner, PiLp.sub_apply, X] using
    h.isFilteredPreBrownianVector_of_orthonormal (EuclideanSpace.basisFun ι ℝ).orthonormal

/-- **Lévy's characterization of Brownian motion for vectors, any initial value.** Let `M i`, for
`i` in any index type, be adapted real processes with almost surely continuous paths. If all `M i`
and `M i ^ 2 - t`, and all products `M i * M j` with `i ≠ j`, are local martingales, then the `M i -
M i 0` are the coordinates of a vector pre-Brownian motion relative to the filtration: they are
independent, and the increments of the whole family are independent of the past. The filtration need
not be complete or right-continuous. -/
theorem isFilteredPreBrownianVector_sub_of_locally_martingale [IsProbabilityMeasure P] {ι : Type*}
    {M : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ i, StronglyAdapted 𝓕 (M i))
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (M i · ω))
    (hMl : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - t) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P) :
    IsFilteredPreBrownianVector 𝓕 (fun i t ω ↦ M i t ω - M i 0 ω) P := by
  have key (S : Finset ι) : IsFilteredPreBrownianVector 𝓕 (fun (i : S) t ω ↦ M i t ω - M i 0 ω) P :=
    isFilteredPreBrownianVector_sub_of_locally_martingale_of_finite (fun i ↦ hM i) (fun i ↦ hc i)
      (fun i ↦ hMl i) (fun i ↦ hsq i) fun i j hij ↦ hmul (Subtype.coe_ne_coe.2 hij)
  refine ⟨⟨fun i ↦ (key {i}).isPreBrownianReal ⟨i, Finset.mem_singleton_self i⟩,
    iIndepFun_iff_finset.2 fun S ↦ by
      simpa only [Finset.restrict_def] using (key S).iIndepFun⟩,
      fun i ↦ (key {i}).adapted ⟨i, Finset.mem_singleton_self i⟩, fun s t hst ↦ ?_⟩
  -- a family of random variables is independent of the past if every finite subfamily is
  have hm (i : ι) (r : ℝ≥0) : Measurable (M i r) := (hM i).adapted.measurable
  have hi : @IndepFun Ω (ι → ℝ) Ω mΩ inferInstance (𝓕 s)
      (fun ω i ↦ M i t ω - M i 0 ω - (M i s ω - M i 0 ω)) id P := by
    refine @IndepFun.process_indepFun _ _ mΩ P _ _ _ (𝓕 s) _ _
      (fun i ↦ by fun_prop) (measurable_id'' (𝓕.le s))
        (fun S ↦ ?_) _
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using (key S).indep_sub hst
  simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hi

/-- **Lévy's characterization of Brownian motion for vectors.** Let `M i`, for `i` in any index
type, be adapted real processes with almost surely continuous paths which almost surely start at
zero. If all `M i` and `M i ^ 2 - t`, and all products `M i * M j` with `i ≠ j`, are local
martingales, then the `M i` are the coordinates of a vector pre-Brownian motion relative to the
filtration. The filtration need not be complete or right-continuous. -/
theorem isFilteredPreBrownianVector_of_locally_martingale [IsProbabilityMeasure P] {ι : Type*}
    {M : ι → ℝ≥0 → Ω → ℝ} (hM : ∀ i, StronglyAdapted 𝓕 (M i))
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (M i · ω)) (h0 : ∀ i, ∀ᵐ ω ∂P, M i 0 ω = 0)
    (hMl : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (M i) P)
    (hsq : ∀ i, Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω ^ 2 - t) P)
    (hmul : Pairwise fun i j ↦
      Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M i t ω * M j t ω) P) :
    IsFilteredPreBrownianVector 𝓕 M P := by
  have h := isFilteredPreBrownianVector_sub_of_locally_martingale hM hc hMl hsq hmul
  exact ⟨h.toIsPreBrownianVector.congr fun i t ↦ (h0 i).mono fun ω hω ↦ by simp [hω],
    fun i ↦ (hM i).adapted, fun s t hst ↦ by simpa using h.indep_sub hst⟩

end MeasureTheory.StronglyAdapted

namespace ProbabilityTheory.Locally

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- **Lévy's characterization without adaptedness, any initial value.** Let `M` be a real process
with almost surely continuous paths. If `M` and `M ^ 2 - t` are local martingales, of which only the
stopped processes are adapted, then `M` is indistinguishable from a predictable process `B` such
that `B - B 0` is a pre-Brownian motion relative to the filtration. The filtration need not be
complete or right-continuous. -/
theorem exists_isStronglyPredictable_indist_isFilteredPreBrownianReal_sub
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (hN : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - t) P) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 B ∧ B ≡ᵐ[P] M ∧
      IsFilteredPreBrownianReal 𝓕 (fun t ω ↦ B t ω - B 0 ω) P := by
  obtain ⟨B, hB, hBM, hBl⟩ :=
    hM.exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
      (hc.mono fun ω h ↦ h.isLeftContinuous)
      (.of_forall fun ω s t hst ↦ (not_covBy_of_denselyOrdered hst).elim)
  have hBp := hB.isStronglyProgressive
  refine ⟨B, hB, hBM,
    hBp.stronglyAdapted.isFilteredPreBrownianReal_sub_of_locally_martingale ?_ hBl ?_⟩
  · filter_upwards [hc, hBM] with ω h1 h2
    simpa only [h2] using h1
  · refine IsStronglyProgressive.locally_martingale_of_indist ?_ hN ?_
    · have ht : IsStronglyProgressive 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) :=
        StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ stronglyMeasurable_const)
          fun _ ↦ NNReal.continuous_coe
      simpa only [sq] using (hBp.mul hBp).sub ht
    · filter_upwards [hBM] with ω h t
      rw [h]

/-- **Lévy's characterization without adaptedness.** Let `M` be a real process with almost surely
continuous paths which almost surely starts at zero. If `M` and `M ^ 2 - t` are local martingales,
of which only the stopped processes are adapted, then `M` is indistinguishable from a predictable
pre-Brownian motion relative to the filtration. The filtration need not be complete or
right-continuous. -/
theorem exists_isStronglyPredictable_indist_isFilteredPreBrownianReal
    (hM : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 M P) (hc : ∀ᵐ ω ∂P, Continuous (M · ω))
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hN : Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 (fun t ω ↦ M t ω ^ 2 - t) P) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 B ∧ B ≡ᵐ[P] M ∧
      IsFilteredPreBrownianReal 𝓕 B P := by
  obtain ⟨B, hB, hBM, h⟩ :=
    hM.exists_isStronglyPredictable_indist_isFilteredPreBrownianReal_sub hc hN
  refine ⟨B, hB, hBM, h.congr hB.isStronglyProgressive.stronglyAdapted.adapted fun t ↦ ?_⟩
  filter_upwards [h0, hBM] with ω h1 h2
  rw [h2 0, h1, sub_zero]

end ProbabilityTheory.Locally
