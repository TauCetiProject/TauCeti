/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Ito.CrossIsometry
import TauCeti.Probability.Martingale.IncrementCriterion
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeIntegral

/-!
# Sums of Itô integrals against finitely many coordinates of a vector Brownian motion

Let `B` be a coordinate vector pre-Brownian motion relative to a filtration `ℱ`, with an arbitrary
index type, and let `s` be a finite set of indices. For Brownian-integrable integrands `H i` and
Itô integrals `I i` of `H i` against `B i`, the sum `M = ∑ i ∈ s, I i` is the Itô integral of the
row vector `(H i)_{i ∈ s}` against the vector `(B i)_{i ∈ s}`. Its isometry has the
Hilbert–Schmidt norm of the integrand on the right-hand side:
`E[(M t)²] = E ∫_(0,t] ∑ i ∈ s, (H i)²`.

The isometry is stated in polarized form, for `M` and the sum `N = ∑ i ∈ s, J i` of Itô integrals
of a second family `K i`, and also conditionally on the past. All of it follows by expanding the
product of the two sums and applying to each pair of indices the cross-isometry of
`TauCeti.Probability.BrownianMotion.Integral.Ito.CrossIsometry`, which cancels the pairs of
distinct indices. Path continuity of `B` and the usual conditions on `ℱ` are not needed.

## Main results

* `TauCeti.Probability.ae_continuous_sum_of_isItoIntegral`,
  `TauCeti.Probability.martingale_sum_of_isItoIntegral` and
  `TauCeti.Probability.memLp_sum_of_isItoIntegral`: a finite sum of Itô integrals, against possibly
  different integrators, has almost surely continuous paths. If the integrators are pre-Brownian
  motions relative to `ℱ` and the integrands are Brownian-integrable, then the sum is square
  integrable, and it is a martingale if the integrals are strongly adapted.
* `TauCeti.Probability.IsFilteredPreBrownianVector.integral_sum_mul_sum` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.integral_sum_sq`: the cross-isometry
  `E[M_T N_T] = E ∫_(0,T] ∑ i ∈ s, H i * K i`, and the isometry.
* `TauCeti.Probability.IsFilteredPreBrownianVector.setIntegral_sum_sub_mul_sum_sub`,
  `TauCeti.Probability.IsFilteredPreBrownianVector.condExp_sum_sub_mul_sum_sub` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.condExp_sum_sub_sq`: the same identities for the
  increments over `(u, t]`, on an event known at time `u` and conditionally on `ℱ u`.
* `TauCeti.Probability.IsFilteredPreBrownianVector.martingale_sum_mul_sum_sub` and
  `TauCeti.Probability.IsFilteredPreBrownianVector.martingale_sum_sq_sub`: the compensated products
  `M N - ∫_(0,·] ∑ i ∈ s, H i * K i` and `M² - ∫_(0,·] ∑ i ∈ s, (H i)²` are martingales.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W B H K I J : ι → ℝ≥0 → Ω → ℝ} {s : Finset ι}

/-- A finite sum of Itô integrals, against possibly different integrators, has almost surely
continuous paths. -/
theorem ae_continuous_sum_of_isItoIntegral (hI : ∀ i ∈ s, IsItoIntegral ℱ P (W i) (H i) (I i)) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ ∑ i ∈ s, I i t ω := by
  filter_upwards [(Finset.eventually_all s).2 fun i hi ↦ (hI i hi).ae_continuous] with ω hω
  exact continuous_finsetSum s hω

/-- A finite sum of strongly adapted Itô integrals of Brownian-integrable integrands, against
possibly different pre-Brownian motions relative to the same filtration, is a martingale. The
integrators may depend on each other in any way. -/
theorem martingale_sum_of_isItoIntegral (hW : ∀ i ∈ s, IsFilteredPreBrownianReal ℱ (W i) P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (W i) (H i) (I i)) (hIa : ∀ i ∈ s, StronglyAdapted ℱ (I i)) :
    Martingale (fun t ω ↦ ∑ i ∈ s, I i t ω) ℱ P := by
  have h := Finset.sum_induction I (Martingale · ℱ P) (fun _ _ ↦ .add) (martingale_zero ℝ ℱ P)
    fun i hi ↦ (hI i hi).martingale (hW i hi) (hH i hi) (hIa i hi)
  convert h using 2 with t
  ext ω
  simp

/-- A finite sum of Itô integrals of Brownian-integrable integrands, against possibly different
pre-Brownian motions relative to the same filtration, is square integrable at every time. -/
theorem memLp_sum_of_isItoIntegral (hW : ∀ i ∈ s, IsFilteredPreBrownianReal ℱ (W i) P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (W i) (H i) (I i)) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∑ i ∈ s, I i t ω) 2 P :=
  memLp_finsetSum s fun i hi ↦ (hI i hi).memLp (hW i hi) (hH i hi) t

namespace IsFilteredPreBrownianVector

/-- **The cross-isometry for finite sums of Itô integrals.** For Itô integrals `I i` of `H i` and
`J i` of `K i` against the coordinates `B i` of a vector pre-Brownian motion,
`E[(∑ i ∈ s, I i T) (∑ i ∈ s, J i T)] = E ∫_(0,T] ∑ i ∈ s, H i * K i` at every horizon `T`. -/
theorem integral_sum_mul_sum (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) (hK : ∀ i ∈ s, BrownianIntegrable ℱ P (K i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i))
    (hJ : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (K i) (J i)) (T : ℝ≥0) :
    ∫ ω, (∑ i ∈ s, I i T ω) * ∑ i ∈ s, J i T ω ∂P =
      ∫ p, ∑ i ∈ s, H i p.1 p.2 * K i p.1 p.2 ∂(timeMeasure T).prod P := by
  classical
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      Integrable (fun ω ↦ I i T ω * J j T ω) P :=
    ((hI i hi).memLp (hB.isFilteredPreBrownianReal i) (hH i hi) T).integrable_mul
      ((hJ j hj).memLp (hB.isFilteredPreBrownianReal j) (hK j hj) T)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s (hint i hi),
    integral_finsetSum (f := fun i (p : ℝ≥0 × Ω) ↦ H i p.1 p.2 * K i p.1 p.2) s fun i hi ↦
      ((hH i hi).memLp_timeMeasure T).integrable_mul ((hK i hi).memLp_timeMeasure T)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (hint i hi), Finset.sum_congr rfl fun j hj ↦
    hB.integral_mul_of_isItoIntegral i j (hH i hi) (hK j hj) (hI i hi) (hJ j hj) T,
    Finset.sum_ite_eq, ite_eq_left hi]

/-- **The Itô isometry for finite sums of Itô integrals.** For Itô integrals `I i` of `H i` against
the coordinates `B i` of a vector pre-Brownian motion,
`E[(∑ i ∈ s, I i T)²] = E ∫_(0,T] ∑ i ∈ s, (H i)²` at every horizon `T`. -/
theorem integral_sum_sq (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i)) (T : ℝ≥0) :
    ∫ ω, (∑ i ∈ s, I i T ω) ^ 2 ∂P =
      ∫ p, ∑ i ∈ s, H i p.1 p.2 ^ 2 ∂(timeMeasure T).prod P := by
  simpa only [pow_two] using hB.integral_sum_mul_sum hH hH hI hI T

/-- **The cross-isometry for increments of finite sums, on a past event.** For Itô integrals `I i`
of `H i` and `J i` of `K i` against `B i`, `u ≤ t` and an event `A` known at time `u`, the integral
over `A` of the product of the increments over `(u, t]` of `∑ i ∈ s, I i` and `∑ i ∈ s, J i` is the
integral over `A` of `∫_(u,t] ∑ i ∈ s, H i * K i`. The integrals need not be adapted. -/
theorem setIntegral_sum_sub_mul_sum_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) (hK : ∀ i ∈ s, BrownianIntegrable ℱ P (K i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i))
    (hJ : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (K i) (J i)) {u t : ℝ≥0} (hut : u ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
    ∫ ω in A, ((∑ i ∈ s, I i t ω) - ∑ i ∈ s, I i u ω) *
        ((∑ i ∈ s, J i t ω) - ∑ i ∈ s, J i u ω) ∂P =
      ∫ ω in A, ((∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure t) -
        ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure u) ∂P := by
  classical
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      IntegrableOn (fun ω ↦ (I i t ω - I i u ω) * (J j t ω - J j u ω)) A P :=
    have hIi := (hI i hi).memLp (hB.isFilteredPreBrownianReal i) (hH i hi)
    have hJj := (hJ j hj).memLp (hB.isFilteredPreBrownianReal j) (hK j hj)
    (((hIi t).sub (hIi u)).integrable_mul ((hJj t).sub (hJj u))).integrableOn
  -- Almost surely, the sum may be taken out of the time integrals.
  have hpath : ∀ᵐ ω ∂P, ω ∈ A → (∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure t) -
      ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure u =
        ∑ i ∈ s, ((∫ r, H i r ω * K i r ω ∂timeMeasure t) -
          ∫ r, H i r ω * K i r ω ∂timeMeasure u) := by
    filter_upwards [(Finset.eventually_all s).2 fun i hi ↦
        (hH i hi).locallyBrownianIntegrable.ae_memLp_timeMeasure,
      (Finset.eventually_all s).2 fun i hi ↦
        (hK i hi).locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hHω hKω _
    have hsum (v : ℝ≥0) : ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure v =
        ∑ i ∈ s, ∫ r, H i r ω * K i r ω ∂timeMeasure v :=
      integral_finsetSum s fun i hi ↦ (hHω i hi v).integrable_mul (hKω i hi v)
    rw [hsum, hsum, Finset.sum_sub_distrib]
  have hintR (i : ι) (hi : i ∈ s) : IntegrableOn (fun ω ↦
      (∫ r, H i r ω * K i r ω ∂timeMeasure t) - ∫ r, H i r ω * K i r ω ∂timeMeasure u) A P :=
    (((hH i hi).integrable_integral_mul_timeMeasure (hK i hi) t).sub
      ((hH i hi).integrable_integral_mul_timeMeasure (hK i hi) u)).integrableOn
  rw [setIntegral_congr_ae (ℱ.le u A hA) hpath, integral_finsetSum s hintR]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul_sum]
  rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s (hint i hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (hint i hi), Finset.sum_congr rfl fun j hj ↦
    hB.setIntegral_sub_mul_sub i j (hH i hi) (hK j hj) (hI i hi) (hJ j hj) hut hA,
    Finset.sum_ite_eq, ite_eq_left hi]

/-- **The conditional cross-isometry for finite sums of Itô integrals.** For Itô integrals `I i` of
`H i` and `J i` of `K i` against `B i` and `u ≤ t`, the conditional expectation given `ℱ u` of the
product of the increments over `(u, t]` of `∑ i ∈ s, I i` and `∑ i ∈ s, J i` is almost surely that
of `∫_(u,t] ∑ i ∈ s, H i * K i`. -/
theorem condExp_sum_sub_mul_sum_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) (hK : ∀ i ∈ s, BrownianIntegrable ℱ P (K i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i))
    (hJ : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (K i) (J i)) {u t : ℝ≥0} (hut : u ≤ t) :
    P[fun ω ↦ ((∑ i ∈ s, I i t ω) - ∑ i ∈ s, I i u ω) *
        ((∑ i ∈ s, J i t ω) - ∑ i ∈ s, J i u ω) | ℱ u] =ᵐ[P]
      P[fun ω ↦ (∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure t) -
        ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure u | ℱ u] := by
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hIs := memLp_sum_of_isItoIntegral (fun i _ ↦ hB.isFilteredPreBrownianReal i) hH hI
  have hJs := memLp_sum_of_isItoIntegral (fun i _ ↦ hB.isFilteredPreBrownianReal i) hK hJ
  have hint (r : ℝ≥0) :
      Integrable (fun ω ↦ ∫ v, ∑ i ∈ s, H i v ω * K i v ω ∂timeMeasure r) P :=
    (integrable_finsetSum s fun i hi ↦ ((hH i hi).memLp_timeMeasure r).integrable_mul
      ((hK i hi).memLp_timeMeasure r)).integral_prod_right
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u)
    (((hIs t).sub (hIs u)).integrable_mul ((hJs t).sub (hJs u)))
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  refine (setIntegral_condExp (ℱ.le u) ((hint t).sub (hint u)) hA).trans ?_
  exact (hB.setIntegral_sum_sub_mul_sum_sub hH hK hI hJ hut hA).symm

/-- **The conditional Itô isometry for finite sums of Itô integrals.** For Itô integrals `I i` of
`H i` against `B i` and `u ≤ t`, the conditional expectation given `ℱ u` of the squared increment
over `(u, t]` of `∑ i ∈ s, I i` is almost surely that of `∫_(u,t] ∑ i ∈ s, (H i)²`. -/
theorem condExp_sum_sub_sq (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i)) {u t : ℝ≥0} (hut : u ≤ t) :
    P[fun ω ↦ ((∑ i ∈ s, I i t ω) - ∑ i ∈ s, I i u ω) ^ 2 | ℱ u] =ᵐ[P]
      P[fun ω ↦ (∫ r, ∑ i ∈ s, H i r ω ^ 2 ∂timeMeasure t) -
        ∫ r, ∑ i ∈ s, H i r ω ^ 2 ∂timeMeasure u | ℱ u] := by
  simpa only [pow_two] using hB.condExp_sum_sub_mul_sum_sub hH hH hI hI hut

/-- **The compensated product of two finite sums of Itô integrals.** For strongly adapted Itô
integrals `I i` of `H i` and `J i` of `K i` against `B i`, the process
`(∑ i ∈ s, I i) (∑ i ∈ s, J i) - ∫_(0,·] ∑ i ∈ s, H i * K i` is a martingale. -/
theorem martingale_sum_mul_sum_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) (hK : ∀ i ∈ s, BrownianIntegrable ℱ P (K i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i))
    (hJ : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (K i) (J i))
    (hIa : ∀ i ∈ s, StronglyAdapted ℱ (I i)) (hJa : ∀ i ∈ s, StronglyAdapted ℱ (J i)) :
    Martingale (fun t ω ↦ (∑ i ∈ s, I i t ω) * (∑ i ∈ s, J i t ω) -
      ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure t) ℱ P := by
  have := hB.toIsPreBrownianVector.isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ fun r ω ↦ ∑ i ∈ s, H i r ω * K i r ω := by
    convert IsStronglyPredictable.finsetSum (X := fun i r ω ↦ H i r ω * K i r ω) fun i hi ↦
      (hH i hi).isStronglyPredictable.mul (hK i hi).isStronglyPredictable using 1
    ext r ω
    simp
  have hA : StronglyAdapted ℱ fun t ω ↦ ∫ r, ∑ i ∈ s, H i r ω * K i r ω ∂timeMeasure t := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      (hpred.isStronglyProgressive.integral_Ioc nnvolume 0).stronglyAdapted
  have hW (i : ι) (_ : i ∈ s) := hB.isFilteredPreBrownianReal i
  exact (martingale_sum_of_isItoIntegral hW hH hI hIa).bilin_sub_of_condExp_bilin_sub_sub
    (martingale_sum_of_isItoIntegral hW hK hJ hJa) (.mul ℝ ℝ)
    (memLp_sum_of_isItoIntegral hW hH hI) (memLp_sum_of_isItoIntegral hW hK hJ) hA
    (fun t ↦ (integrable_finsetSum s fun i hi ↦ ((hH i hi).memLp_timeMeasure t).integrable_mul
      ((hK i hi).memLp_timeMeasure t)).integral_prod_right)
    fun _ _ hut ↦ hB.condExp_sum_sub_mul_sum_sub hH hK hI hJ hut

/-- **The compensated square of a finite sum of Itô integrals.** For strongly adapted Itô integrals
`I i` of `H i` against `B i`, the process `(∑ i ∈ s, I i)² - ∫_(0,·] ∑ i ∈ s, (H i)²` is a
martingale. -/
theorem martingale_sum_sq_sub (hB : IsFilteredPreBrownianVector ℱ B P)
    (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (hI : ∀ i ∈ s, IsItoIntegral ℱ P (B i) (H i) (I i)) (hIa : ∀ i ∈ s, StronglyAdapted ℱ (I i)) :
    Martingale (fun t ω ↦ (∑ i ∈ s, I i t ω) ^ 2 -
      ∫ r, ∑ i ∈ s, H i r ω ^ 2 ∂timeMeasure t) ℱ P := by
  simpa only [pow_two] using hB.martingale_sum_mul_sum_sub hH hH hI hI hIa hIa

end IsFilteredPreBrownianVector

end TauCeti.Probability
