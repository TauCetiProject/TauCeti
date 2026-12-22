/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Set
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.RadonProbability.Basic

/-!
# Convex combinations and barycenters of Radon probabilities

On a compact Hausdorff space `X`, Radon probabilities are the normalized positive functionals on
`C(X, ℝ)` (`TauCeti.RadonProbability.equivFunctional`), so averages of Radon probabilities are
defined through averages of their functionals.

Radon probabilities form a convex space in the sense of Mathlib's `Convexity.ConvexSpace`
(`TauCeti.RadonProbability.instConvexSpace`): the convex combination with finitely supported
weights `w` integrates each continuous `h` to `∑ μ, w μ * ∫ h dμ`, and its measure is the
corresponding combination of measures. For a probability measure `P` on `RadonProbability X`, the
barycenter `TauCeti.RadonProbability.barycenter P` integrates each continuous `h` to
`∫ (∫ h dμ) dP(μ)`; the inner integral is a continuous function of `μ`
(`TauCeti.RadonProbability.continuous_integral`), hence bounded and integrable. The barycenter of
the Dirac mass at `μ` is `μ`.

Pushforward along a continuous map is affine and commutes with barycenters, so the Radon
probabilities invariant under a continuous map, or under every map `m • ·` of an action, form a
convex set (`Convexity.IsConvexSet`); they are also closed under barycenters of probability
measures concentrated on them. With `TauCeti.RadonProbability.isCompact_setOf_forall_map_smul_eq`
they form a compact convex set.

## Main definitions

* `TauCeti.RadonProbability.instConvexSpace`: the convex space of Radon probabilities.
* `TauCeti.RadonProbability.barycenter`: the barycenter of a probability measure on
  `RadonProbability X`.

## Main results

* `TauCeti.RadonProbability.integral_sConvexComb`,
  `TauCeti.RadonProbability.integral_convexCombPair`,
  `TauCeti.RadonProbability.integral_barycenter`: integrals against convex combinations and
  barycenters.
* `TauCeti.RadonProbability.toMeasure_sConvexComb`,
  `TauCeti.RadonProbability.toMeasure_convexCombPair`: the underlying measures.
* `TauCeti.RadonProbability.isAffineMap_map`, `TauCeti.RadonProbability.map_barycenter`:
  pushforward commutes with convex combinations and barycenters.
* `TauCeti.RadonProbability.barycenter_dirac`.
* `TauCeti.RadonProbability.isConvexSet_setOf_forall_map_smul_eq`,
  `TauCeti.RadonProbability.barycenter_mem_setOf_forall_map_smul_eq`: invariant Radon
  probabilities of an action form a convex set closed under barycenters.
-/

public section

noncomputable section

open Convexity MeasureTheory Set

namespace TauCeti

namespace RadonProbability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [T2Space X]

omit [T2Space X] in
/-- Integration of a fixed continuous function is continuous in the Radon probability. -/
theorem continuous_integral (h : C(X, ℝ)) :
    Continuous fun μ : RadonProbability X ↦ ∫ x, h x ∂μ.toMeasure := by
  refine ((continuous_apply h).comp isInducing_integralLinearMap.continuous).congr fun μ ↦ ?_
  exact integralLinearMap_apply μ h

/-! ### Convex combinations -/

/-- The Radon probabilities on a compact Hausdorff space form a convex space: the convex
combination with weights `w` is the Radon probability of the functional `h ↦ ∑ μ, w μ * ∫ h dμ`
(`TauCeti.RadonProbability.integral_sConvexComb`). -/
instance instConvexSpace : ConvexSpace ℝ (RadonProbability X) :=
  .mk (fun w ↦ ofFunctional (w.weights.sum fun μ r ↦ r • μ.integralLinearMap)
      (by simp [LinearMap.finsupp_sum_apply])
      fun h hh ↦ by
        rw [LinearMap.finsupp_sum_apply]
        exact Finsupp.sum_nonneg fun μ _ ↦ mul_nonneg (w.nonneg μ) (μ.integralLinearMap_nonneg hh))
    (fun μ ↦ ext_of_integral_eq_on_continuousMap fun h ↦ by simp)
    -- Associativity: both sides integrate `h` to `∑ w, f w * ∑ μ, w μ * ∫ h dμ`.
    fun f ↦ ext_of_integral_eq_on_continuousMap fun h ↦ by
      simp only [integral_ofFunctional, LinearMap.finsupp_sum_apply, LinearMap.smul_apply,
        integralLinearMap_apply, smul_eq_mul, StdSimplex.weights_map,
        StdSimplex.weights_sConvexComb]
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _,
        Finsupp.sum_sum_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
      refine Finsupp.sum_congr fun w _ ↦ ?_
      simp only [integral_ofFunctional, LinearMap.finsupp_sum_apply, LinearMap.smul_apply,
        integralLinearMap_apply, smul_eq_mul]
      rw [Finsupp.sum_smul_index fun _ ↦ zero_mul _, Finsupp.mul_sum]
      simp_rw [mul_assoc]

/-- Integrating against a convex combination of Radon probabilities. -/
@[simp]
theorem integral_sConvexComb (w : StdSimplex ℝ (RadonProbability X)) (h : C(X, ℝ)) :
    ∫ x, h x ∂(sConvexComb w).toMeasure = w.weights.sum fun μ r ↦ r * ∫ x, h x ∂μ.toMeasure :=
  (integral_ofFunctional (w.weights.sum fun μ r ↦ r • μ.integralLinearMap) _ _ h).trans
    (by simp [LinearMap.finsupp_sum_apply])

/-- Integrating against a binary convex combination of Radon probabilities. -/
@[simp]
theorem integral_convexCombPair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (μ ν : RadonProbability X) (h : C(X, ℝ)) :
    ∫ x, h x ∂(convexCombPair s t hs ht hst μ ν).toMeasure =
      s * ∫ x, h x ∂μ.toMeasure + t * ∫ x, h x ∂ν.toMeasure := by
  classical
  simp [convexCombPair, StdSimplex.duple, Finsupp.sum_add_index, add_mul]

/-- The measure of a convex combination of Radon probabilities is the convex combination of
their measures. -/
theorem toMeasure_sConvexComb (w : StdSimplex ℝ (RadonProbability X)) :
    (sConvexComb w).toMeasure = w.weights.sum fun μ r ↦ ENNReal.ofReal r • μ.toMeasure := by
  have (ρ : RadonProbability X) (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • ρ.toMeasure) :=
    ρ.toMeasure.smul_finite ENNReal.ofReal_ne_top
  rw [Finsupp.sum]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦
    (integral_sConvexComb w h.toContinuousMap).trans ?_
  rw [Finsupp.sum,
    integral_finsetSum_measure (f := h) fun μ _ ↦ (h.continuous.integrable_of_hasCompactSupport
      h.hasCompactSupport).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (w.nonneg μ), smul_eq_mul]
  rfl

/-- The measure of a binary convex combination of Radon probabilities. -/
theorem toMeasure_convexCombPair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (μ ν : RadonProbability X) :
    (convexCombPair s t hs ht hst μ ν).toMeasure =
      ENNReal.ofReal s • μ.toMeasure + ENNReal.ofReal t • ν.toMeasure := by
  have (ρ : RadonProbability X) (r : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • ρ.toMeasure) :=
    ρ.toMeasure.smul_finite ENNReal.ofReal_ne_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun h ↦
    (integral_convexCombPair hs ht hst μ ν h.toContinuousMap).trans ?_
  have hint (ρ : RadonProbability X) : Integrable h ρ.toMeasure :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  rw [integral_add_measure ((hint μ).smul_measure ENNReal.ofReal_ne_top)
      ((hint ν).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal ht]
  rfl

/-- The underlying probability measure of a binary convex combination of Radon probabilities is
the convex combination `MeasureTheory.ProbabilityMeasure.convexComb` of the underlying probability
measures. -/
theorem toProbabilityMeasure_convexCombPair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (μ ν : RadonProbability X) :
    (convexCombPair s t hs ht hst μ ν).toProbabilityMeasure =
      ProbabilityMeasure.convexComb (a := ENNReal.ofReal s) (b := ENNReal.ofReal t)
        (by rw [← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]) μ.toProbabilityMeasure
        ν.toProbabilityMeasure :=
  Subtype.ext <| by simp [toMeasure_convexCombPair]

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]

/-- Pushforward along a continuous map is affine: it commutes with convex combinations. -/
theorem isAffineMap_map (f : C(X, Y)) : IsAffineMap ℝ (map f) where
  map_sConvexComb w := ext_of_integral_eq_on_continuousMap fun h ↦ by
    refine (integral_map f _ h).trans ((integral_sConvexComb w (h.comp f)).trans ?_)
    rw [integral_sConvexComb, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
    exact Finsupp.sum_congr fun μ _ ↦ by rw [integral_map]; rfl

/-- **Convexity of invariant probabilities.** The Radon probabilities invariant under a
continuous map form a convex set. -/
theorem isConvexSet_setOf_map_eq (f : C(X, X)) :
    IsConvexSet ℝ {μ : RadonProbability X | map f μ = μ} := .of_sConvexComb_mem fun w hw ↦ by
  -- `map f` fixes every point of the support of `w`, so it fixes the weights `w`.
  have hfw : w.map (map f) = w := StdSimplex.ext <| by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_congr (f := map f) (g := id) rfl
      fun μ hμ ↦ hw hμ, Finsupp.mapDomain_id]
  rw [mem_ofPred_eq, (isAffineMap_map f).map_sConvexComb, hfw]

/-- **Convexity of invariant probabilities of an action.** The Radon probabilities invariant under
every map `m • ·` of an action by continuous maps form a convex set. -/
theorem isConvexSet_setOf_forall_map_smul_eq (M : Type*) [SMul M X] [ContinuousConstSMul M X] :
    IsConvexSet ℝ {μ : RadonProbability X |
      ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ} := by
  simp only [ofPred_forall]
  exact .iInter fun m ↦ isConvexSet_setOf_map_eq _

/-! ### Barycenters -/

variable [MeasurableSpace (RadonProbability X)] [OpensMeasurableSpace (RadonProbability X)]

/-- The integral of a fixed continuous function is integrable in the Radon probability, for any
finite measure on `RadonProbability X`. -/
theorem integrable_integral (P : Measure (RadonProbability X)) [IsFiniteMeasure P]
    (h : C(X, ℝ)) : Integrable (fun μ : RadonProbability X ↦ ∫ x, h x ∂μ.toMeasure) P :=
  (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_integral h⟩).integrable P

/-- The averaged integral functional `h ↦ ∫ (∫ h dμ) dP(μ)` of a finite measure `P` on
`RadonProbability X`. -/
private def barycenterFunctional (P : Measure (RadonProbability X)) [IsFiniteMeasure P] :
    C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun h := ∫ μ, ∫ x, h x ∂μ.toMeasure ∂P
  -- The inner integral `∫ h dμ` is `μ.integralLinearMap h`, hence linear in `h`.
  map_add' h g := by
    simp_rw [← integralLinearMap_apply, map_add, integralLinearMap_apply]
    exact integral_add (integrable_integral P h) (integrable_integral P g)
  map_smul' c h := by
    simp_rw [← integralLinearMap_apply, map_smul, integralLinearMap_apply, smul_eq_mul,
      RingHom.id_apply]
    exact integral_const_mul c _

/-- The barycenter of a probability measure `P` on `RadonProbability X`: the Radon probability
integrating each continuous `h` to `∫ (∫ h dμ) dP(μ)`. -/
def barycenter (P : Measure (RadonProbability X)) [IsProbabilityMeasure P] :
    RadonProbability X :=
  ofFunctional (barycenterFunctional P)
    (by simp [barycenterFunctional])
    fun h hh ↦ integral_nonneg fun μ ↦ integralLinearMap_apply μ h ▸ μ.integralLinearMap_nonneg hh

/-- Integrating against a barycenter averages the integrals. -/
@[simp]
theorem integral_barycenter (P : Measure (RadonProbability X)) [IsProbabilityMeasure P]
    (h : C(X, ℝ)) :
    ∫ x, h x ∂(barycenter P).toMeasure = ∫ μ, ∫ x, h x ∂μ.toMeasure ∂P := by
  simp [barycenter, barycenterFunctional]

/-- The barycenter of the Dirac mass at `μ` is `μ`. -/
@[simp]
theorem barycenter_dirac (μ : RadonProbability X) : barycenter (Measure.dirac μ) = μ :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    rw [integral_barycenter, integral_dirac' _ _ (continuous_integral h).stronglyMeasurable]

/-- Pushforward along a continuous map commutes with barycenters: the pushforward of the barycenter
of `P` is the barycenter of the pushforward of `P` along `map f`. -/
theorem map_barycenter [MeasurableSpace (RadonProbability Y)] [BorelSpace (RadonProbability Y)]
    (f : C(X, Y)) (P : Measure (RadonProbability X)) [IsProbabilityMeasure P] :
    map f (barycenter P) = barycenter (P.map (map f)) :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    refine (integral_map f _ h).trans ((integral_barycenter P (h.comp f)).trans ?_)
    rw [integral_barycenter, MeasureTheory.integral_map (continuous_map f).aemeasurable
      (continuous_integral h).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun μ ↦ (integral_map f μ h).symm)

/-- **Barycenters of invariant probabilities.** If `P`-almost every Radon probability is
invariant under the continuous map `f`, so is the barycenter of `P`. -/
theorem map_barycenter_eq (f : C(X, X)) (P : Measure (RadonProbability X))
    [IsProbabilityMeasure P] (hP : ∀ᵐ μ ∂P, map f μ = μ) :
    map f (barycenter P) = barycenter P :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    refine (integral_map f _ h).trans ((integral_barycenter P (h.comp f)).trans ?_)
    rw [integral_barycenter]
    exact integral_congr_ae (hP.mono fun μ hμ ↦ (integral_map f μ h).symm.trans (by rw [hμ]))

/-- **Barycenters of invariant probabilities of an action.** If `P` is concentrated on the Radon
probabilities invariant under every map `m • ·` of an action by continuous maps, so is its
barycenter. -/
theorem barycenter_mem_setOf_forall_map_smul_eq (M : Type*) [SMul M X]
    [ContinuousConstSMul M X] (P : Measure (RadonProbability X)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ μ ∂P, ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ) :
    barycenter P ∈
      {μ : RadonProbability X | ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ} :=
  fun m ↦ map_barycenter_eq _ P (hP.mono fun _ hμ ↦ hμ m)

end RadonProbability

end TauCeti
