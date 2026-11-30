/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.RadonProbability

/-!
# Convex combinations and barycenters of Radon probabilities

On a compact Hausdorff space `X`, Radon probabilities are the normalized positive functionals on
`C(X, ℝ)` (`TauCeti.RadonProbability.equivFunctional`), so averages of Radon probabilities are
defined through averages of their functionals.

`TauCeti.RadonProbability.convexComb t μ ν` is the Radon probability integrating each continuous
`h` to `t ∫ h dμ + (1 - t) ∫ h dν`. For a probability measure `P` on `RadonProbability X`, the
barycenter `TauCeti.RadonProbability.barycenter P` integrates each continuous `h` to
`∫ (∫ h dμ) dP(μ)`; the inner integral is a continuous function of `μ`
(`TauCeti.RadonProbability.continuous_integral`), hence bounded and integrable. The barycenter of
the Dirac mass at `μ` is `μ`.

Pushforward along a continuous map commutes with convex combinations, so the Radon probabilities
invariant under a continuous map, or under every map `m • ·` of an action, form a convex set; they
are also closed under barycenters of probability measures concentrated on them. With
`TauCeti.RadonProbability.isCompact_setOf_forall_map_smul_eq` they form a compact convex set.

## Main definitions

* `TauCeti.RadonProbability.convexComb`: the convex combination `t μ + (1 - t) ν`.
* `TauCeti.RadonProbability.barycenter`: the barycenter of a probability measure on
  `RadonProbability X`.

## Main results

* `TauCeti.RadonProbability.integral_convexComb`, `TauCeti.RadonProbability.integral_barycenter`.
* `TauCeti.RadonProbability.map_convexComb`, `TauCeti.RadonProbability.map_barycenter_eq`.
* `TauCeti.RadonProbability.barycenter_dirac`.
* `TauCeti.RadonProbability.convexComb_mem_setOf_forall_map_smul_eq`,
  `TauCeti.RadonProbability.barycenter_mem_setOf_forall_map_smul_eq`: invariant Radon
  probabilities of an action are closed under convex combinations and barycenters.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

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

/-- The convex combination `t μ + (1 - t) ν` of two Radon probabilities, defined through the
functional `h ↦ t ∫ h dμ + (1 - t) ∫ h dν`. -/
def convexComb (t : I) (μ ν : RadonProbability X) : RadonProbability X :=
  ofFunctional ((t : ℝ) • μ.integralLinearMap + (1 - (t : ℝ)) • ν.integralLinearMap)
    (by simp)
    fun h hh ↦ add_nonneg (mul_nonneg t.property.1 (μ.integralLinearMap_nonneg hh))
      (mul_nonneg (sub_nonneg.2 t.property.2) (ν.integralLinearMap_nonneg hh))

/-- Integrating against a convex combination. -/
@[simp]
theorem integral_convexComb (t : I) (μ ν : RadonProbability X) (h : C(X, ℝ)) :
    ∫ x, h x ∂(convexComb t μ ν).toMeasure =
      t * ∫ x, h x ∂μ.toMeasure + (1 - t) * ∫ x, h x ∂ν.toMeasure := by
  simp [convexComb]

/-- The convex combination with weight `1` is the first probability. -/
@[simp]
theorem convexComb_one (μ ν : RadonProbability X) : convexComb 1 μ ν = μ :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by simp

/-- The convex combination with weight `0` is the second probability. -/
@[simp]
theorem convexComb_zero (μ ν : RadonProbability X) : convexComb 0 μ ν = ν :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by simp

/-- A convex combination of a probability with itself is that probability. -/
@[simp]
theorem convexComb_self (t : I) (μ : RadonProbability X) : convexComb t μ μ = μ :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by simp; ring

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y]

/-- Pushforward along a continuous map commutes with convex combinations. -/
theorem map_convexComb (f : C(X, Y)) (t : I) (μ ν : RadonProbability X) :
    map f (convexComb t μ ν) = convexComb t (map f μ) (map f ν) :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    simp only [integral_map, integral_convexComb]
    exact integral_convexComb t μ ν (h.comp f)

/-- **Convexity of invariant probabilities.** A convex combination of Radon probabilities
invariant under a continuous map is invariant. -/
theorem map_convexComb_eq {f : C(X, X)} {μ ν : RadonProbability X} (hμ : map f μ = μ)
    (hν : map f ν = ν) (t : I) : map f (convexComb t μ ν) = convexComb t μ ν := by
  rw [map_convexComb, hμ, hν]

/-- **Convexity of invariant probabilities of an action.** The Radon probabilities invariant under
every map `m • ·` of an action by continuous maps are closed under convex combinations. -/
theorem convexComb_mem_setOf_forall_map_smul_eq (M : Type*) [SMul M X] [ContinuousConstSMul M X]
    {μ ν : RadonProbability X}
    (hμ : μ ∈ {μ : RadonProbability X | ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ})
    (hν : ν ∈ {μ : RadonProbability X | ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ})
    (t : I) :
    convexComb t μ ν ∈
      {μ : RadonProbability X | ∀ m : M, map ⟨(m • ·), continuous_const_smul m⟩ μ = μ} :=
  fun m ↦ map_convexComb_eq (hμ m) (hν m) t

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
  map_add' h g := by
    simp only [← integralLinearMap_apply, map_add]
    simp only [integralLinearMap_apply]
    exact integral_add (integrable_integral P h) (integrable_integral P g)
  map_smul' c h := by
    simp only [← integralLinearMap_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    simp only [integralLinearMap_apply]
    exact integral_const_mul c _

/-- The barycenter of a probability measure `P` on `RadonProbability X`: the Radon probability
integrating each continuous `h` to `∫ (∫ h dμ) dP(μ)`. -/
def barycenter (P : Measure (RadonProbability X)) [IsProbabilityMeasure P] :
    RadonProbability X :=
  ofFunctional (barycenterFunctional P)
    (by simp [barycenterFunctional])
    fun h hh ↦ integral_nonneg fun μ ↦ by
      change (0 : ℝ) ≤ _
      simpa only [integralLinearMap_apply] using μ.integralLinearMap_nonneg hh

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

/-- **Barycenters of invariant probabilities.** If `P`-almost every Radon probability is
invariant under the continuous map `f`, so is the barycenter of `P`. -/
theorem map_barycenter_eq (f : C(X, X)) (P : Measure (RadonProbability X))
    [IsProbabilityMeasure P] (hP : ∀ᵐ μ ∂P, map f μ = μ) :
    map f (barycenter P) = barycenter P :=
  ext_of_integral_eq_on_continuousMap fun h ↦ by
    have hcomp := integral_barycenter P (h.comp f)
    simp only [ContinuousMap.comp_apply] at hcomp
    rw [integral_map, hcomp, integral_barycenter]
    refine integral_congr_ae (hP.mono fun μ hμ ↦ ?_)
    simp only
    rw [← hμ, integral_map, hμ]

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
