/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Derivatives of operator fields along their orbits

Let `X` and `Y` be Banach spaces, let `I ⊆ ℝ` be order-connected and let `f : ℝ → X →L[𝕜] Y` be a
field of bounded operators whose orbits `t ↦ f t x` are primitives on `I` of integrable functions.
The derivative of the orbit of `x` is then a bounded linear function of `x` with values in
`L¹(I; Y)`. It need not be given by a field of bounded operators `X →L[𝕜] Y`: on `X = L¹(I; Y)`,
the orbit of `x` under the operators `f t x = ∫ s in I ∩ Iio t, x s` has derivative `x`, and
evaluation of `x` at a point is not a bounded operator.

## Main results

* `Set.OrdConnected.existsUnique_continuousLinearMap_intervalIntegral_eq_sub`: if every increment
  `f t x - f u x` with `u, t ∈ I` is the integral over `u..t` of an integrable function depending
  only on `x`, then there is exactly one bounded operator `D : X → L¹(I; Y)` with
  `∫ s in u..t, D x s = f t x - f u x`.
* `Set.OrdConnected.exists_continuousLinearMap_eq_add_setIntegral`: if every orbit is on `I` a
  constant plus the primitive of an integrable function from the left end of `I`, then
  `f t x = L x + ∫ s in I ∩ Iio t, D x s` on `I` for bounded operators `L : X → Y` and
  `D : X → L¹(I; Y)`.

The operator `D` comes from the closed graph theorem, since an element of `L¹(I; Y)` is determined
by its integrals between the points of `I`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of Proposition 8.5.7, p. 221.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace TauCeti

attribute [local instance] ContinuousConstSMul.smulCommClass_real
attribute [local instance 100] SMulCommClass.symm

/-- The integral between two points of an order-connected set `I` does not change when the measure
is restricted to `I`. -/
private theorem intervalIntegral_restrict_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : I.OrdConnected) {u t : ℝ} (hu : u ∈ I) (ht : t ∈ I)
    {g : ℝ → E} : ∫ s in u..t, g s ∂volume.restrict I = ∫ s in u..t, g s := by
  rw [intervalIntegral, intervalIntegral,
    Measure.restrict_restrict_of_subset fun s hs ↦ hI.out hu ht (Ioc_subset_Icc_self hs),
    Measure.restrict_restrict_of_subset fun s hs ↦ hI.out ht hu (Ioc_subset_Icc_self hs)]

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {I : Set ℝ} {f : ℝ → X →L[𝕜] Y}

/-- **The derivative of a field of operators with integrable derivatives along orbits.** Let `X` and
`Y` be Banach spaces, `I ⊆ ℝ` order-connected and `f : ℝ → X →L[𝕜] Y`. If for every `x` the
increments of the orbit `t ↦ f t x` between points of `I` are the interval integrals of some
integrable function on `I`, then these functions are the values of a unique bounded operator
`D : X → L¹(I; Y)`. No continuity of `f` in the operator norm is assumed. -/
theorem _root_.Set.OrdConnected.existsUnique_continuousLinearMap_intervalIntegral_eq_sub
    (hI : I.OrdConnected)
    (h : ∀ x, ∃ g : ℝ → Y, IntegrableOn g I ∧
      ∀ u ∈ I, ∀ t ∈ I, ∫ s in u..t, g s = f t x - f u x) :
    ∃! D : X →L[𝕜] Lp Y 1 (volume.restrict I),
      ∀ x, ∀ u ∈ I, ∀ t ∈ I, ∫ s in u..t, D x s = f t x - f u x := by
  -- Integration over the interval between two points of `I` is a bounded operator on `L¹(I)`.
  let J : I × I → Lp Y 1 (volume.restrict I) →L[𝕜] Y := fun p ↦
    L1.setIntegralCLM 𝕜 (Ioc (p.1 : ℝ) p.2) - L1.setIntegralCLM 𝕜 (Ioc (p.2 : ℝ) p.1)
  have hJ (u t : I) (φ : Lp Y 1 (volume.restrict I)) : J (u, t) φ = ∫ s in u..t, φ s := by
    rw [← intervalIntegral_restrict_of_mem hI u.property t.property, intervalIntegral]
    simp only [J, sub_apply, L1.setIntegralCLM_apply]
  have hint {g : ℝ → Y} (hg : IntegrableOn g I) (u : ℝ) (hu : u ∈ I) (t : ℝ) (ht : t ∈ I) :
      IntervalIntegrable g volume u t :=
    intervalIntegrable_iff.2 (hg.mono_set (hI.uIoc_subset hu ht))
  -- These integrals determine an element of `L¹(I)`.
  have hinj : Function.Injective (ContinuousLinearMap.pi J) := by
    refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    refine hI.ae_eq_zero_of_forall_intervalIntegral_eq_zero (hint (L1.integrable_coeFn φ))
      fun u hu t ht ↦ ?_
    rw [← hJ ⟨u, hu⟩ ⟨t, ht⟩]
    exact congrFun hφ _
  -- The closed graph theorem lifts the increments of the orbits through the integrals.
  obtain ⟨D, hD⟩ := ContinuousLinearMap.exists_comp_eq_of_range_le_range
    (ContinuousLinearMap.pi fun p : I × I ↦ f p.2 - f p.1) (ContinuousLinearMap.pi J) hinj <| by
      rintro _ ⟨x, rfl⟩
      obtain ⟨g, hg, hgf⟩ := h x
      refine ⟨hg.toL1 g, funext fun p ↦ ?_⟩
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, sub_apply]
      rw [hJ p.1 p.2, ← hgf _ p.1.property _ p.2.property]
      exact intervalIntegral.integral_congr_ae_restrict <|
        ae_restrict_of_ae_restrict_of_subset (hI.uIoc_subset p.1.property p.2.property)
          hg.coeFn_toL1
  have hD' (x : X) (u t : I) : J (u, t) (D x) = f t x - f u x :=
    congrFun (DFunLike.congr_fun hD x) (u, t)
  refine ⟨D, fun x u hu t ht ↦ (hJ ⟨u, hu⟩ ⟨t, ht⟩ _).symm.trans (hD' x _ _), fun D' h' ↦ ?_⟩
  refine ContinuousLinearMap.ext fun x ↦ hinj (funext fun p ↦ ?_)
  exact ((hJ p.1 p.2 _).trans (h' x _ p.1.property _ p.2.property)).trans (hD' x p.1 p.2).symm

/-- **Fields of operators whose orbits are primitives.** Let `X` and `Y` be Banach spaces, `I ⊆ ℝ`
order-connected and `f : ℝ → X →L[𝕜] Y`. If for every `x` the orbit `t ↦ f t x` is on `I` a constant
plus the primitive, from the left end of `I`, of an integrable function, then the constants and the
integrable functions can be chosen as `L x` and `D x` for bounded operators `L : X → Y` and
`D : X → L¹(I; Y)`. The set `I` may be unbounded and need not contain its end points. -/
theorem _root_.Set.OrdConnected.exists_continuousLinearMap_eq_add_setIntegral (hI : I.OrdConnected)
    (h : ∀ x, ∃ (y : Y) (g : ℝ → Y), IntegrableOn g I ∧
      ∀ t ∈ I, f t x = y + ∫ s in I ∩ Iio t, g s) :
    ∃ (L : X →L[𝕜] Y) (D : X →L[𝕜] Lp Y 1 (volume.restrict I)),
      ∀ x, ∀ t ∈ I, f t x = L x + ∫ s in I ∩ Iio t, D x s := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨0, 0, fun x t ht ↦ ht.elim⟩
  have hsub {g : ℝ → Y} (hg : IntegrableOn g I) {v t : ℝ} (hv : v ∈ I) (ht : t ∈ I) :
      ∫ s in v..t, g s = (∫ s in I ∩ Iio t, g s) - ∫ s in I ∩ Iio v, g s := by
    simp only [inter_comm I, ← Measure.restrict_restrict measurableSet_Iio]
    rw [intervalIntegral.integral_Iio_sub_Iio' hg.integrableOn hg.integrableOn,
      intervalIntegral_restrict_of_mem hI hv ht]
  obtain ⟨D, hD, -⟩ :=
    hI.existsUnique_continuousLinearMap_intervalIntegral_eq_sub (f := f) fun x ↦ by
      obtain ⟨y, g, hg, hfg⟩ := h x
      exact ⟨g, hg, fun v hv t ht ↦ by
        rw [hsub hg hv ht, hfg t ht, hfg v hv, add_sub_add_left_eq_sub]⟩
  refine ⟨f u - (L1.setIntegralCLM 𝕜 (Iio u)).comp D, D, fun x t ht ↦ ?_⟩
  have h1 := hD x u hu t ht
  rw [hsub (L1.integrable_coeFn (D x)) hu ht, eq_sub_iff_add_eq] at h1
  rw [sub_apply, ContinuousLinearMap.comp_apply, L1.setIntegralCLM_apply,
    Measure.restrict_restrict measurableSet_Iio, inter_comm (Iio u), ← h1]
  abel

end TauCeti
