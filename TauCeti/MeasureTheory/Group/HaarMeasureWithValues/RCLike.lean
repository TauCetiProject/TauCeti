/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Real
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport.Involution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.OpenSubgroup.Compact
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals against scalar-valued Haar measures as Bochner integrals

Let `m` be a left-invariant measure on a topological group `G` that is finite on compact sets, and
let `𝕜` be `ℝ` or `ℂ`. The volumes `K ↦ m.real K` of the compact open sets form a `𝕜`-valued Haar
measure `TauCeti.HaarMeasureWithValues.ofMeasureRCLike 𝕜 m`. Integration against it, defined by
finite sums, is the Bochner integral against `m`, and hence convolution of locally constant
functions with compact support is given by the usual integral.

## Main definitions

* `TauCeti.HaarMeasureWithValues.ofMeasureRCLike 𝕜 m`: the `𝕜`-valued Haar measure `K ↦ m.real K`.

## Main results

* `TauCeti.HaarMeasureWithValues.ofMeasureRCLike_real`: for `𝕜 = ℝ` it is
  `TauCeti.HaarMeasureWithValues.ofMeasure m`, so the results below apply to `ofMeasure m`.
* `TauCeti.HaarMeasureWithValues.integral_ofMeasureRCLike`: its integral is the Bochner integral.
* `TauCeti.HaarMeasureWithValues.convolution_ofMeasureRCLike_apply`:
  `(f₁ ⋆ f₂)(x) = ∫ f₁(y) f₂(y⁻¹x) dm(y)`.
* `TauCeti.HaarMeasureWithValues.convolution_ofMeasureRCLike_self_involution_apply_one`:
  `(f ⋆ f^*)(1) = ∫ ‖f‖² dm`.
* `TauCeti.HaarMeasureWithValues.convolution_ofMeasureRCLike_self_involution_apply_one_eq_zero_iff`:
  `(f ⋆ f^*)(1) = 0` only for `f = 0`, if `m` is positive on nonempty open sets.
* `TauCeti.HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply`: for a Haar measure `m` the volume
  of a compact open subgroup is a unit.
-/

public section

open LocallyConstant MeasureTheory TopologicalSpace

namespace TauCeti.HaarMeasureWithValues

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

section Invariant

variable (m : Measure G) [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m]

/-- The `𝕜`-valued Haar measure `K ↦ m.real K` on the compact open subsets of `G` defined by a
left-invariant measure `m` that is finite on compact sets. -/
noncomputable def ofMeasureRCLike : HaarMeasureWithValues 𝕜 G :=
  (ofMeasure m).map (algebraMap ℝ 𝕜 : ℝ →+ 𝕜)

/-- `ofMeasureRCLike 𝕜 m` is the image of the `ℝ`-valued Haar measure `ofMeasure m` in `𝕜`. -/
theorem ofMeasureRCLike_eq_map :
    ofMeasureRCLike 𝕜 m = (ofMeasure m).map (algebraMap ℝ 𝕜 : ℝ →+ 𝕜) :=
  (rfl)

@[simp]
theorem ofMeasureRCLike_apply (K : CompactOpens G) : ofMeasureRCLike 𝕜 m K = (m.real K : 𝕜) := by
  simp [ofMeasureRCLike_eq_map]

variable {𝕜 m} in
/-- A compact open set whose volume in `𝕜` is a unit has nonzero measure. -/
theorem measure_ne_zero_of_isUnit_ofMeasureRCLike {K : CompactOpens G}
    (h : IsUnit (ofMeasureRCLike 𝕜 m K)) : m K ≠ 0 :=
  fun h0 ↦ h.ne_zero (by simp [measureReal_def, h0])

/-- For `𝕜 = ℝ`, `ofMeasureRCLike ℝ m` is the Haar measure `ofMeasure m`. -/
theorem ofMeasureRCLike_real : ofMeasureRCLike ℝ m = ofMeasure m :=
  ext fun K ↦ by simp

/-- The volumes of `ofMeasureRCLike 𝕜 m` are real, hence fixed by conjugation. -/
theorem map_conj_ofMeasureRCLike :
    (ofMeasureRCLike 𝕜 m).map (starRingEnd 𝕜 : 𝕜 →+ 𝕜) = ofMeasureRCLike 𝕜 m :=
  ext fun K ↦ by simp

/-- **Integration against `ofMeasureRCLike 𝕜 m` is the Bochner integral against `m`**, for
functions with values in a Banach space over `𝕜`. -/
theorem integral_ofMeasureRCLike [T2Space G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (f : compactlySupported 𝕜 G E) :
    (ofMeasureRCLike 𝕜 m).integral f = ∫ x, (f : LocallyConstant G E) x ∂m := by
  let L : compactlySupported 𝕜 G E →ₗ[𝕜] E :=
    { toFun f := ∫ x, (f : LocallyConstant G E) x ∂m
      map_add' f g :=
        integral_add (compactlySupported.integrable m f) (compactlySupported.integrable m g)
      map_smul' c f := integral_smul c _ }
  have hL (f) : L f = ∫ x, (f : LocallyConstant G E) x ∂m := rfl
  rw [← hL]
  refine (LinearMap.congr_fun (CompactOpensAddContent.eq_integral_of_apply_compactOpenIndicator
    _ L fun K c ↦ ?_) f).symm
  rw [hL]
  simp only [coe_compactOpenIndicator]
  rw [integral_indicator_const c K.isOpen.measurableSet, ofMeasureRCLike_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Convolution against `ofMeasureRCLike 𝕜 m` is the usual convolution
`(f₁ ⋆ f₂)(x) = ∫ f₁(y) f₂(y⁻¹x) dm(y)`. -/
theorem convolution_ofMeasureRCLike_apply [T2Space G] (f₁ f₂ : compactlySupported 𝕜 G 𝕜) (x : G) :
    ((ofMeasureRCLike 𝕜 m).convolution f₁ f₂ : LocallyConstant G 𝕜) x =
      ∫ y, (f₁ : LocallyConstant G 𝕜) y * (f₂ : LocallyConstant G 𝕜) (y⁻¹ * x) ∂m := by
  rw [convolution_apply, integral_ofMeasureRCLike]
  simp

/-- The value of `f ⋆ f^*` at the identity is `∫ ‖f‖² dm`, where `f^* x = conj (f x⁻¹)`. -/
theorem convolution_ofMeasureRCLike_self_involution_apply_one [T2Space G]
    (f : compactlySupported 𝕜 G 𝕜) :
    ((ofMeasureRCLike 𝕜 m).convolution f (compactlySupported.involution 𝕜 G f) :
      LocallyConstant G 𝕜) 1 = (∫ x, ‖(f : LocallyConstant G 𝕜) x‖ ^ 2 ∂m : ℝ) := by
  rw [convolution_ofMeasureRCLike_apply, ← integral_ofReal]
  simp [RCLike.mul_conj]

/-- For a measure that is positive on nonempty open sets, `f ⋆ f^*` vanishes at the identity only if
`f = 0`. -/
theorem convolution_ofMeasureRCLike_self_involution_apply_one_eq_zero_iff [T2Space G]
    [m.IsOpenPosMeasure] (f : compactlySupported 𝕜 G 𝕜) :
    ((ofMeasureRCLike 𝕜 m).convolution f (compactlySupported.involution 𝕜 G f) :
      LocallyConstant G 𝕜) 1 = 0 ↔ f = 0 := by
  have hc := (f : LocallyConstant G 𝕜).continuous
  have hi := (hc.memLp_of_hasCompactSupport (μ := m) (p := 2)
    (mem_compactlySupported.1 f.property)).integrable_norm_pow two_ne_zero
  rw [convolution_ofMeasureRCLike_self_involution_apply_one, RCLike.ofReal_eq_zero,
    hc.integral_norm_sq_eq_zero_iff hi]
  simp

end Invariant

/-- For a Haar measure, the volume of a compact open subgroup is a unit. -/
theorem isUnit_ofMeasureRCLike_apply (m : Measure G) [m.IsHaarMeasure] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) : IsUnit (ofMeasureRCLike 𝕜 m (U.toCompactOpens hU)) := by
  simpa [isUnit_iff_ne_zero] using U.measureReal_ne_zero hU m

end TauCeti.HaarMeasureWithValues
