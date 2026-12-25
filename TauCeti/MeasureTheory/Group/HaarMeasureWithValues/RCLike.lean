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
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.OpenSubgroup.Compact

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
* `LocallyConstant.compactlySupported.integrable_mul_inv_mul`: this integrand is integrable.
* `LocallyConstant.compactlySupported.integrable`: a locally constant function with compact support
  is integrable for every measure that is finite on compact sets.
* `TauCeti.HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply`: for a Haar measure `m` the volume
  of a compact open subgroup is a unit.
-/

public section

open LocallyConstant MeasureTheory TopologicalSpace

/-- A locally constant function with compact support and values in a normed group is integrable for
every measure that is finite on compact sets. -/
theorem LocallyConstant.compactlySupported.integrable {R X E : Type*} [Semiring R]
    [NormedAddCommGroup E] [Module R E] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f : compactlySupported R X E) : Integrable (f : LocallyConstant X E) m :=
  (f : LocallyConstant X E).continuous.integrable_of_hasCompactSupport
    (mem_compactlySupported.1 f.property)

/-- The convolution integrand `y ↦ f₁ y * f₂ (y⁻¹ * x)` of two locally constant functions with
compact support is integrable for every measure that is finite on compact sets. -/
theorem LocallyConstant.compactlySupported.integrable_mul_inv_mul {𝕜 G : Type*} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [IsFiniteMeasureOnCompacts m] (f₁ f₂ : compactlySupported 𝕜 G 𝕜) (x : G) :
    Integrable (fun y ↦ (f₁ : LocallyConstant G 𝕜) y * (f₂ : LocallyConstant G 𝕜) (y⁻¹ * x)) m :=
  ((f₁ : LocallyConstant G 𝕜).continuous.mul ((f₂ : LocallyConstant G 𝕜).continuous.comp
    (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
      (mem_compactlySupported.1 f₁.property).mul_right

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

/-- For `𝕜 = ℝ`, `ofMeasureRCLike ℝ m` is the Haar measure `ofMeasure m`. -/
theorem ofMeasureRCLike_real : ofMeasureRCLike ℝ m = ofMeasure m :=
  ext fun K ↦ by simp

/-- The volumes of `ofMeasureRCLike 𝕜 m` are real, hence fixed by conjugation. -/
theorem map_conj_ofMeasureRCLike :
    (ofMeasureRCLike 𝕜 m).map (starRingEnd 𝕜 : 𝕜 →+ 𝕜) = ofMeasureRCLike 𝕜 m :=
  ext fun K ↦ by simp

/-- **Integration against `ofMeasureRCLike 𝕜 m` is the Bochner integral against `m`.** -/
theorem integral_ofMeasureRCLike [T2Space G] (f : compactlySupported 𝕜 G 𝕜) :
    (ofMeasureRCLike 𝕜 m).integral f = ∫ x, (f : LocallyConstant G 𝕜) x ∂m := by
  let L : compactlySupported 𝕜 G 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun f := ∫ x, (f : LocallyConstant G 𝕜) x ∂m
      map_add' f g :=
        integral_add (compactlySupported.integrable m f) (compactlySupported.integrable m g)
      map_smul' c f := integral_const_mul c _ }
  have hL (f) : L f = ∫ x, (f : LocallyConstant G 𝕜) x ∂m := rfl
  rw [← hL]
  refine (LinearMap.congr_fun (CompactOpensAddContent.eq_integral_of_apply_compactOpenIndicator
    _ L fun K c ↦ ?_) f).symm
  rw [hL]
  simp only [coe_compactOpenIndicator]
  rw [integral_indicator_const c K.isOpen.measurableSet, ofMeasureRCLike_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul]

/-- Convolution against `ofMeasureRCLike 𝕜 m` is the usual convolution
`(f₁ ⋆ f₂)(x) = ∫ f₁(y) f₂(y⁻¹x) dm(y)`. -/
theorem convolution_ofMeasureRCLike_apply [T2Space G] (f₁ f₂ : compactlySupported 𝕜 G 𝕜) (x : G) :
    ((ofMeasureRCLike 𝕜 m).convolution f₁ f₂ : LocallyConstant G 𝕜) x =
      ∫ y, (f₁ : LocallyConstant G 𝕜) y * (f₂ : LocallyConstant G 𝕜) (y⁻¹ * x) ∂m := by
  rw [convolution_apply, integral_ofMeasureRCLike]
  simp

end Invariant

/-- For a Haar measure, the volume of a compact open subgroup is a unit. -/
theorem isUnit_ofMeasureRCLike_apply (m : Measure G) [m.IsHaarMeasure] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) : IsUnit (ofMeasureRCLike 𝕜 m (U.toCompactOpens hU)) := by
  simpa [isUnit_iff_ne_zero] using U.measureReal_ne_zero hU m

end TauCeti.HaarMeasureWithValues
