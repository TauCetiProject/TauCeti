/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.RepresentationTheory.Continuous.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Equivariance of averages along a continuous representation

Left invariance of a measure makes averaging along a representation equivariant: for a
continuous representation `σ` of a group `G` on a real or complex normed space `F` and any map `c`
from a `G`-space to `F`, the average `y ↦ ∫ g, σ g (c (g⁻¹ • y)) ∂μ` intertwines the action with
`σ` whenever `μ` is left-invariant. Neither compactness of `G` nor integrability of the integrand is
needed. With normalized Haar measure on a compact group this is the Bochner average that
linearizes a compact group action at a fixed point. For a constant map `c` this says that the
average `∫ g, π g v ∂μ` of any orbit is a fixed vector.

## Main results

* `ContRepresentation.integral_apply_inv_smul_smul`: equivariance of the integral average
  `y ↦ ∫ g, σ g (c (g⁻¹ • y)) ∂μ`.
* `ContRepresentation.integral_apply_mem_invariants`: the Bochner average of an orbit is fixed.
* `ContRepresentation.pettisIntegral_apply_mem_invariants`: the Pettis average of a monoid orbit
  is fixed under a left invariant measure.
-/

public section

open MeasureTheory TauCeti

namespace ContRepresentation

/-- **Equivariance of the integral Bochner average.** For a left-invariant measure `μ` on `G`, a
continuous representation `σ` and any map `c : X → F` from a `G`-space, the average
`y ↦ ∫ g, σ g (c (g⁻¹ • y)) ∂μ` intertwines the action on `X` with `σ`. -/
theorem integral_apply_inv_smul_smul {𝕜 G X F : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] [MulAction G X]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] (σ : ContRepresentation 𝕜 G F)
    (c : X → F) (h : G) (y : X) :
    ∫ g, σ g (c (g⁻¹ • h • y)) ∂μ = σ h (∫ g, σ g (c (g⁻¹ • y)) ∂μ) := by
  let L : F ≃L[𝕜] F := ContinuousLinearEquiv.ofContinuousLinearMap (σ h) (σ h⁻¹) (comp_inv_self σ h)
    (by simpa using comp_inv_self σ h⁻¹)
  calc ∫ g, σ g (c (g⁻¹ • h • y)) ∂μ = ∫ g, σ (h * g) (c ((h * g)⁻¹ • h • y)) ∂μ :=
        (integral_mul_left_eq_self (fun g ↦ σ g (c (g⁻¹ • h • y))) h).symm
    _ = ∫ g, L (σ g (c (g⁻¹ • y))) ∂μ := by
        congr 1
        ext g
        simp [L, mul_inv_rev, mul_smul, map_mul]
    _ = σ h (∫ g, σ g (c (g⁻¹ • y)) ∂μ) := L.integral_comp_comm _

/-- **The average of an orbit is fixed.** For a left-invariant measure `μ` on `G` and a continuous
representation `π`, the integral `∫ g, π g v ∂μ` of the orbit of any vector `v` is a fixed vector.
Neither integrability of the orbit nor completeness of `V` is needed. -/
theorem integral_apply_mem_invariants {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [NormedSpace ℝ V] (π : ContRepresentation 𝕜 G V) (v : V) :
    ∫ g, π g v ∂μ ∈ π.invariants :=
  fun h ↦ (integral_apply_inv_smul_smul (X := G) μ π (fun _ ↦ v) h 1).symm

/-- The Pettis average of an orbit for a left invariant measure is fixed. As for the
Bochner average, this includes the zero value assigned to a nonintegrable orbit. -/
theorem pettisIntegral_apply_mem_invariants {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G]
    [MeasurableSpace G] [MeasurableConstSMul G G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (μ : Measure G) [μ.IsMulLeftInvariant] (ξ : V) :
    pettisIntegral 𝕜 μ (fun g ↦ π g ξ) ∈ π.invariants := by
  by_cases h : PettisIntegrable 𝕜 (fun g ↦ π g ξ) μ
  · intro g
    refine (h.pettisIntegral_eq_iff.2 fun f ↦ ?_).symm
    refine (h.strongDual_apply_pettisIntegral (f.comp (π g))).trans ?_
    have hm : Measurable (fun k : G ↦ g * k) := by
      simpa only [smul_eq_mul] using measurable_const_smul (α := G) g
    have he := integral_map (μ := μ) hm.aemeasurable (f := fun k ↦ f (π k ξ))
      (by rw [map_mul_left_eq_self]
          exact (h.weaklyIntegrable.integrable_apply f).aestronglyMeasurable)
    rw [map_mul_left_eq_self] at he
    simpa only [ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp] using he.symm
  · rw [pettisIntegral_undef h]
    exact Submodule.zero_mem _

end ContRepresentation
