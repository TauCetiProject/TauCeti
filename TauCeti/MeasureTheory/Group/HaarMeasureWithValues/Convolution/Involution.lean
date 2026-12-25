/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.CoefficientChange

/-!
# Inversion, the star involution and convolution

Let `G` be a Hausdorff topological group and `μ` a (left) Haar measure on `G` with values in a
commutative semiring `A`. Inversion `f ↦ (x ↦ f x⁻¹)` of locally constant functions with compact
support reverses convolution products. If `A` is a star ring and the volumes of `μ` are fixed by
the star operation, so does the involution `f ↦ f^*`, `f^*(x) = star (f x⁻¹)`. Both statements use
only left invariance, so they hold without a unimodularity hypothesis.

## Main definitions

* `LocallyConstant.compactlySupported.involution A G`: the conjugate-linear map `f ↦ f^*`.

## Main results

* `TauCeti.HaarMeasureWithValues.convolution_congrLeftₗ_inv`: `f₂^∨ ⋆ f₁^∨ = (f₁ ⋆ f₂)^∨`.
* `TauCeti.HaarMeasureWithValues.involution_convolution`: `(f₁ ⋆ f₂)^* = f₂^* ⋆ f₁^*`.
-/

public section

open LocallyConstant

namespace LocallyConstant.compactlySupported

variable (A G : Type*) [CommSemiring A] [StarRing A] [Group G] [TopologicalSpace G]
  [ContinuousInv G]

/-- The **involution** `f ↦ f^*`, `f^*(x) = star (f x⁻¹)`, of the locally constant functions with
compact support on a topological group, a conjugate-linear map. -/
noncomputable def involution : compactlySupported A G A →ₗ⋆[A] compactlySupported A G A :=
  (compactlySupported.map (starRingEnd A).toSemilinearMap).comp
    (compactlySupported.congrLeftₗ A A (Homeomorph.inv G)).toLinearMap

variable {A G}

/-- The involution is inversion followed by the star operation on the values. -/
theorem involution_eq_map_congrLeftₗ (f : compactlySupported A G A) :
    involution A G f = compactlySupported.map (starRingEnd A).toSemilinearMap
      (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f) :=
  (rfl)

@[simp]
theorem involution_apply (f : compactlySupported A G A) (x : G) :
    (involution A G f : LocallyConstant G A) x =
      starRingEnd A ((f : LocallyConstant G A) x⁻¹) := by
  simp [involution_eq_map_congrLeftₗ]

@[simp]
theorem involution_involution (f : compactlySupported A G A) :
    involution A G (involution A G f) = f :=
  compactlySupported.ext fun x ↦ by simp

end LocallyConstant.compactlySupported

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (μ : HaarMeasureWithValues A G)

/-- **Inversion reverses convolution products**: `f₂^∨ ⋆ f₁^∨ = (f₁ ⋆ f₂)^∨`, where
`f^∨(x) = f x⁻¹`. -/
theorem convolution_congrLeftₗ_inv (f₁ f₂ : compactlySupported A G A) :
    μ.convolution (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f₂)
        (compactlySupported.congrLeftₗ A A (Homeomorph.inv G) f₁) =
      compactlySupported.congrLeftₗ A A (Homeomorph.inv G) (μ.convolution f₁ f₂) := by
  ext x
  rw [convolution_apply, compactlySupported.congrLeftₗ_apply, Homeomorph.symm_inv,
    Homeomorph.coe_inv, convolution_apply,
    ← integral_compactlySupportedRep μ x (compactlySupported.sliceRight A A x⁻¹ _)]
  -- Substitute `y ↦ x⁻¹y` in the integral defining `(f₁ ⋆ f₂)(x⁻¹)`.
  congr 1
  ext y
  simp [mul_comm]

/-- **The involution reverses convolution products**: `(f₁ ⋆ f₂)^* = f₂^* ⋆ f₁^*` when the volumes
of the Haar measure are fixed by the star operation. -/
theorem involution_convolution [StarRing A] (hμ : μ.map (starRingEnd A : A →+ A) = μ)
    (f₁ f₂ : compactlySupported A G A) :
    compactlySupported.involution A G (μ.convolution f₁ f₂) =
      μ.convolution (compactlySupported.involution A G f₂)
        (compactlySupported.involution A G f₁) := by
  simp only [compactlySupported.involution_eq_map_congrLeftₗ]
  rw [← convolution_congrLeftₗ_inv, ← convolution_map_map, hμ]

end TauCeti.HaarMeasureWithValues
