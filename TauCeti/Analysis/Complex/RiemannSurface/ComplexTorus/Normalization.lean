/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Basis
import TauCeti.Geometry.Manifold.Algebra.Quotient.Dilation
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Complex torus normalization for a chosen lattice basis

Suppose an integer basis of a discrete rank-two lattice in `ℂ` has periods `u`, `v` with ratio
`τ = v / u` in the upper half-plane. Division by `u` induces a biholomorphism of the quotient tori.
It carries the loops along `u` and `v` to the loops along `1` and `τ`, respectively.

## Main declarations

* `Module.Basis.div_eq_torusPeriod` identifies the scaled periods with the marked periods.
* `Module.Basis.complexTorusNormalization` gives the induced biholomorphism with covering equation
  `Module.Basis.complexTorusNormalization_mk` and loop equation
  `Module.Basis.complexTorusNormalization_periodLoop_apply`.

## References

* [Affine descent][affine-descent] from shuxuezhuyi/lean-low-dimensional-topology
  ([Apache 2.0 license][reference-license]).

[affine-descent]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineDescent.lean#L23-L42
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

open unitInterval
open scoped ContDiff Manifold Pointwise UpperHalfPlane

namespace Module.Basis

variable {Λ : Submodule ℤ ℂ} (b : Basis (Fin 2) ℤ Λ)
  (h : 0 < ((b 1 : ℂ) / (b 0 : ℂ)).im)

/-- Dividing each given period by the first gives the corresponding standard period, in order. -/
theorem div_eq_torusPeriod (i : Fin 2) :
    (b i : ℂ) / (b 0 : ℂ) = ((b.upperHalfPlaneRatio h).torusPeriod i : ℂ) := by
  rw [UpperHalfPlane.coe_torusPeriod]
  fin_cases i
  · exact div_self (b.linearIndependent_coe_basis.ne_zero 0)
  · exact (b.coe_upperHalfPlaneRatio h).symm

variable [DiscreteTopology Λ]

/-- Division by the first basis period induces a biholomorphism to the torus of the ratio. -/
noncomputable def complexTorusNormalization :
    AddAction.orbitRel.Quotient Λ ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (b.upperHalfPlaneRatio h).ComplexTorus :=
  Λ.orbitRelQuotientDilation _ (n := ω)
    (Units.mk0 (b 0 : ℂ) (b.linearIndependent_coe_basis.ne_zero 0))⁻¹ (by
      simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
        using b.inv_smul_eq_periodPair_lattice h)

/-- On a covering representative the normalization divides by the first period. -/
@[simp]
theorem complexTorusNormalization_mk (z : ℂ) :
    b.complexTorusNormalization h (Quotient.mk (AddAction.orbitRel Λ ℂ) z) =
      Quotient.mk (AddAction.orbitRel (b.upperHalfPlaneRatio h).periodPair.lattice ℂ)
        (z / (b 0 : ℂ)) := by
  rw [complexTorusNormalization, Submodule.orbitRelQuotientDilation_mk]
  simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_inv_mul]

/-- The normalization takes each zero-based loop of the given basis to its corresponding
standard period loop, pointwise along the segment. -/
theorem complexTorusNormalization_periodLoop_apply (i : Fin 2) (t : I) :
    b.complexTorusNormalization h (Λ.toAddSubgroup.orbitRelQuotientPeriodLoop 0 (b i) t) =
      (b.upperHalfPlaneRatio h).periodPair.lattice.toAddSubgroup.orbitRelQuotientPeriodLoop 0
        ((b.upperHalfPlaneRatio h).torusPeriod i) t := by
  simp only [AddSubgroup.orbitRelQuotientPeriodLoop_zero_apply]
  -- A submodule and its additive subgroup give the same orbit relation.
  change b.complexTorusNormalization h
      (Quotient.mk (AddAction.orbitRel Λ ℂ) ((t : ℝ) • (b i : ℂ))) =
    Quotient.mk (AddAction.orbitRel (b.upperHalfPlaneRatio h).periodPair.lattice ℂ)
      ((t : ℝ) • ((b.upperHalfPlaneRatio h).torusPeriod i : ℂ))
  rw [b.complexTorusNormalization_mk, smul_div_assoc, b.div_eq_torusPeriod]

end Module.Basis
