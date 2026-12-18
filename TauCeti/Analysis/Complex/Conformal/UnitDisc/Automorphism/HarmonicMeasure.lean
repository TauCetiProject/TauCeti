/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Boundary
public import TauCeti.Analysis.Complex.Poisson.HarmonicMeasure
import TauCeti.Analysis.Bochner.Herglotz
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Naturality of disc harmonic measure

Every native holomorphic disc automorphism sends harmonic measure at an interior point to
harmonic measure at its image, using the existing action on `Circle`. Together with conjugation,
this gives the Poisson integral formula in both orientations, including both orders of
composition with conjugation. The change of variables is a measure identity, so the integral
formulas hold for arbitrary boundary data in a real normed space. In particular they apply to
every continuous complex-valued boundary function, keeping the same function on both sides.

The mathematical idea of testing naturality on powers of the boundary coordinate comes from
`harmonicMeasureAvg_naturality_pow` and `harmonicMeasureAvg_naturality` in
[DouadyEarle/Basic.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/DouadyEarle/Basic.lean).
The proofs here implement this idea independently with native Tau Ceti and Mathlib APIs; no
external code or declarations are copied. The native Poisson formula computes the moments of
actual measures, and native uniqueness for circle moments gives the result for all boundary data.

The public source chain is recorded in
[PROVENANCE_EXTENSION.md](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/PROVENANCE_EXTENSION.md)
and its linked DouadyEarle provenance. The source is distributed in Wu Xiaobin's
[Li-Zhong-QC-formalization archive](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)
with the notice `Copyright 2026 Wu Xiaobin`, under the Apache License, Version 2.0 (Apache-2.0).
Its complete text is available in the fixed
[archive license](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/blob/1c0d5473c020b66ed5106331a38a61536760b9b2/LICENSE).
No independent original Douady–Earle repository or revision is recorded there.
-/

public section

universe u

noncomputable section

open Complex MeasureTheory Metric TauCeti
open scoped ComplexConjugate

namespace Complex.UnitDisc

local instance : ContinuousConstSMul unitDiscAut Circle := ⟨unitDiscAut.continuous_smul_circle⟩

/-- The boundary action of a holomorphic disc automorphism transports harmonic measure to
harmonic measure at the image interior point. -/
@[simp] theorem map_smul_harmonicMeasure (z : UnitDisc) (e : unitDiscAut) :
    z.harmonicMeasure.map (fun ζ : Circle ↦ e • ζ) = (e • z).harmonicMeasure := by
  apply Measure.ext_of_forall_integral_circle_pow_eq
  intro n
  calc
    (∫ ζ : Circle, (ζ : ℂ) ^ n ∂z.harmonicMeasure.map (fun ζ : Circle ↦ e • ζ)) =
        ∫ ζ : Circle, ((e • ζ : Circle) : ℂ) ^ n ∂z.harmonicMeasure :=
      (measurableEmbedding_const_smul e).integral_map _
    _ = ((e • z : UnitDisc) : ℂ) ^ n := by
      obtain ⟨u, a, he⟩ := mem_unitDiscAut_iff.1 e.property
      simp only [unitDiscAut_smul_circle_eq_unitDiscStandardAutomorphismBoundary he,
        coe_unitDiscStandardAutomorphismBoundary,
        unitDiscAut_smul_eq_unitDiscStandardAutomorphismEquiv he,
        coe_unitDiscStandardAutomorphismEquiv_apply]
      have h := diffContOnCl_unitDiscStandardAutomorphismFormula (u : ℂ) a.norm_lt_one
      exact z.integral_harmonicMeasure_eq_apply ((differentiable_pow n).comp_diffContOnCl h)
    _ = ∫ ζ : Circle, (ζ : ℂ) ^ n ∂(e • z).harmonicMeasure :=
      (UnitDisc.integral_harmonicMeasure_pow (e • z) n).symm

/-- The Poisson integral at the image point is the Poisson integral of the boundary data
composed with the boundary action of the same holomorphic disc automorphism. -/
theorem integral_harmonicMeasure_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : UnitDisc) (e : unitDiscAut) (F : Circle → E) :
    ∫ ζ, F ζ ∂(e • z).harmonicMeasure = ∫ ζ, F (e • ζ) ∂z.harmonicMeasure := by
  rw [← z.map_smul_harmonicMeasure e]
  exact (measurableEmbedding_const_smul e).integral_map F

/-- The Poisson integral is natural under conjugation followed by a holomorphic disc
automorphism, with the same composition on boundary inputs. -/
theorem integral_harmonicMeasure_smul_star {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : UnitDisc) (e : unitDiscAut) (F : Circle → E) :
    ∫ ζ, F ζ ∂(e • star z).harmonicMeasure = ∫ ζ, F (e • ζ⁻¹) ∂z.harmonicMeasure := by
  rw [integral_harmonicMeasure_smul, z.integral_harmonicMeasure_star]

/-- The Poisson integral is natural under a holomorphic disc automorphism followed by
conjugation, with the same composition on boundary inputs. -/
theorem integral_harmonicMeasure_star_smul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : UnitDisc) (e : unitDiscAut) (F : Circle → E) :
    ∫ ζ, F ζ ∂(star (e • z)).harmonicMeasure = ∫ ζ, F (e • ζ)⁻¹ ∂z.harmonicMeasure := by
  rw [UnitDisc.integral_harmonicMeasure_star, integral_harmonicMeasure_smul]

end Complex.UnitDisc
