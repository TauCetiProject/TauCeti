/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Fredholm.VanishingStabilizer
import TauCeti.Analysis.Sobolev.Strip.Stabilizer

/-!
# Stabilizers for gluing a cylinder operator into the end of a PSS-plane operator

A Fredholm operator `D` on the plane, with values in `L²(ℂ, W)`, need not be onto. Adjoining a
finite-dimensional space `S₁` of sections that complements the range of `D` makes the stabilized
operator `(ξ, σ) ↦ D ξ + σ` onto. To glue the operator of a Floer cylinder into the end of `D`
along a long neck, and to compare the kernels of the glued operators with those of the pieces, the
sections of `S₁` must stay away from the neck, far out on the end.

The height of a point `w ≠ 0` of the plane is `log ‖w‖ / 2π`, the first of its end coordinates
(`TauCeti.Floer.PSSPlane.endLiftCoord`), a measurable function of the point. So a Fredholm
operator `D` into `L²(ℂ, W)` has a stabilizer `S₁` complementing its range whose sections all
vanish beyond a common height `T`
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`), and a Fredholm
cylinder operator `D_N` has one whose sections vanish for `|s|` large
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero`). These stabilize every
operator obtained by gluing `D_N` into the end of `D` along a long neck, with right inverses bounded
independently of the neck (in the namespace `TauCeti.Floer.PSSPlane`,
`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`, from
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`).
No surjectivity of the pieces is assumed.

This is the analogue for the PSS plane of the stabilized gluing of Fredholm pieces into an end of
the pair of pants,
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
-/

public section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Gluing Fredholm pieces into the end of a PSS plane.** Let `D` be a first-order operator on
the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a first-order operator
on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`, from `W^{1,2}` to `L²`.
Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` are Fredholm.

Then there are finite-dimensional stabilizers `S₁` and `S₂`, topological complements of the ranges
of `D` and `D_N`, and a height `T`, such that the sections of `S₁` vanish beyond the height
`log ‖w‖ / 2π = T`, those of `S₂` vanish for `s < -T`, and the stabilized operators
`(ξ, σ) ↦ D ξ + σ` and `(ξ, σ) ↦ D_N ξ + σ` have bounded linear right inverses `Q₁` and `Q₂`. With
these stabilizers, for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every
`R ≥ R₀` and every first-order operator `D'` on the plane whose coefficient field `M'` is bounded
by `B`, is within `δ` of `M` where the height is below `R`, and, read along `φ`, is within `δ` of
the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = σ₁ + σ₂(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has a
bounded linear right inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ∃ (S₁ : Submodule ℝ (Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))))
      (S₂ : Submodule ℝ (Lp W 2 stripMeasure)),
      S₁.IsTopCompl ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
          T < (endLiftCoord z).1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → S₂.subtypeL σ ζ = 0) ∧
      ∃ (Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × S₁)
        (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂),
        (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            S₁.subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∀ B : ℝ, ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
          MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
          (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
          (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
            (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
          (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
            ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
                (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
              N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
          ∃ Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
              ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂),
            (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
                (endLiftBandChart.endGluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨S₁, hc₁, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ :=
    hD.exists_isTopCompl_forall_ae_eq_zero_of_measurable measurable_endLiftCoord.fst
      ENNReal.ofNat_ne_top
  obtain ⟨S₂, hc₂, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ :=
    hDN.exists_isTopCompl_forall_ae_eq_zero ENNReal.ofNat_ne_top
  have hι₁ (σ : S₁) : ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      max T₁ T₂ < (endLiftCoord z).1 → S₁.subtypeL σ z = 0 := by
    filter_upwards [hT₁ σ σ.property] with z hz h using hz ((le_max_left T₁ T₂).trans_lt h)
  have hι₂ := ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)
  exact ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, max T₁ T₂, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂,
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing hM hN hMG hNG hι₂ hQ₁ hQ₂⟩

end TauCeti.Floer.PSSPlane
