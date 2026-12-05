/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Stabilizer
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Cut
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel

/-!
# The index of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. This file proves that the Fredholm index of the
linearized operator is additive under this degeneration: the index of an operator obtained by
gluing the operator of a cylinder into an end of the operator of a pair of pants along a long neck
is the sum of the indices of the two pieces.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The operator
`D` of the pair of pants `S = ℂ ∖ {0, 1}` acts from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M` on the conformal jets of the cylindrical weight, the
operator `D_N` of the cylinder `ℝ × S¹` from `W^{1,2}` to `L²` through an essentially bounded
coefficient field `N`, and their ends match at the end `q`: read along the positive end chart
`φ'_q` (`TauCeti.Floer.positiveEndChart`), the coefficient field of `D` tends to `G(t)` as the
height `s → +∞`, and `N(s, t)` tends to `G(t)` as `s → -∞`, uniformly in `t`. A first-order operator
`D'` on `S` is glued from `D` and `D_N` along a neck of length `2R`, up to `δ`, if its coefficient
field `M'` is within `δ` of `M` below the height `R` of the end `q` and, read along `φ'_q`, within
`δ` of the translate `N(s - 2R, t)` beyond it, almost everywhere. The tolerance `δ` admits operators
that are only approximately glued, such as the linearization along a pre-glued map.

**Index additivity**
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`). If `D` and `D_N`
are Fredholm, then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀`,
every operator `D'` glued from `D` and `D_N` along a neck of length `2R` up to `δ`, with coefficient
field bounded by `B`, is Fredholm, and

`ind D' = ind D + ind D_N`.

The proof stabilizes `D` and `D_N` by finite-dimensional complements `S₁` and `S₂` of their ranges,
whose sections vanish far out on the ends of `S` and for `s < -T` on the cylinder
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`),
so that the glued stabilizer `j_R` (`TauCeti.Floer.endGluedStabilizer`) makes the stabilized
operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` onto. Its kernel `E'` has the dimension of the kernels
`E₁` and `E₂` of the stabilized pieces together: at most, by cutting
(`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`), and at least, by
pregluing (`TauCeti.Floer.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`). The
index of an operator whose stabilization by a finite-dimensional space `Λ` is onto is
`dim ker - dim Λ` (`ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective`), so

`ind D' = dim E' - dim S₁ - dim S₂ = (dim E₁ - dim S₁) + (dim E₂ - dim S₂) = ind D + ind D_N`.

This is the analogue, for a cylinder glued into an end of the pair of pants, of the additivity of
the index under gluing two operators over the strip,
`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`. For the
linearized Floer operators `D_u` of a pair of pants `u` and `D_v` of a Floer cylinder `v` breaking
off its end `q`, it is the linear statement behind the additivity of the index under gluing `v`
into `u`: an operator glued from `D_u` and `D_v` has index `ind D_u + ind D_v`.

## Main results

* `TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: an operator glued
  from Fredholm operators `D` and `D_N` along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the index of the
  glued operator.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Index additivity for a cylinder glued into an end of the pair of pants.** Let `D` be a
first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized from `W^{1,2}_0(S, V)` to
`L²(S, W)` through an essentially bounded coefficient field `M` on the conformal jets of the
cylindrical weight, and let `D_N` be a first-order operator on the cylinder `ℝ × S¹` with an
essentially bounded coefficient field `N`, from `W^{1,2}` to `L²`. Suppose that their ends match at
the end `q` of `S`: read along the positive end chart `φ'_q`, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height `s` on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the operator `D'` is Fredholm, of index
`ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  -- Stabilizers of bounded support for the two pieces.
  obtain ⟨S₁, S₂, -, -, hS₁, hS₂, T, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm q hM hN hMG
      hNG hD hDN
  have := hD.finite_ker
  have := hDN.finite_ker
  have := (hD.coprod_of_finiteDimensional S₁.subtypeL).finite_ker
  have := (hDN.coprod_of_finiteDimensional S₂.subtypeL).finite_ker
  -- The stabilized glued operator is onto, and its kernel has the dimension of those of the
  -- stabilized pieces together: at most by cutting, at least by pregluing.
  obtain ⟨δ₁, hδ₁, R₁, _, hR₁⟩ := hglue B
  obtain ⟨δ₂, hδ₂, R₂, hR₂⟩ := exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le q
    hM hN hMG hNG (fun σ ↦ (hι₁ σ).mono fun _ h hz ↦ h q hz) hι₂ hQ₁ hQ₂
  obtain ⟨δ₃, hδ₃, R₃, hR₃⟩ := exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing q
    hM hN hMG hNG hι₂ hQ₁ hQ₂ B
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max R₁ (max R₂ R₃),
    fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  have hcore' {δ : ℝ} (h : min δ₁ (min δ₂ δ₃) ≤ δ) :=
    hcore.mono fun _ hz hzR ↦ (hz hzR).trans h
  have hend' {δ : ℝ} (h : min δ₁ (min δ₂ δ₃) ≤ δ) :=
    hend.mono fun _ hζ hζR ↦ (hζ hζR).trans h
  have hle₂ : min δ₁ (min δ₂ δ₃) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : min δ₁ (min δ₂ δ₃) ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ, -⟩ := hR₁ R hR.1 M' hM' hMB (hcore' (min_le_left _ _)) (hend' (min_le_left _ _))
  obtain ⟨hfin, hle⟩ := hR₂ R hR.2.1 M' hM' (hcore' hle₂) (hend' hle₂)
  have hge := hR₃ R hR.2.2 M' hM' hMB (hcore' hle₃) (hend' hle₃) hfin
  have hsurj := (ContinuousLinearMap.rightInverse_of_comp hQ).surjective
  have hF := ContinuousLinearMap.IsFredholm.of_surjective_coprod _ _ hsurj hfin
  have := hF.finite_ker
  refine ⟨hF, ?_⟩
  rw [ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _ hsurj,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _
      (ContinuousLinearMap.rightInverse_of_comp hQ₁).surjective,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _
      (ContinuousLinearMap.rightInverse_of_comp hQ₂).surjective, le_antisymm hle hge,
    Module.finrank_prod]
  push_cast
  ring

end TauCeti.Floer
