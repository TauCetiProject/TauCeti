/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LoopMultiplication
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.Fourier
import TauCeti.Analysis.Sobolev.Circle.VectorLp.LoopMultiplication

/-!
# Slicing commutes with multiplication by a path of loops

Let `F` be a finite-dimensional complex inner product space and `S : ℝ → C(S¹, F →L[ℝ] F)` a
path of loops of real-linear maps, such as the zeroth-order coefficients
`S(s, t)` of a linear Cauchy–Riemann operator `∂s + i (∂t - S(s, t))` on the cylinder. Slicing a
section of the cylinder into the path `s ↦ f(s, ·)` of its slices, each read in `H⁰(S¹, F)` through
its Fourier coefficients (`TauCeti.CylinderSobolev.sliceLpₗᵢ`), carries the pointwise product
`(s, t) ↦ S(s, t) f(s, t)` to the path `s ↦ S(s) f(s, ·)`, where the loop `S(s)` acts on the whole
of `H⁰(S¹, F)` by `TauCeti.CircleSobolev.mulLoopL2`
(`TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`).

This is the zeroth-order part of the identification of a Cauchy–Riemann operator on the cylinder
with a trajectory operator `u ↦ (ι ∘ u)' + A(s) u` on paths of loops; the first-order parts are
`TauCeti.CylinderSobolev.ae_derivative_prev_sliceH1L` and
`TauCeti.CylinderSobolev.ae_weakFDeriv_sliceH1L_apply_one`.

Both sides are read through Fourier coefficients. The `n`-th coefficient of the slice of the
product at `s` is `∫₀¹ e^{-2πint} S(s, t) f(s, t) dt`
(`TauCeti.CylinderSobolev.ae_coeff_sliceLpₗᵢ`), and so is that of `mulLoopL2 (S s)` applied to the
slice of `f`, since `mulLoopL2` acts pointwise on `L²` representatives
(`TauCeti.CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq`). No continuity or boundedness of `S` is
needed beyond the product being in `L²`.

## Main results

* `TauCeti.CylinderSobolev.ae_sliceLpₗᵢ_eq_mulLoopL2`: the slices of the product `S(s, t) f(s, t)`
  are the products of the loops `S(s)` with the slices of `f`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the operator
  `d/ds + A(s)` on paths of loops.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open TauCeti.StripSobolev (stripMeasure stripMeasure_eq_prod)
open scoped ENNReal

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpaceSliceLoopMultiplication : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- **Slicing commutes with multiplication by a path of loops.** Let `S` be a path of loops of
real-linear maps of `F`, and let `g ∈ L²(ℝ × S¹, F)` be the product `(s, t) ↦ S(s, t) f(s, t)` of
a section `f ∈ L²(ℝ × S¹, F)`. Then for almost every `s` the slice of `g` at `s` is the loop
`S(s)` applied to the slice of `f` at `s`, on `H⁰(S¹, F)`. No continuity or boundedness of `S` is
needed: the product is assumed to be in `L²`. -/
theorem ae_sliceLpₗᵢ_eq_mulLoopL2 {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {f g : Lp F 2 stripMeasure} (hg : g =ᵐ[stripMeasure] fun z ↦ S z.1 z.2 (f z)) :
    ∀ᵐ s, sliceLpₗᵢ g s = CircleSobolev.mulLoopL2 1 (S s) (sliceLpₗᵢ f s) := by
  have hg' : ∀ᵐ z ∂(volume.prod (volume.restrict (Icc (0 : ℝ) 1))),
      g z = S z.1 z.2 (f z) := by
    rw [← stripMeasure_eq_prod]
    exact hg
  have hf := ae_ae_sliceLpₗᵢ_symm_apply (sliceLpₗᵢ f)
  simp only [LinearIsometryEquiv.symm_apply_apply] at hf
  filter_upwards [hf, Measure.ae_ae_of_ae_prod hg', ae_coeff_sliceLpₗᵢ g] with s hfs hgs hcoeff
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  -- Both coefficients are `∫₀¹ e^{-2πint} S s t (f(s, t)) dt`.
  rw [hcoeff n, ← CircleSobolev.fourierCoeff_toVectorLpₗᵢ 1,
    AddCircle.fourierCoeff_congr_ae (CircleSobolev.toVectorLpₗᵢ_mulLoopL2_ae_eq 1 (S s) _),
    AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hfs,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgs] with t hft hgt
  rw [hgt, hft]

end TauCeti.CylinderSobolev
