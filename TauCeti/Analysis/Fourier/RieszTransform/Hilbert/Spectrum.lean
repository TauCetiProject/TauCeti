/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.RieszProjection
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Algebra.Spectrum.Idempotents
import TauCeti.LinearAlgebra.Eigenspace.Idempotents

/-!
# The spectrum of the Hilbert transform on `L²`

Let `F` be a complex Hilbert space and let `H = rieszTransform F 1` be the Hilbert transform on
`L²(ℝ, F)`, the Fourier multiplier with symbol `-i sign ξ`. The Riesz projection `P₊` onto the
positive frequencies diagonalizes it: for every real `v`,

`R_v = v H = -(v i) P₊ + (v i) (1 - P₊)`

(`TauCeti.rieszTransform_real_eq_smul_rieszProjection_add`). For `v ≠ 0` the eigenspace of
`R_v` for `-(v i)` therefore consists of the functions fixed by `P₊`, those without negative
frequencies, and the eigenspace for `v i` of the functions annihilated by `P₊`, those without
positive frequencies. For nonzero `F` both spaces are nonzero, that is, `P₊` is neither `0` nor
`1`, and the spectrum consists of these two eigenvalues.

## Main results

* `TauCeti.rieszTransform_real_eq_smul_rieszProjection_add`: the diagonalization of `R_v`.
* `TauCeti.rieszTransform_real_apply_eq_neg_smul_iff`,
  `TauCeti.rieszTransform_real_apply_eq_smul_iff`: the eigenspaces of `R_v`, `v ≠ 0`, in terms of
  the Riesz projection.
* `TauCeti.spectrum_rieszTransform_real`: for nonzero `F`, the spectrum of `R_v` is
  `{v i, -(v i)}`. For `v = 1` this is the spectrum `{i, -i}` of the Hilbert transform, and for
  `v = 0` it is `{0}`.
* `TauCeti.hasEigenvalue_rieszTransform_real_iff`: for nonzero `F`, every point of the spectrum is
  an eigenvalue.

## References

* F. W. King, *Hilbert Transforms*, vol. 1, Cambridge University Press, 2009, Chapter 4.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Section 5.1.
-/

public section

noncomputable section

open Complex MeasureTheory Set

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The Hilbert transform is diagonalized by the Riesz projection**: on the real line,
`R_v = -(v i) P₊ + (v i) (1 - P₊)`. -/
theorem rieszTransform_real_eq_smul_rieszProjection_add (v : ℝ) :
    rieszTransform F v =
      (-(v * I)) • rieszProjection F + (v * I) • (1 - rieszProjection F) := by
  have hv : rieszTransform F v = (v : ℂ) • rieszTransform F (1 : ℝ) := by
    simpa using rieszTransform_smul (F := F) v (1 : ℝ)
  rw [hv, rieszProjection_eq_smul_add, ← ContinuousLinearMap.one_def]
  match_scalars
  · ring_nf
    simp only [I_sq, mul_neg_one, neg_neg]
  · ring

/-- For `v ≠ 0`, the eigenspace of the Riesz transform `R_v` on the real line for the scalar
`-(v i)` consists of the functions fixed by the Riesz projection; by
`TauCeti.rieszProjection_eq_self_iff` these are the functions without negative frequencies. -/
theorem rieszTransform_real_apply_eq_neg_smul_iff {v : ℝ} (hv : v ≠ 0)
    {f : Lp F 2 (volume : Measure ℝ)} :
    rieszTransform F v f = (-(v * I)) • f ↔ rieszProjection F f = f := by
  have hvI : 2 * (v * I) ≠ 0 := by simp [hv]
  have h : rieszTransform F v f - (-(v * I)) • f = (2 * (v * I)) • (f - rieszProjection F f) := by
    rw [rieszTransform_real_eq_smul_rieszProjection_add]
    simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self]
    module
  rw [← sub_eq_zero, h, smul_eq_zero_iff_right hvI, sub_eq_zero, eq_comm]

/-- For `v ≠ 0`, the eigenspace of the Riesz transform `R_v` on the real line for the scalar
`v i` consists of the functions annihilated by the Riesz projection; by
`TauCeti.rieszProjection_eq_zero_iff` these are the functions without positive frequencies. -/
theorem rieszTransform_real_apply_eq_smul_iff {v : ℝ} (hv : v ≠ 0)
    {f : Lp F 2 (volume : Measure ℝ)} :
    rieszTransform F v f = (v * I) • f ↔ rieszProjection F f = 0 := by
  have hvI : -(2 * (v * I)) ≠ 0 := by simp [hv]
  have h : rieszTransform F v f - (v * I) • f = (-(2 * (v * I))) • rieszProjection F f := by
    rw [rieszTransform_real_eq_smul_rieszProjection_add]
    simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self]
    module
  rw [← sub_eq_zero, h, smul_eq_zero_iff_right hvI]

/-- **The spectrum of the Hilbert transform.** For nonzero `F`, the spectrum on `L²(ℝ, F)` of the
Riesz transform `R_v` in the direction `v : ℝ` is `{v i, -(v i)}`. For `v = 1` this says that the
Hilbert transform has spectrum `{i, -i}`. -/
theorem spectrum_rieszTransform_real [Nontrivial F] (v : ℝ) :
    spectrum ℂ (rieszTransform F v) = {v * I, -(v * I)} := by
  have hP := CompleteOrthogonalIdempotents.of_isIdempotentElem
    (isStarProjection_rieszProjection (F := F)).isIdempotentElem
  have hP0 : ∀ i, ![rieszProjection F, 1 - rieszProjection F] i ≠ 0 :=
    Fin.forall_fin_two.2 ⟨rieszProjection_ne_zero, sub_ne_zero.2 rieszProjection_ne_one.symm⟩
  have h := hP.spectrum_sum_smul_of_ne_zero hP0 ![-(v * I), v * I]
  rw [Fin.sum_univ_two, Matrix.range_cons_cons_empty, pair_comm] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ← rieszTransform_real_eq_smul_rieszProjection_add] using h

/-- **The spectrum of the Hilbert transform is a point spectrum.** For nonzero `F`, the
eigenvalues on `L²(ℝ, F)` of the Riesz transform `R_v` in the direction `v : ℝ` are `v i` and
`-(v i)`. -/
theorem hasEigenvalue_rieszTransform_real_iff [Nontrivial F] {v : ℝ} {μ : ℂ} :
    Module.End.HasEigenvalue (rieszTransform F v : Module.End ℂ (Lp F 2 (volume : Measure ℝ))) μ ↔
      μ = v * I ∨ μ = -(v * I) := by
  classical
  have hP := CompleteOrthogonalIdempotents.of_isIdempotentElem
    ((isStarProjection_rieszProjection (F := F)).isIdempotentElem.map
      ContinuousLinearMap.toLinearMapRingHom)
  have h := hP.eigenspace_sum_smul ![-(v * I), v * I] μ
  simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Module.End.hasEigenvalue_iff, rieszTransform_real_eq_smul_rieszProjection_add]
  refine (iff_of_eq (congrArg (· ≠ ⊥) h)).trans ?_
  rw [Ne, LinearMap.range_eq_bot]
  have h0 : ContinuousLinearMap.toLinearMapRingHom (rieszProjection F) ≠ 0 :=
    fun e ↦ rieszProjection_ne_zero (ContinuousLinearMap.coe_injective e)
  have h1 : ContinuousLinearMap.toLinearMapRingHom (rieszProjection F) ≠ 1 :=
    fun e ↦ rieszProjection_ne_one (ContinuousLinearMap.coe_injective e)
  have := nontrivial_of_ne _ _ h0
  grind [add_zero, zero_add, one_ne_zero, sub_eq_zero, add_sub_cancel]

end TauCeti
