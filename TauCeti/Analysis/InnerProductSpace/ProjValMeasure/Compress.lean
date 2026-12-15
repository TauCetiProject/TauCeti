/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Compressing a projection-valued measure to a commuting subspace

Let `P` be a projection-valued measure on `X` acting on a Hilbert space `H`, and let `U` be a
closed subspace of `H` whose orthogonal projection `Q` commutes with every projection `P(B)`.
Then each `P(B)` maps `U` into itself, and the restrictions `B ↦ P(B)|_U` form a
projection-valued measure `P.compress U hU` on `U`, the **compression** of `P` to `U`. Its
diagonal measure at `u ∈ U` is the diagonal measure of `P` at `u`, it has zero projection on `B`
exactly when `P(B) Q = 0`, and its bounded Borel integrals are the restrictions to `U` of those of
`P`.

For the spectral measure `P_A` of a self-adjoint operator `A`, the subspaces with this commutation
property are exactly those reducing `A`, and the compression of `P_A` is the spectral measure of
the reduced part of `A` (`IsSelfAdjoint.spectralPVM_restrict`).

## Main declarations

* `TauCeti.ProjValMeasure.proj_apply_mem_of_commute`: a projection `P(B)` commuting with the
  orthogonal projection onto `U` maps `U` into itself.
* `TauCeti.ProjValMeasure.compress`: the compression of `P` to `U`.
* `TauCeti.ProjValMeasure.coe_compress_proj_apply`, `TauCeti.ProjValMeasure.compress_diag`: its
  projections and diagonal measures.
* `TauCeti.ProjValMeasure.compress_proj_eq_zero_iff`: `P(B)|_U = 0` exactly when `P(B) Q = 0`.
* `TauCeti.ProjValMeasure.coe_compress_integral_apply`: bounded Borel integrals against the
  compression are the restrictions of those against `P`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.24 and Corollary 4.6 (reduction by a projection commuting with the spectral
  projections).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A projection of `P` commuting with the orthogonal projection onto a subspace `U` maps `U`
into itself. -/
theorem proj_apply_mem_of_commute (P : ProjValMeasure X H) {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {B : Set X} (hB : MeasurableSet B)
    (hU : Commute (P.proj B hB) U.starProjection) {x : H} (hx : x ∈ U) :
    P.proj B hB x ∈ U := by
  rw [← Submodule.starProjection_eq_self_iff.2 hx, ← mul_apply_eq_comp, hU.eq,
    mul_apply_eq_comp]
  exact U.starProjection_apply_mem _

variable (P : ProjValMeasure X H) (U : Submodule ℂ H) [CompleteSpace U]
  (hU : ∀ B hB, Commute (P.proj B hB) U.starProjection)

/-- The **compression** of a projection-valued measure `P` to a closed subspace `U` whose
orthogonal projection commutes with every projection of `P`: the projection-valued measure on `U`
whose projection on `B` is the restriction of `P(B)` to `U`. -/
noncomputable def compress : ProjValMeasure X U where
  proj B hB := (P.proj B hB).restrict fun _ hx ↦ P.proj_apply_mem_of_commute hB (hU B hB) hx
  diag u := P.diag u
  diag_finite u := P.diag_finite u
  inner_proj B hB u := by
    rw [Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
    exact P.inner_proj B hB u
  proj_univ := by
    ext u
    simp
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext u
    simp [← P.proj_inter B₁ B₂ hB₁ hB₂]

/-- The projections of the compression are the restrictions of the projections of `P`. -/
@[simp]
theorem coe_compress_proj_apply (B : Set X) (hB : MeasurableSet B) (u : U) :
    ((P.compress U hU).proj B hB u : H) = P.proj B hB u := by
  rfl

/-- The diagonal measure of the compression at `u ∈ U` is the diagonal measure of `P` at `u`. -/
@[simp]
theorem compress_diag (u : U) : (P.compress U hU).diag u = P.diag u := by
  rfl

/-- The compression of `P` to `U` vanishes on `B` exactly when `P(B)` vanishes on `U`, that is,
when `P(B) Q = 0` for the orthogonal projection `Q` onto `U`. -/
theorem compress_proj_eq_zero_iff (B : Set X) (hB : MeasurableSet B) :
    (P.compress U hU).proj B hB = 0 ↔ P.proj B hB * U.starProjection = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩
  · have hx := congrArg Subtype.val
      (ContinuousLinearMap.ext_iff.1 h ⟨U.starProjection x, U.starProjection_apply_mem x⟩)
    simpa using hx
  · have hu := ContinuousLinearMap.ext_iff.1 h u
    rw [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 u.property] at hu
    exact Subtype.ext (by simpa using hu)

/-- The bounded Borel integrals against the compression are the restrictions to `U` of the
integrals against `P`. -/
@[simp]
theorem coe_compress_integral_apply (f : BoundedBorelFunction X) (u : U) :
    ((P.compress U hU).integral f u : H) = P.integral f u := by
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_subtypeVal.comp ((P.compress U hU).continuous_integral.clm_apply
        continuous_const))
      (P.continuous_integral.clm_apply continuous_const)
  | ih s =>
    simp [integral_ofSimpleFunc, sum_apply]

end TauCeti.ProjValMeasure
