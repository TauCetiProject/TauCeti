/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Adjoint

/-!
# Orthogonal projection of alternating forms

Precomposition in all slots with an orthogonal projection is self-adjoint for the Gram
inner product. For a unit vector `ν`, projection onto its normal hyperplane acts on forms
as `ι_ν (ν♭ ∧ ·)`. In particular the restriction to that hyperplane determines, and is
determined by, exterior multiplication by the normal covector. This converts the boundary
term in integration by parts into a condition on tangential values.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

namespace ContinuousAlternatingMap

/-- Contracting with `ν` makes projection of the remaining arguments onto `νᗮ` redundant. -/
@[simp]
theorem curryLeft_comp_starProjection_orthogonal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : V [⋀^Fin (k + 1)]→L[ℝ] F) (ν : V) :
    (α.curryLeft ν).compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection = α.curryLeft ν := by
  ext v
  let P := (ℝ ∙ ν)ᗮ.starProjection
  -- Replace one slot at a time. Each correction term has two copies of the normal.
  have h (s : Finset (Fin k)) :
      α.curryLeft ν (s.piecewise (P ∘ v) v) = α.curryLeft ν v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let w := s.piecewise (P ∘ v) v
      have hw : w i = v i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have hz : α.curryLeft ν (Function.update w i ν) = 0 := by
        rw [curryLeft_apply_apply]
        exact α.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp) i.succ_ne_zero
      rw [Finset.piecewise_insert, Function.comp_apply, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_singleton, map_update_sub, map_update_smul, hz, smul_zero,
        sub_zero, ← hw, Function.update_eq_self]
      exact ih
  simpa only [compContinuousLinearMap_apply, Finset.piecewise_univ] using h Finset.univ

end ContinuousAlternatingMap

variable [FiniteDimensional ℝ V]

namespace Submodule

/-- Projection in all slots is symmetric for the Gram inner product of alternating forms. -/
theorem alternatingFormInner_comp_starProjection (P : Submodule ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (α.compContinuousLinearMap P.starProjection) β =
      alternatingFormInner V k α (β.compContinuousLinearMap P.starProjection) := by
  have hs := P.starProjection_isSymmetric.exteriorPower_map k
  have h (γ : V [⋀^Fin k]→L[ℝ] ℝ) :
      (alternatingFormEquiv V k).symm (γ.compContinuousLinearMap P.starProjection) =
        exteriorPower.map k P.starProjection.toLinearMap ((alternatingFormEquiv V k).symm γ) := by
    apply (alternatingFormEquiv V k).injective
    ext v
    rw [LinearEquiv.apply_symm_apply, alternatingFormEquiv_apply, hs,
      exteriorPower.map_apply_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
    simp
  rw [alternatingFormInner_apply, alternatingFormInner_apply, h, h, hs]

end Submodule

namespace TauCeti

open ContinuousAlternatingMap

/-- Contracting `ν♭ ∧ α` with `ν` gives the tangential part of `α` scaled by `‖ν‖²`. -/
theorem curryLeft_wedgeCovector_self (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (wedgeCovector ν k α).curryLeft ν =
      ‖ν‖ ^ 2 • α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection := by
  rw [← curryLeft_comp_starProjection_orthogonal]
  ext v
  have hw (i : Fin k) : ⟪ν, (ℝ ∙ ν)ᗮ.starProjection (v i)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)
  rw [compContinuousLinearMap_apply, curryLeft_apply_apply, wedgeCovector_apply_eq_sum,
    Fin.sum_univ_succ]
  simp only [Matrix.cons_val_succ, Function.comp_apply, hw, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp [Fin.removeNth_zero]

/-- Wedging with the normal covector ignores all normal components of the form. -/
@[simp]
theorem wedgeCovector_comp_starProjection_orthogonal (ν : V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeCovector ν k (α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection) =
      wedgeCovector ν k α := by
  by_cases hν : ν = 0
  · simp [hν, wedgeCovector_zero]
  have hsq : wedgeCovector ν (k + 1) (wedgeCovector ν k α) = 0 := by
    rw [wedgeCovector_apply ν k, wedgeCovector_alternatingFormEquiv,
      ← LinearMap.comp_apply, ExteriorAlgebra.wedgeLeft_comp_wedgeLeft]
    simp
  have h := curryLeftFlipL_wedgeCovector_add ν ν k (wedgeCovector ν k α)
  rw [hsq, _root_.map_zero, zero_add, curryLeftFlipL_apply_apply, curryLeft_wedgeCovector_self,
    _root_.map_smul, real_inner_self_eq_norm_sq] at h
  exact smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν)) h

/-- For a nonzero normal, two forms have the same tangential part precisely when their
wedges with the normal covector agree. -/
theorem comp_starProjection_orthogonal_eq_iff_wedgeCovector_eq {ν : V} (hν : ν ≠ 0)
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} :
    α.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection =
      β.compContinuousLinearMap (ℝ ∙ ν)ᗮ.starProjection ↔
    wedgeCovector ν k α = wedgeCovector ν k β := by
  constructor
  · intro h
    simpa only [wedgeCovector_comp_starProjection_orthogonal] using congrArg (wedgeCovector ν k) h
  · intro h
    apply smul_right_injective _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))
    dsimp only
    rw [← curryLeft_wedgeCovector_self, ← curryLeft_wedgeCovector_self, h]

end TauCeti
