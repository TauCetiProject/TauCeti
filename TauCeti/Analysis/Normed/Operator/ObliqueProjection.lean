/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Correcting a finite-rank operator to a projection

A bounded map into a finite-dimensional subspace that is bounded below there can be
corrected to a projection without changing its fibres. The explicit bound allows the
same construction on a family of subspaces of increasing dimension. In particular this
is the inverse restriction step for constructing commuting finite element projections
(Ern and Guermond, *Finite Elements I*, Theorem 23.12).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `T` maps into a finite-dimensional subspace `S` and has lower bound `c > 0` on
`S`, each fibre of `T` meets `S` at the value of a bounded projection of norm at most
`‖T‖ / c`. No completeness of the scalar field or ambient space is needed. -/
theorem exists_isProj_of_mul_norm_le (T : E →L[𝕜] E) {S : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 S] (hS : ∀ x, T x ∈ S) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x ∈ S, c * ‖x‖ ≤ ‖T x‖) :
    ∃ P : E →L[𝕜] E, LinearMap.IsProj S P ∧ ‖P‖ ≤ ‖T‖ / c ∧
      ∀ x y, P x = P y ↔ T x = T y := by
  let A : S →L[𝕜] S := T.restrict fun x _ ↦ hS x
  have hinj : Function.Injective A :=
    injective_of_forall_norm_le (M := c⁻¹) fun x ↦ (le_inv_mul_iff₀ hc).mpr (hl x x.property)
  let e := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  let f := e.symm.toLinearMap.comp (T.toLinearMap.codRestrict S hS)
  have hf (x : E) : T (f x) = T x :=
    congrArg Subtype.val (e.apply_symm_apply (T.toLinearMap.codRestrict S hS x))
  have hb (x : E) : ‖(S.subtype.comp f) x‖ ≤ ‖T‖ / c * ‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hc]
    exact (hl _ (f x).property).trans ((congrArg norm (hf x)).le.trans (T.le_opNorm x))
  refine ⟨(S.subtype.comp f).mkContinuous _ hb, ⟨fun x ↦ (f x).property, ?_⟩,
    LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_⟩
  · intro x hx
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · intro x y
    simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Subtype.val_inj, f, LinearEquiv.coe_toLinearMap, e.symm.injective.eq_iff]
    rw [Subtype.ext_iff, LinearMap.codRestrict_apply, LinearMap.codRestrict_apply]
    rfl

end ContinuousLinearMap
