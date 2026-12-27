/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hermite.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Continuity of the minimum and of the Hermite invariant

Forms of rank `n` carry the topology of `n × n` real matrices. This file studies how the minimum
and the minimal vectors move with the form `A`.

Only finitely many integer vectors matter near `A`. There is a level `μ > min A` such that every
form `B` close to `A` satisfies `xᵀBx > μ` for all nonzero integer vectors `x` that are not minimal
for `A`. Hence the minimal vectors of `B` are among those of `A`, and near `A` the minimum of `B`
is attained on the fixed finite set `S(A)`. In particular the minimum and the Hermite invariant are
continuous functions of the form.

## Main results

* `TauCeti.PosDefForm.exists_minimum_lt_eventually_lt_eval`: the uniform gap above the minimum.
* `TauCeti.PosDefForm.eventually_minimalVectors_subset`: `S(B) ⊆ S(A)` for all `B` near `A`.
* `TauCeti.PosDefForm.continuous_minimum`, `TauCeti.PosDefForm.continuous_hermite`: the minimum and
  the Hermite invariant are continuous.

## References

* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, Ch. 3.
-/

public section

open Filter Matrix
open scoped Topology

namespace TauCeti

namespace PosDefForm

variable {n : ℕ} (A : PosDefForm n)

/-- The value `xᵀAx` at a fixed vector `x` is a continuous function of the form `A`. -/
@[fun_prop]
theorem continuous_eval (x : Fin n → ℝ) : Continuous fun A : PosDefForm n ↦ A.eval x := by
  simp only [eval_apply]
  fun_prop

/-- Forms close to `A` are bounded below by `A / 2`, uniformly in the vector. -/
theorem eventually_forall_eval_div_two_le :
    ∀ᶠ B in 𝓝 A, ∀ x, A.eval x / 2 ≤ B.eval x := by
  -- `B - A / 2` is positive definite at `B = A`, and positive definiteness is an open condition.
  let f : PosDefForm n → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := fun B ↦
    ⟨B.val - (2⁻¹ : ℝ) • A.val,
      (B.prop.isHermitian.sub
        (A.prop.smul (by norm_num : (0 : ℝ) < 2⁻¹)).isHermitian).isSelfAdjoint⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hA : (f A : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    have h : A.val - (2⁻¹ : ℝ) • A.val = (2⁻¹ : ℝ) • A.val := by module
    simp only [f, h]
    exact A.prop.smul (by norm_num)
  filter_upwards [(isOpen_setOfPred_posDef_selfAdjoint.preimage hf).mem_nhds hA] with B hB x
  have h := hB.posSemidef.dotProduct_mulVec_nonneg x
  simp only [f, star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h
  rw [eval_apply, eval_apply]
  linarith

/-- **The gap above the minimum is uniform near a form.** There is a level `μ` above `min A`
such that, for all forms `B` near `A`, every nonzero integer vector that is not minimal for `A` has
`B`-value above `μ`. -/
theorem exists_minimum_lt_eventually_lt_eval :
    ∃ μ, A.minimum < μ ∧ ∀ᶠ B in 𝓝 A, ∀ x : Fin n → ℤ, x ≠ 0 → x ∉ A.minimalVectors →
      μ < B.eval (intCast x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨A.minimum + 1, lt_add_one _,
      Eventually.of_forall fun B x hx ↦ (hx (Subsingleton.elim _ _)).elim⟩
  have : NeZero n := ⟨hn⟩
  have hmin := A.minimum_pos
  -- Only the finitely many vectors of value at most `4 min A` need attention.
  set T : Set (Fin n → ℤ) := {x | x ≠ 0 ∧ x ∉ A.minimalVectors ∧ A.eval (intCast x) ≤ 4 * A.minimum}
  have hT : T.Finite := (A.finite_setOf_eval_le (4 * A.minimum)).subset fun x hx ↦ hx.2.2
  have hlt : ∀ x ∈ T, A.minimum < A.eval (intCast x) := fun x hx ↦
    (A.minimum_le_eval hx.1).lt_of_ne' fun h ↦ hx.2.1 ((A.mem_minimalVectors_iff x).2 ⟨hx.1, h⟩)
  obtain ⟨μ, hμ, hμ2, hμT⟩ :
      ∃ μ, A.minimum < μ ∧ μ < 2 * A.minimum ∧ ∀ x ∈ T, μ < A.eval (intCast x) := by
    have h : ∀ᶠ μ in 𝓝[>] A.minimum, μ < 2 * A.minimum ∧ ∀ x ∈ T, μ < A.eval (intCast x) :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))).and <|
        (hT.eventually_all).2 fun x hx ↦
          eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hlt x hx))
    obtain ⟨μ, hμ, hμ'⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨μ, hμ, hμ'⟩
  refine ⟨μ, hμ, ?_⟩
  have hBT : ∀ᶠ B in 𝓝 A, ∀ x ∈ T, μ < B.eval (intCast x) :=
    (hT.eventually_all).2 fun x hx ↦
      (continuous_eval (intCast x)).continuousAt.eventually_const_lt (hμT x hx)
  filter_upwards [hBT, A.eventually_forall_eval_div_two_le] with B hB hB2 x hx hxA
  by_cases hx4 : A.eval (intCast x) ≤ 4 * A.minimum
  · exact hB x ⟨hx, hxA, hx4⟩
  · linarith [hB2 (intCast x)]

/-- **Near a form `A`, every minimal vector is a minimal vector of `A`.** -/
theorem eventually_minimalVectors_subset :
    ∀ᶠ B in 𝓝 A, B.minimalVectors ⊆ A.minimalVectors := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Eventually.of_forall fun B ↦ by simp [B.minimalVectors_eq_empty_iff.2 rfl]
  have : NeZero n := ⟨hn⟩
  obtain ⟨μ, hμ, hgap⟩ := A.exists_minimum_lt_eventually_lt_eval
  obtain ⟨x₀, hx₀, hmin⟩ := A.exists_eval_eq_minimum
  have h₀ : ∀ᶠ B in 𝓝 A, B.eval (intCast x₀) < μ :=
    (continuous_eval (intCast x₀)).continuousAt.eventually_lt_const (hmin.trans_lt hμ)
  filter_upwards [hgap, h₀] with B hB hB₀ x hx
  by_contra hxA
  obtain ⟨hx0, hxmin⟩ := (B.mem_minimalVectors_iff x).1 hx
  exact (hB x hx0 hxA).not_ge (hxmin.trans_le ((B.minimum_le_eval hx₀).trans hB₀.le))

/-- The minimum is a continuous function of the form. -/
@[fun_prop]
theorem continuous_minimum : Continuous fun A : PosDefForm n ↦ A.minimum := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [minimum_fin_zero] using continuous_const
  have : NeZero n := ⟨hn⟩
  refine continuous_iff_continuousAt.2 fun A ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- Near `A` the minimum is attained on the finite set `S(A)`, where all values exceed `a`.
    have hS : ∀ᶠ B in 𝓝 A, ∀ x ∈ A.minimalVectors, a < B.eval (intCast x) :=
      (A.finite_minimalVectors.eventually_all).2 fun x hx ↦
        (continuous_eval (intCast x)).continuousAt.eventually_const_lt
          (ha.trans_eq ((A.mem_minimalVectors_iff x).1 hx).2.symm)
    filter_upwards [hS, A.eventually_minimalVectors_subset] with B hB hsub
    obtain ⟨x, hx⟩ := B.minimalVectors_nonempty
    exact (hB x (hsub hx)).trans_eq ((B.mem_minimalVectors_iff x).1 hx).2
  · obtain ⟨x, hx0, hx⟩ := A.exists_eval_eq_minimum
    filter_upwards [(continuous_eval (intCast x)).continuousAt.eventually_lt_const
      (hx.trans_lt ha)] with B hB
    exact (B.minimum_le_eval hx0).trans_lt hB

/-- The Hermite invariant is a continuous function of the form. -/
@[fun_prop]
theorem continuous_hermite : Continuous fun A : PosDefForm n ↦ A.hermite := by
  simp only [hermite_def]
  refine continuous_minimum.div ?_ fun A ↦ (Real.rpow_pos_of_pos A.prop.det_pos _).ne'
  exact (continuous_subtypeVal.matrix_det).rpow_const fun A ↦ .inl A.prop.det_pos.ne'

end PosDefForm

end TauCeti
