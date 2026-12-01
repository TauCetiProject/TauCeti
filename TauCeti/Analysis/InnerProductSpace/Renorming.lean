/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# A coercive form gives an equivalent inner product

Let `B` be a bounded bilinear form on a real normed space `V`. If `B` is coercive,
`C ‖v‖² ≤ B v v` for some `C > 0`, then its symmetric part `(B x y + B y x) / 2` is an inner product
on `V`, and the norm it defines is equivalent to the given one. So `V` is linearly homeomorphic to
an inner product space (`IsCoercive.exists_continuousLinearEquiv_inner_eq`), which is a Hilbert
space if `V` is complete.

Sobolev spaces are often given an equivalent norm that does not come from an inner product, for
example when their derivatives are measured in operator norm. This result lets theorems about
Hilbert spaces apply to them.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §5.3, where
  the equivalent inner product appears in the symmetric case of the Lax–Milgram theorem.
-/

public section

open scoped InnerProductSpace

universe u

/-- **A coercive bounded bilinear form defines an equivalent inner product.** If a real normed
space `V` carries a coercive bounded bilinear form `B`, then it is linearly homeomorphic to a real
inner product space whose inner product corresponds to the symmetric part of `B`. If `B` is
symmetric, the inner product corresponds to `B` itself. -/
theorem IsCoercive.exists_continuousLinearEquiv_inner_eq {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (e : W ≃L[ℝ] V),
      ∀ x y, ⟪x, y⟫_ℝ = (B (e x) (e y) + B (e y) (e x)) / 2 := by
  obtain ⟨C, hC, hB⟩ := hB
  have hpos (x : V) : 0 ≤ B x x := (by positivity : 0 ≤ C * ‖x‖ * ‖x‖).trans (hB x)
  let core : InnerProductSpace.Core ℝ V :=
    { inner x y := (B x y + B y x) / 2
      conj_inner_symm x y := by simp [add_comm]
      re_inner_nonneg x := by simpa using hpos x
      add_left x y z := by simp only [map_add, add_apply]; ring
      smul_left x y r := by simp; ring
      definite x hx := by
        have h : C * (‖x‖ * ‖x‖) ≤ 0 := by linarith [hB x]
        simpa [hC.ne'] using le_antisymm h (by positivity) }
  -- The unit ball of the new norm is bounded, so the new norm defines the given topology.
  have hcont : ContinuousAt (fun v : V ↦ core.inner v v) 0 := by
    have : Continuous fun v : V ↦ (B v v + B v v) / 2 := by fun_prop
    exact this.continuousAt
  have hbdd : Bornology.IsVonNBounded ℝ {v : V | RCLike.re (core.inner v v) < 1} := by
    refine (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_iff_forall_norm_le.2
      ⟨max 1 C⁻¹, fun v (hv : (B v v + B v v) / 2 < 1) ↦ ?_⟩)
    by_contra! h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 h
    rw [inv_lt_iff_one_lt_mul₀' hC] at h₂
    nlinarith [hB v]
  exact ⟨V, core.toNormedAddCommGroupOfTopology hcont hbdd,
    InnerProductSpace.ofCoreOfTopology core hcont hbdd, ContinuousLinearEquiv.refl ℝ V,
    fun _ _ ↦ rfl⟩
