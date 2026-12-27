/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Basic
public import TauCeti.Analysis.ODE.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# The cone of a Lyapunov form

Let `A` be a bounded operator on a real Hilbert space `E` with a Lyapunov form:
a symmetric `S` and `c > 0` with `c ‖v‖² ≤ ⟪S (A v), v⟫` for all `v`. Along every solution
`w(t) = exp (t • A) v` of `w' = A w`, the quadratic form `V(w) = ⟪S w, w⟫` increases at rate at
least `2 c ‖w‖²`. So `S` is negative definite on the stable subspace of the flow, where `V` tends to
`0` along increasing values, and positive definite on the unstable one. This holds for every
bilinear Lyapunov form on a Banach space
(`ContinuousLinearMap.apply_self_neg_of_mem_stableSubspace`).

The coercive bound says more: the stable vectors are exactly those whose forward orbit stays in the
cone `{V ≤ 0}`. On such an orbit `V` is monotone and bounded above, so its increments over unit time
tend to `0`, and they dominate `‖w‖²`.

In finite dimensions the dimensions of the two subspaces are the numbers of negative and of positive
eigenvalues of `S`; this inertia theorem of Ostrowski and Schneider is in
`TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace`.

## Main results

In the namespace `ContinuousLinearMap`, for `S` symmetric with `c ‖v‖² ≤ ⟪S (A v), v⟫`, `c > 0`,
on a real Hilbert space:

* `inner_apply_self_neg_of_mem_stableSubspace`, `inner_apply_self_pos_of_mem_unstableSubspace`:
  `S` is negative definite on the stable subspace and positive definite on the unstable one.
* `mem_stableSubspace_iff_forall_inner_nonpos`, `mem_unstableSubspace_iff_forall_inner_nonneg`: a
  vector is stable exactly when its forward orbit stays in the cone `{⟪S w, w⟫ ≤ 0}`, and unstable
  exactly when its backward orbit stays in the cone `{⟪S w, w⟫ ≥ 0}`.

## References

* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  §2.4 (the inertia theorem).
-/

public section

open Filter NormedSpace Set Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A S : E →L[ℝ] E} {c : ℝ}

/-! ### The Lyapunov function along the flow -/

/-- The Lyapunov function increases along the flow. -/
private theorem monotone_inner_exp_smul_apply (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c)
    (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) (v : E) :
    Monotone fun t : ℝ ↦ ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using monotone_const
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  simpa only [comp_apply, innerSL_apply_apply] using
    (strictMono_apply_exp_smul_apply_of_forall_pos hB hAB hv).monotone

/-- **Unit-time increments of the Lyapunov function are coercive.** There is `δ > 0` with
`δ ‖v‖² ≤ ⟪S w(1), w(1)⟫ - ⟪S v, v⟫` for `w(1) = exp A v`. Up to time `1` the orbit has norm at
least `‖v‖ / exp ‖A‖`, and the Lyapunov function grows at rate at least `2 c ‖w‖²`. -/
private theorem exists_pos_forall_mul_norm_sq_le_inner_exp_sub
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    ∃ δ > 0, ∀ v : E, δ * ‖v‖ ^ 2 ≤
      ⟪S (exp ((1 : ℝ) • A) v), exp ((1 : ℝ) • A) v⟫_ℝ - ⟪S v, v⟫_ℝ := by
  set K := Real.exp ‖A‖
  have hK : 0 < K := Real.exp_pos _
  refine ⟨2 * c / K ^ 2, by positivity, fun v ↦ ?_⟩
  -- Up to time `1`, the orbit has norm at least `‖v‖ / K`.
  have hlow {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖v‖ ≤ K * ‖exp (s • A) v‖ := by
    have hv : v = exp ((-s) • A) (exp (s • A) v) := by
      rw [← exp_add_smul_apply, neg_add_cancel, zero_smul, exp_zero, one_apply_eq_self]
    have hexp : ‖exp ((-s) • A)‖ ≤ K := by
      refine (TauCeti.norm_exp_smul_le norm_id_le A (-s)).trans (Real.exp_le_exp.2 ?_)
      rw [norm_neg, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_right (norm_nonneg A) hs.2
    calc ‖v‖ = ‖exp ((-s) • A) (exp (s • A) v)‖ := congrArg norm hv
      _ ≤ ‖exp ((-s) • A)‖ * ‖exp (s • A) v‖ := le_opNorm _ _
      _ ≤ K * ‖exp (s • A) v‖ := by gcongr
  have hg := hasDerivAt_inner_exp_smul_apply_of_isSymmetric A hS v
  have key := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (f := fun t : ℝ ↦ ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) (C := 2 * c / K ^ 2 * ‖v‖ ^ 2)
    (fun t ht ↦ ?_) 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  · simpa using key
  rw [interior_Icc] at ht
  rw [(hg t).deriv]
  have h₁ := hcS (exp (t • A) v)
  have h₂ : ‖v‖ ^ 2 ≤ K ^ 2 * ‖exp (t • A) v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg v) (hlow (Ioo_subset_Icc_self ht)) 2
  calc 2 * c / K ^ 2 * ‖v‖ ^ 2 ≤ 2 * c / K ^ 2 * (K ^ 2 * ‖exp (t • A) v‖ ^ 2) := by gcongr
    _ = 2 * (c * ‖exp (t • A) v‖ ^ 2) := by field_simp
    _ ≤ 2 * ⟪S (A (exp (t • A) v)), exp (t • A) v⟫_ℝ := by linarith

/-- The unit-time increment of the Lyapunov function at an arbitrary time of the orbit. -/
private theorem mul_norm_sq_le_inner_exp_add_one_sub {δ : ℝ}
    (hδ : ∀ v : E, δ * ‖v‖ ^ 2 ≤
      ⟪S (exp ((1 : ℝ) • A) v), exp ((1 : ℝ) • A) v⟫_ℝ - ⟪S v, v⟫_ℝ) (v : E) (t : ℝ) :
    δ * ‖exp (t • A) v‖ ^ 2 ≤ ⟪S (exp ((t + 1) • A) v), exp ((t + 1) • A) v⟫_ℝ -
      ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ := by
  rw [add_comm t 1, exp_add_smul_apply]
  exact hδ _

/-! ### Definiteness on the stable and unstable subspaces -/

/-- **A Lyapunov form is negative definite on the stable subspace.** -/
theorem inner_apply_self_neg_of_mem_stableSubspace (hS : (S : E →ₗ[ℝ] E).IsSymmetric)
    (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) {v : E} (hv : v ∈ A.stableSubspace)
    (hv0 : v ≠ 0) : ⟪S v, v⟫_ℝ < 0 := by
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  simpa only [comp_apply, innerSL_apply_apply] using
    apply_self_neg_of_mem_stableSubspace hB hAB hv hv0

/-- **A Lyapunov form is positive definite on the unstable subspace.** -/
theorem inner_apply_self_pos_of_mem_unstableSubspace (hS : (S : E →ₗ[ℝ] E).IsSymmetric)
    (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) {v : E}
    (hv : v ∈ A.unstableSubspace) (hv0 : v ≠ 0) : 0 < ⟪S v, v⟫_ℝ := by
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  simpa only [comp_apply, innerSL_apply_apply] using
    apply_self_pos_of_mem_unstableSubspace hB hAB hv hv0

/-! ### The stable subspace as a cone -/

/-- **The stable vectors are those whose forward orbit stays in the negative cone of a Lyapunov
form.** A vector `v` lies in the stable subspace of `A` exactly when
`⟪S w(t), w(t)⟫ ≤ 0` for all `t ≥ 0`, `w(t) = exp (t • A) v`. -/
theorem mem_stableSubspace_iff_forall_inner_nonpos (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c)
    (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) {v : E} :
    v ∈ A.stableSubspace ↔ ∀ t : ℝ, 0 ≤ t → ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ ≤ 0 := by
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_mul_norm_sq_le_inner_exp_sub hS hc hcS
  set g : ℝ → ℝ := fun t ↦ ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ
  have hmono : Monotone g := monotone_inner_exp_smul_apply hS hc hcS v
  constructor
  · -- The stable subspace is invariant, and the form is negative definite on it.
    intro hv t _
    rcases eq_or_ne (exp (t • A) v) 0 with h0 | h0
    · simp [h0]
    · exact (inner_apply_self_neg_of_mem_stableSubspace hS hc hcS
        (exp_smul_apply_mem_stableSubspace_iff.2 hv) h0).le
  · -- `g` is monotone and bounded above, so its unit-time increments tend to `0`; they
    -- dominate `δ ‖w(t)‖²`.
    intro hv
    have hbdd : BddAbove (range g) := ⟨0, by
      rintro _ ⟨t, rfl⟩
      rcases le_total 0 t with ht | ht
      · exact hv t ht
      · exact (hmono ht).trans (hv 0 le_rfl)⟩
    have hL := tendsto_atTop_ciSup hmono hbdd
    have hinc : Tendsto (fun t ↦ g (t + 1) - g t) atTop (𝓝 0) := by
      simpa using (hL.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hL
    have hsq : Tendsto (fun t : ℝ ↦ δ * ‖exp (t • A) v‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinc
        (fun t ↦ by positivity) fun t ↦ mul_norm_sq_le_inner_exp_add_one_sub hstep v t
    have hsq' : Tendsto (fun t : ℝ ↦ ‖exp (t • A) v‖ ^ 2) atTop (𝓝 0) := by
      simpa [hδ.ne'] using hsq.const_mul δ⁻¹
    have hnorm : Tendsto (fun t : ℝ ↦ ‖exp (t • A) v‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq'
    exact mem_stableSubspace.2 (tendsto_zero_iff_norm_tendsto_zero.2 hnorm)

/-- **The unstable vectors are those whose backward orbit stays in the positive cone of a
Lyapunov form.** A vector `v` lies in the unstable subspace of `A` exactly when
`0 ≤ ⟪S w(t), w(t)⟫` for all `t ≤ 0`, `w(t) = exp (t • A) v`. -/
theorem mem_unstableSubspace_iff_forall_inner_nonneg (hS : (S : E →ₗ[ℝ] E).IsSymmetric)
    (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) {v : E} :
    v ∈ A.unstableSubspace ↔ ∀ t : ℝ, t ≤ 0 → 0 ≤ ⟪S (exp (t • A) v), exp (t • A) v⟫_ℝ := by
  obtain ⟨hS', hcS'⟩ := isSymmetric_neg_and_forall_le_inner_neg_apply_neg_apply hS hcS
  rw [← stableSubspace_neg, mem_stableSubspace_iff_forall_inner_nonpos hS' hc hcS']
  have key (t : ℝ) : ⟪(-S) (exp (t • -A) v), exp (t • -A) v⟫_ℝ =
      -⟪S (exp ((-t) • A) v), exp ((-t) • A) v⟫_ℝ := by
    rw [smul_neg, ← neg_smul, neg_apply, inner_neg_left]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [key] using h (-t) (neg_nonneg.2 ht)
  · simpa [key] using h (-t) (neg_nonpos.2 ht)

end ContinuousLinearMap
