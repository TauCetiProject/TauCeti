/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Norming functionals for a continuous seminorm

Let `p` be a continuous seminorm on a topological vector space `E` over `𝕜 = ℝ` or `ℂ`. The
Hahn–Banach theorem gives, for every `x : E`, a continuous linear functional `φ` with `φ x = p x`
and `‖φ y‖ ≤ p y` for all `y`. This is the counterpart for seminorms of Mathlib's
`exists_dual_vector''`. The space `E` need be neither locally convex nor Hausdorff: the
functional is continuous because `p` is.

## Main results

* `Seminorm.exists_strongDual_apply_eq`: the functional `φ`.
-/

public section

open Submodule

/-- **Hahn–Banach theorem**, norming functionals. For a continuous seminorm `p` on a topological
vector space over `ℝ` or `ℂ` and a vector `x`, there is a continuous linear functional that is
dominated by `p` and takes the value `p x` at `x`. -/
theorem Seminorm.exists_strongDual_apply_eq {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E} (hp : Continuous p) (x : E) :
    ∃ φ : StrongDual 𝕜 E, φ x = (p x : 𝕜) ∧ ∀ y, ‖φ y‖ ≤ p y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, fun y ↦ by simp⟩
  -- On the line through `x` the functional is `c • x ↦ c * p x`.
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm (𝕜 ∙ x)
    ((p x : 𝕜) • (LinearEquiv.coord 𝕜 E x hx : (𝕜 ∙ x) →ₗ[𝕜] 𝕜)) (p := p) fun y ↦ by
      conv_rhs => rw [← LinearEquiv.coord_apply_smul 𝕜 E x hx y, map_smul_eq_mul]
      rw [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p x), mul_comm]
  refine ⟨⟨g, TauCeti.continuous_of_norm_sub_le_seminorm continuous_id hp fun y z ↦ ?_⟩, ?_, hgp⟩
  · simpa using hgp (y - z)
  · simpa [LinearEquiv.coord_self, RCLike.real_smul_eq_coe_mul] using
      hg ⟨x, mem_span_singleton_self x⟩
