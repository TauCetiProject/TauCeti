/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Analysis.Convex.Cone.Extension

/-!
# The convex set with a given sublinear support function

For a function `N` on a real inner product space, consider the set `{x | ∀ u, ⟪x, u⟫ ≤ N u}` of
points whose inner products are bounded by `N`. It is always convex and closed, and in finite
dimension compact. In a real Hilbert space, if `N` is subadditive, positively homogeneous and
bounded above near `0`, then `N` is the support function of this set: this is the Hahn–Banach
theorem in its sublinear form, combined with the Riesz representation.

## Main results

* `Set.convex_setOf_forall_inner_le`, `Set.isClosed_setOf_forall_inner_le`: the set is convex and
  closed;
* `Set.isCompact_setOf_forall_inner_le`: in finite dimension it is compact;
* `Set.exists_forall_inner_le_and_inner_eq`: in a real Hilbert space, for `N` sublinear and
  bounded above near `0`, every value `N u` is attained as `⟪x, u⟫` by a point `x` of the set;
* `Set.realSupportFunction_setOf_forall_inner_le`: under the same hypotheses, `N` is the support
  function of the set.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace Topology

namespace Set

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of points whose inner products are bounded by a function `N` is convex. -/
theorem convex_setOf_forall_inner_le (N : E → ℝ) : Convex ℝ {x : E | ∀ u, ⟪x, u⟫ ≤ N u} := by
  rw [ofPred_forall]
  exact convex_iInter fun u ↦ convex_halfSpace_le
    ⟨fun x y ↦ inner_add_left x y u, fun c x ↦ real_inner_smul_left x u c⟩ _

/-- The set of points whose inner products are bounded by a function `N` is closed. -/
theorem isClosed_setOf_forall_inner_le (N : E → ℝ) : IsClosed {x : E | ∀ u, ⟪x, u⟫ ≤ N u} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun u ↦ isClosed_le (by fun_prop) continuous_const

end Seminormed

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In finite dimension the set of points whose inner products are bounded by a function `N` is
compact. -/
theorem isCompact_setOf_forall_inner_le [FiniteDimensional ℝ H] (N : H → ℝ) :
    IsCompact {x : H | ∀ u, ⟪x, u⟫ ≤ N u} := by
  have : ProperSpace H := FiniteDimensional.proper_real H
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_setOf_forall_inner_le N) ?_
  -- the coordinates in an orthonormal basis are bounded
  let b := stdOrthonormalBasis ℝ H
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i, max (N (b i)) (N (-b i)), fun x hx ↦ ?_⟩
  calc ‖x‖ = ‖∑ i, ⟪b i, x⟫ • b i‖ := by rw [b.sum_repr' x]
    _ ≤ ∑ i, ‖⟪b i, x⟫ • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, max (N (b i)) (N (-b i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, real_inner_comm, abs_le']
      refine ⟨(hx _).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
      simpa using hx (-b i)

variable [CompleteSpace H] {N : H → ℝ}

/-- A sublinear function `N` on a real Hilbert space that is bounded above near `0` attains its
value at `u` as the inner product with a point whose inner products are all bounded by `N`. -/
theorem exists_forall_inner_le_and_inner_eq (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y) {C : ℝ} (hC : ∀ᶠ x in 𝓝 0, N x ≤ C) (u : H) :
    ∃ x : H, (∀ v, ⟪x, v⟫ ≤ N v) ∧ ⟪x, u⟫ = N u := by
  obtain ⟨g, hg, hgu⟩ :=
    TauCeti.exists_continuousLinearMap_le_sublinear_apply_eq N N_hom N_add hC u
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, fun v ↦ ?_, ?_⟩
  · simpa using hg v
  · simpa using hgu

/-- **A sublinear function is a support function.** In a real Hilbert space, a subadditive and
positively homogeneous function `N` that is bounded above near `0` is the support function of the
closed convex set `{x | ∀ u, ⟪x, u⟫ ≤ N u}`. -/
theorem realSupportFunction_setOf_forall_inner_le
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y) {C : ℝ} (hC : ∀ᶠ x in 𝓝 0, N x ≤ C) :
    realSupportFunction {x : H | ∀ u, ⟪x, u⟫ ≤ N u} = N := by
  funext u
  have hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' {x : H | ∀ u, ⟪x, u⟫ ≤ N u}) :=
    ⟨N u, forall_mem_image.2 fun _ hx ↦ hx u⟩
  obtain ⟨x, hx, hxu⟩ := exists_forall_inner_le_and_inner_eq N_hom N_add hC u
  exact le_antisymm ((realSupportFunction_le_iff ⟨x, hx⟩ hb).2 fun _ hy ↦ hy u)
    (hxu.ge.trans (le_realSupportFunction hx hb))

end Hilbert

end Set
