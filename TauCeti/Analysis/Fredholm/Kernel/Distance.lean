/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The distance to the kernel of a Fredholm operator

A Fredholm operator `T` between normed spaces over a complete field controls the distance to its
kernel: every `x` lies within `K * ‖T x‖` of `ker T`, for a constant `K` independent of `x`
(`ContinuousLinearMap.IsFredholm.exists_mem_ker_norm_sub_le`).

For a closed-range operator between Banach spaces with complemented kernel this is
`ContinuousLinearMap.exists_projection_norm_le`, a consequence of the open mapping theorem. A
Fredholm operator restricts to an isomorphism between closed subspaces of finite codimension
(`ContinuousLinearMap.IsFredholm.nonempty_fredholmPackage`), and this needs no completeness of `E`
or `F`, so neither does the estimate here.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every vector `x` lies within a constant times `‖T x‖` of the kernel of a Fredholm operator `T`.
Unlike `ContinuousLinearMap.exists_projection_norm_le`, this does not need `E` or `F` to be
complete. -/
theorem IsFredholm.exists_mem_ker_norm_sub_le {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    ∃ K ≥ 0, ∀ x, ∃ k ∈ T.ker, ‖x - k‖ ≤ K * ‖T x‖ := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  obtain ⟨K, hK₀, hK⟩ :=
    (pkg.equiv.symm : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁).isBoundedLinearMap.bound
  refine ⟨K, hK₀.le, fun x ↦ ⟨x - pkg.decDom.proj x, ?_, ?_⟩⟩
  · rw [pkg.ker_eq, FredholmDecomposition.proj]
    have h := Submodule.projection_add_projection_eq_self pkg.decDom.isTopCompl.isCompl x
    rw [← eq_sub_iff_add_eq'] at h
    exact h ▸ Submodule.projection_apply_mem _ x
  · have h : T x = (pkg.equiv (pkg.decDom.proj x) : F) := congr($(pkg.eq_equiv) x)
    rw [sub_sub_cancel, h, Submodule.norm_coe, Submodule.norm_coe]
    simpa using hK (pkg.equiv (pkg.decDom.proj x))

end ContinuousLinearMap
