/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

/-!
# Estimable functionals of least-squares solutions

For a design `X`, a parameter functional `b ↦ ⟪c, b⟫` is estimable if it depends only on the
mean `X b`. In finite dimensions this amounts to `c` lying in the range of the adjoint of `X`.
Equivalently, the functional has the same value at every least-squares solution for a given
observation. This value can be evaluated on the fitted observation, or by pairing the observation
with an observation-space coefficient projected onto the range of the design.

Every parameter functional is estimable exactly when the design is injective, by
`LinearMap.orthogonal_ker`, `Submodule.orthogonal_eq_top_iff`, and `LinearMap.ker_eq_bot`.

## Main results

* `LinearMap.IsLeastSquares.mem_orthogonal_ker_iff_forall_inner_eq` characterizes the
  functionals that agree with the value at a given least-squares solution.
* `LinearMap.mem_range_adjoint_iff_forall_isLeastSquares` characterizes estimability by
  agreement across all least-squares solutions in finite dimensions.
* `LinearMap.mem_range_adjoint_iff_exists_inner_apply_eq` characterizes estimability by
  representation as an inner product on the mean space.
* `LinearMap.IsLeastSquares.inner_adjoint_eq_inner_starProjection` evaluates an estimable
  functional using a projected observation-space coefficient.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {X : E →ₗ[𝕜] F} {y : F} {b c : E}

/-- Given a least-squares solution `b`, the functional `b' ↦ ⟪c, b'⟫` agrees with its value at `b`
on all least-squares solutions precisely when `c` is orthogonal to the kernel of the design. -/
theorem IsLeastSquares.mem_orthogonal_ker_iff_forall_inner_eq (hb : X.IsLeastSquares y b) :
    c ∈ X.kerᗮ ↔ ∀ b', X.IsLeastSquares y b' → ⟪c, b'⟫_𝕜 = ⟪c, b⟫_𝕜 := by
  constructor
  · intro hc b' hb'
    rw [← sub_eq_zero, ← inner_sub_right]
    exact Submodule.inner_left_of_mem_orthogonal (hb.isLeastSquares_iff_sub_mem_ker.mp hb') hc
  · intro h
    refine (X.ker.mem_orthogonal' c).mpr fun k hk ↦ ?_
    have hbk : X.IsLeastSquares y (k + b) :=
      hb.isLeastSquares_iff_sub_mem_ker.mpr (by simpa only [add_sub_cancel_right] using hk)
    exact add_right_cancel (by simpa only [inner_add_right, zero_add] using h (k + b) hbk)

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- A parameter functional is estimable precisely when it takes the same value at all
least-squares solutions for a given observation. -/
theorem mem_range_adjoint_iff_forall_isLeastSquares (X : E →ₗ[𝕜] F) (y : F) (c : E) :
    c ∈ X.adjoint.range ↔
      ∀ b b', X.IsLeastSquares y b → X.IsLeastSquares y b' → ⟪c, b⟫_𝕜 = ⟪c, b'⟫_𝕜 := by
  rw [← X.orthogonal_ker]
  refine ⟨fun hc b b' hb hb' ↦ (hb'.mem_orthogonal_ker_iff_forall_inner_eq.mp hc) b hb, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := X.exists_isLeastSquares y
  exact hb.mem_orthogonal_ker_iff_forall_inner_eq.mpr fun b' hb' ↦ h b' b hb' hb

/-- A parameter functional is estimable precisely when it can be represented as an inner
product against the mean `X β` for every parameter vector `β`. -/
theorem mem_range_adjoint_iff_exists_inner_apply_eq (X : E →ₗ[𝕜] F) (c : E) :
    c ∈ X.adjoint.range ↔ ∃ a : F, ∀ β : E, ⟪a, X β⟫_𝕜 = ⟪c, β⟫_𝕜 := by
  simp only [LinearMap.mem_range, ← X.adjoint_inner_left, ← ext_iff_inner_right 𝕜]

/-- An estimable functional with parameter coefficient `X.adjoint a` is evaluated at a
least-squares solution by pairing `y` with the projection of `a` onto the range of `X`. -/
theorem IsLeastSquares.inner_adjoint_eq_inner_starProjection (hb : X.IsLeastSquares y b)
    (a : F) : ⟪X.adjoint a, b⟫_𝕜 = ⟪X.range.starProjection a, y⟫_𝕜 := by
  rw [adjoint_inner_left, isLeastSquares_iff_apply_eq_starProjection.mp hb,
    X.range.inner_starProjection_left_eq_right]

end LinearMap
