/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Geometry.Manifold.NormalForm.Submersion
import TauCeti.Geometry.Manifold.NormalForm.Theorem
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Checks of the submersion theorem on Banach manifolds

* **A projection.** `(x, y) ↦ x` on `ℝ²` is a submersion with complement `ℝ`, and is not an
  immersion at any point.
* **The squared norm.** On a real Hilbert space, `x ↦ ‖x‖²` is a submersion at `x` exactly when
  `x ≠ 0`, and the complement there is the orthogonal complement of the line through `x`.
* **Invertible derivative.** When the derivative is invertible, the kernel and the cokernel of the
  normal form are trivial, and the normal-form charts exhibit the map as a local diffeomorphism.
  This recovers the inverse function theorem `TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq` on
  boundaryless models.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Proposition 3.3(1).
-/

public section

open Function Manifold Set
open scoped Manifold InnerProductSpace

namespace TauCeti.Examples.Submersion

variable {n : WithTop ℕ∞}

/-! ### The first projection of the plane -/

/-- The projection `(x, y) ↦ x` of `ℝ²` is a submersion with complement `ℝ`. -/
theorem isSubmersionOfComplement_fst :
    IsSubmersionOfComplement ℝ 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n (Prod.fst : ℝ × ℝ → ℝ) := by
  refine isSubmersionOfComplement_iff.2 fun p ↦ IsSubmersionAtOfComplement.of_le (m := ⊤)
    ((contDiff_fst.contDiffOn.isSubmersionAtOfComplement_iff isOpen_univ (mem_univ p) le_top).2 ?_)
    le_top
  rw [fderiv_fst]
  -- The kernel is `{0} × ℝ`, to which `y ↦ (0, y)` is an isomorphism from `ℝ`.
  let K := (ContinuousLinearMap.fst ℝ ℝ ℝ).ker
  let L : ℝ →L[ℝ] K := (ContinuousLinearMap.inr ℝ ℝ ℝ).codRestrict K fun y ↦ by simp [K]
  have hL (y : ℝ) : (L y : ℝ × ℝ) = (0, y) := ContinuousLinearMap.coe_codRestrict_apply _ _ _ y
  refine ⟨.fst, ⟨.ofContinuousLinearMap L (.snd ℝ ℝ ℝ ∘L K.subtypeL) ?_ ?_⟩⟩
  · refine ContinuousLinearMap.ext fun ⟨⟨a, b⟩, h⟩ ↦ Subtype.ext ?_
    have h : a = 0 := by simpa [K] using h
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, hL, h]
  · refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, hL]

/-- The projection `(x, y) ↦ x` of `ℝ²` is not an immersion at any point: the charts of an
immersion would give a linear embedding of `ℝ²` into `ℝ`. -/
theorem not_isImmersionAt_fst (p : ℝ × ℝ) :
    ¬ IsImmersionAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n (Prod.fst : ℝ × ℝ → ℝ) p := fun h ↦ by
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := h.equiv.toLinearMap ∘ₗ LinearMap.inl ℝ (ℝ × ℝ) h.complement)
    (h.equiv.injective.comp LinearMap.inl_injective)
  norm_num [Module.finrank_prod] at hle

/-! ### The squared norm of a Hilbert space -/

section NormSq

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {x : V}

/-- On a real Hilbert space, `x ↦ ‖x‖²` is a submersion at every `x ≠ 0`, with complement the
orthogonal complement of the line through `x`: its derivative `2⟪x, ·⟫` is surjective with this
kernel. -/
theorem isSubmersionAtOfComplement_norm_sq (hx : x ≠ 0) :
    IsSubmersionAtOfComplement (ℝ ∙ x)ᗮ 𝓘(ℝ, V) 𝓘(ℝ) n (fun y : V ↦ ‖y‖ ^ 2) x := by
  refine IsSubmersionAtOfComplement.of_le (m := ⊤)
    (((contDiff_norm_sq ℝ).contDiffOn.isSubmersionAtOfComplement_iff isOpen_univ
      (mem_univ x) le_top).2 ?_) le_top
  rw [fderiv_norm_sq_apply]
  refine ⟨.of_surjective_of_finiteDimensional fun c ↦ ⟨(c / (2 * ‖x‖ ^ 2)) • x, ?_⟩,
    ⟨.ofEq _ _ ?_⟩⟩
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp
    field_simp
  · ext v
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- On a real Hilbert space, `x ↦ ‖x‖²` is a submersion at `x` exactly when `x ≠ 0`. At `0` it is
not open, since it takes no negative values. -/
theorem isSubmersionAt_norm_sq_iff :
    IsSubmersionAt 𝓘(ℝ, V) 𝓘(ℝ) n (fun y : V ↦ ‖y‖ ^ 2) x ↔ x ≠ 0 := by
  refine ⟨?_, fun hx ↦ (isSubmersionAtOfComplement_norm_sq hx).isSubmersionAt⟩
  rintro h rfl
  obtain ⟨U, hU, h0, hopen⟩ := h.exists_isOpen_forall_isOpen_image
  have hmem : (fun y : V ↦ ‖y‖ ^ 2) '' U ∈ nhds (0 : ℝ) :=
    (hopen U subset_rfl hU).mem_nhds ⟨0, h0, by simp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨y, -, hy⟩ := hball hneg
  beta_reduce at hy
  linarith [sq_nonneg ‖y‖, hy]

end NormSq

/-! ### Invertible derivative -/

/-- The inverse function theorem on manifolds with boundaryless models, from normal-form charts. -/
example {𝕜 E E' H G M N : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).IsInvertible) : IsLocalDiffeomorphAt I J n f x := by
  have hker : (mfderiv I J f x).ker = ⊥ := LinearMap.ker_eq_bot.2 hT.injective
  have hrange : (mfderiv I J f x).range = ⊤ := LinearMap.range_eq_top.2 hT.surjective
  obtain ⟨h, -, -, hlin, -, -⟩ := hf.exists_normalFormAt hs hx hn hT.hasGeneralizedInverse
    (C := ⊤) (Q := ⊥) (hker ▸ Submodule.isTopCompl_bot_top) (hrange ▸ Submodule.isTopCompl_bot_top)
  exact h.isLocalDiffeomorphAt (hlin ▸ hT)

end TauCeti.Examples.Submersion
