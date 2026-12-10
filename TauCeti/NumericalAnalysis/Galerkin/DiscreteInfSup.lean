/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# The discrete inf-sup condition

Let `A : V →L[𝕜] StrongDual 𝕜 W` be a bounded bilinear form, `A v w = a(v, w)`, and let
`X ≤ V` (the trial space) and `Y ≤ W` (the test space) be subspaces. The Galerkin, or
Petrov–Galerkin, approximation of `A u = ℓ` asks for `u_h ∈ X` with `a(u_h, w) = ℓ(w)` for
every `w ∈ Y`, that is `(A u_h).comp Y.subtypeL = ℓ.comp Y.subtypeL`. The relevant operator is
`v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆`, and the norm of `(A v).comp Y.subtypeL` is the
supremum of `|a(v, w)| / ‖w‖` over nonzero `w ∈ Y` when `Y` is nontrivial.
For the zero test space this norm is zero. The *discrete inf-sup condition* with constant `α`
is `α ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` for every `v ∈ X`.

## Main results

* `ContinuousLinearMap.injective_restrict_iff`: for finite-dimensional `X`, the discrete operator
  is injective if and only if the discrete inf-sup condition holds with some `α > 0`.
* `ContinuousLinearMap.sub_mul_norm_le_norm_starProjection_of_le_re_inner`: a test operator
  gives a discrete inf-sup bound on a real or complex inner product space.
* `ContinuousLinearMap.bijective_restrict_iff`: for finite-dimensional `X` and `Y`, the discrete
  problem is uniquely solvable for all data if and only if `X` and `Y` have the same dimension and
  the discrete inf-sup condition holds with some `α > 0`.
* `ContinuousLinearMap.infSup_restrict_of_coercive`: a coercive form satisfies the discrete
  inf-sup condition on every subspace `X`, with `Y = X` and the coercivity constant.
* `ContinuousLinearMap.infSup_restrict_of_fortin`: **Fortin's criterion**. If `A` satisfies the
  inf-sup condition with constant `α` on `X` and `P : W → Y` preserves `a(v, ·)` for `v ∈ X`
  with `γ ‖P w‖ ≤ ‖w‖`, the discrete bound holds for arbitrary `γ` and gives a positive
  inf-sup constant `γ α` when `γ > 0`. No linearity of `P` is needed.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 26.6 (discrete well-posedness), Example 26.4 (coercive forms)
  and Lemma 26.9 (i) (Fortin's criterion).
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, Proposition 5.4.2.
-/

public section

open Function Module

namespace ContinuousLinearMap

section CompleteField

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Injectivity is the discrete inf-sup condition.** For a finite-dimensional trial space
`X ≤ V`, the discrete operator `v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆` is injective if and
only if the discrete inf-sup condition holds with some `α > 0`. -/
theorem injective_restrict_iff (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) [FiniteDimensional 𝕜 X] :
    Injective (fun v : X ↦ (A v).comp Y.subtypeL) ↔
      ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
  -- The discrete operator, bundled as a linear map.
  let T : X →ₗ[𝕜] StrongDual 𝕜 Y :=
    (precomp 𝕜 Y.subtypeL ∘L A ∘L X.subtypeL : X →L[𝕜] StrongDual 𝕜 Y)
  have hTv (v : X) : T v = (A v).comp Y.subtypeL := by simp [T]
  simp_rw [← hTv, ← antilipschitzWith_iff_exists_mul_le_norm]
  rw [T.injective_iff_antilipschitz]
  exact ⟨fun ⟨K, _, hK⟩ ↦ ⟨K, hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨K + 1, by positivity, fun x y ↦ (hK x y).trans (by gcongr; simp)⟩⟩

/-- **Discrete well-posedness.** For finite-dimensional subspaces `X ≤ V` and `Y ≤ W`, the
discrete operator `v ↦ (A v).comp Y.subtypeL` from `X` to `Y⋆` is bijective if and only if
`finrank X = finrank Y` and the discrete inf-sup condition holds with some `α > 0`. -/
theorem bijective_restrict_iff (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] :
    Bijective (fun v : X ↦ (A v).comp Y.subtypeL) ↔
      finrank 𝕜 X = finrank 𝕜 Y ∧ ∃ α > 0, ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
  -- The discrete operator, bundled as a linear map.
  let T : X →ₗ[𝕜] StrongDual 𝕜 Y :=
    (precomp 𝕜 Y.subtypeL ∘L A ∘L X.subtypeL : X →L[𝕜] StrongDual 𝕜 Y)
  have hT : (fun v : X ↦ (A v).comp Y.subtypeL) = T := funext fun v ↦ by simp [T]
  have hdim : finrank 𝕜 (StrongDual 𝕜 Y) = finrank 𝕜 Y :=
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := Y) (F' := 𝕜)).symm.finrank_eq.trans
      Subspace.dual_finrank_eq
  -- In finite dimension, injectivity of `T` is the discrete inf-sup condition.
  rw [← injective_restrict_iff, hT]
  refine ⟨fun h ↦ ⟨(LinearEquiv.ofBijective T h).finrank_eq.trans hdim, h.1⟩,
    fun ⟨hd, h⟩ ↦ ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hd.trans hdim.symm)).1 h⟩⟩

end CompleteField

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **Fortin's criterion.** Let `A` satisfy the inf-sup condition `α ‖v‖ ≤ ‖A v‖` on the trial
space `X`, with `α > 0`, and let `P : W → Y` be a Fortin operator: `A v (P w) = A v w` for
`v ∈ X` and `γ ‖P w‖ ≤ ‖w‖`. The discrete bound holds for arbitrary `γ` and yields a positive
inf-sup constant `γ α` when `γ > 0`. The map `P` need not be linear. -/
theorem infSup_restrict_of_fortin (A : V →L[𝕜] StrongDual 𝕜 W) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 W) (P : W → Y) {α γ : ℝ} (hα : 0 < α)
    (hA : ∀ v : X, α * ‖v‖ ≤ ‖A v‖) (hP : ∀ w, γ * ‖P w‖ ≤ ‖w‖)
    (hfortin : ∀ (v : X) (w : W), A v (P w) = A v w) :
    ∀ v : X, γ * α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖ := by
  intro v
  rcases le_or_gt γ 0 with hγ | hγ
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hγ hα.le)
      (norm_nonneg v)).trans (norm_nonneg _)
  -- `|a(v, w)| = |a(v, P w)| ≤ ‖(A v)|_Y‖ ‖P w‖ ≤ ‖(A v)|_Y‖ ‖w‖ / γ`, so `γ ‖A v‖ ≤ ‖(A v)|_Y‖`.
  have hbound : ‖A v‖ ≤ ‖(A v).comp Y.subtypeL‖ / γ := by
    refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hPw : ‖P w‖ ≤ ‖w‖ / γ := by rw [le_div_iff₀' hγ]; exact hP w
    calc ‖A v w‖ = ‖(A v).comp Y.subtypeL (P w)‖ := by
          rw [comp_apply, Submodule.subtypeL_apply, hfortin]
      _ ≤ ‖(A v).comp Y.subtypeL‖ * ‖P w‖ := le_opNorm _ _
      _ ≤ ‖(A v).comp Y.subtypeL‖ * (‖w‖ / γ) := by gcongr
      _ = ‖(A v).comp Y.subtypeL‖ / γ * ‖w‖ := by ring
  calc γ * α * ‖v‖ = γ * (α * ‖v‖) := by ring
    _ ≤ γ * ‖A v‖ := by gcongr; exact hA v
    _ ≤ ‖(A v).comp Y.subtypeL‖ := by rwa [le_div_iff₀' hγ] at hbound

end Field

section Real

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Coercivity passes to subspaces.** If `α ‖v‖ ^ 2 ≤ B v v` for every `v`, then on every
subspace `X` the discrete inf-sup condition holds with the same constant and test space `Y = X`:
`α ‖v‖ ≤ ‖(B v).comp X.subtypeL‖` for `v ∈ X`. -/
theorem infSup_restrict_of_coercive (B : V →L[ℝ] StrongDual ℝ V) (X : Submodule ℝ V) {α : ℝ}
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    ∀ v : X, α * ‖v‖ ≤ ‖(B v).comp X.subtypeL‖ := fun v ↦
  mul_norm_le_norm_of_mul_sq_le (by simpa using hB v)

end Real

section InnerProductSpace

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **A discrete inf-sup bound from a test operator.** Let `α ‖v‖² ≤ re ⟪v - C v, B v⟫` for all
`v`, and let `P` be the orthogonal projection onto a subspace `X`. Then for `v ∈ X`,
`(α - ‖(P - 1) C‖ ‖B‖) ‖v‖ ≤ ‖1 - C‖ ‖P B v‖`. -/
theorem sub_mul_norm_le_norm_starProjection_of_le_re_inner (B C : H →L[𝕜] H)
    (X : Submodule 𝕜 H) [X.HasOrthogonalProjection] {α : ℝ}
    (hC : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v - C v, B v⟫_𝕜) {v : H} (hv : v ∈ X) :
    (α - ‖(X.starProjection - 1) ∘L C‖ * ‖B‖) * ‖v‖ ≤ ‖1 - C‖ * ‖X.starProjection (B v)‖ := by
  -- The projected test vector differs from `v - C v` by `((P - 1) ∘L C) v`.
  have hsplit : v - C v = X.starProjection (v - C v) + ((X.starProjection - 1) ∘L C) v := by
    simp [Submodule.starProjection_eq_self_iff.2 hv]
  have h1 : RCLike.re ⟪X.starProjection (v - C v), B v⟫_𝕜 ≤
      ‖1 - C‖ * ‖v‖ * ‖X.starProjection (B v)‖ := by
    rw [Submodule.inner_starProjection_left_eq_right]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr
    exact (1 - C).le_opNorm v
  have h2 : RCLike.re ⟪((X.starProjection - 1) ∘L C) v, B v⟫_𝕜 ≤
      ‖(X.starProjection - 1) ∘L C‖ * ‖v‖ * (‖B‖ * ‖v‖) := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr <;> exact le_opNorm _ _
  have h := hC v
  rw [hsplit, inner_add_left, map_add] at h
  rcases (norm_nonneg v).eq_or_lt with hv0 | hv0
  · rw [← hv0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ hv0
    linarith

end InnerProductSpace

end ContinuousLinearMap
