/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.IteratedCovariantDerivative
public import TauCeti.Topology.VectorBundle.Riemannian.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.FiberNorm
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative

/-!
# The norm of `C^{k,α}(V)` through the covariant derivatives as bounded operators

Let `V → M` be a smooth real vector bundle with a continuous fibre norm over a compact manifold
without boundary with a continuous Riemannian metric, let `∇ᵀ` and `∇` be smooth connections on `TM`
and `V`, and let `α ≤ 1`. This file bounds the finite-chart norms of Hölder spaces
(`TauCeti.HolderSection`) by the supremum of the fibre norms of lower-order derivatives and the norm
of a covariant derivative, for the bounded operators
`CovariantDerivative.totalCovariantDerivativeHolderL` and
`CovariantDerivative.iteratedCovariantDerivativeHolderL`.

The first estimate holds for every section of `Mult^j(TM, V)`, which need not be a covariant
derivative of a section of `V`. The characterization of `C^{k,α}(V)` and of its norm by parallel
transport of the `k`-th covariant derivative is in
`TauCeti/Geometry/Manifold/VectorBundle/Holder/IteratedCovariantDerivative.lean`.

## Main results

* `CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL`: the norm of a
  `C^{k+1,α}` tensor field is bounded by its supremum norm plus the norm of its total covariant
  derivative in `C^{k,α}`.
* `CovariantDerivative.exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL`: the norm
  of `C^{k+j,α}(V)` is bounded by the supremum norms of `u, ∇u, …, ∇ʲ⁻¹u` plus the norm of `∇ʲu` in
  `C^{k,α}`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Chapter 2, for
  function spaces on Riemannian manifolds defined through covariant derivatives.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for total covariant derivatives and parallel transport.
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas CovariantDerivative
open scoped Manifold ContDiff NNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContinuousFiberNorm F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  {A : FiniteBundleAtlas E M F V} {j k m : ℕ} {α : ℝ≥0}

namespace CovariantDerivative

/-! ### Descending through covariant derivatives -/

/-- The case of an atlas with convex chart images of
`CovariantDerivative.exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL`. -/
private theorem exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α) (S : ℝ≥0),
      (∀ x, ‖HolderSection.toSection w x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖totalCovariantDerivativeHolderL covT cov hα w‖) := by
  have := A.t2Space
  have hcov := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  have hconv' : ∀ i, Convex ℝ ((A.tangentMultilinear j).image i : Set E) :=
    fun i : Fin A.n ↦ by simpa only [image_tangentMultilinear] using hconv i
  obtain ⟨C, hC⟩ := hcov.exists_norm_le_mul_add_norm_holderL hs.contMDiff
    (A.tangentMultilinear j) hconv' hα
  obtain ⟨c, hc⟩ := exists_norm_coord_chart_le_and_norm_le
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (A.tangentMultilinear j)
  refine ⟨C * (c + 1), fun w S hS ↦ ?_⟩
  have h := (norm_eq_norm_totalCovariantDerivativeHolderL covT cov hα w _
    (hcov.toSection_holderL hs.contMDiff (A.tangentMultilinear j) hconv' hα w)).le
  refine (hC w (c * S) (by positivity) fun i y hy ↦ ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := (A.tangentMultilinear j).mem_image.1 hy
    exact ((hc _ i x hx).1).trans (by gcongr; exact hS x)
  · push_cast
    rw [mul_assoc]
    gcongr
    refine (add_le_add_right h _).trans ?_
    have h₁ : 0 ≤ (c : ℝ) * ‖totalCovariantDerivativeHolderL covT cov hα w‖ := by positivity
    linarith [S.coe_nonneg]

/-- **One descending step.** For smooth connections and `α ≤ 1` there is `C` with
`‖w‖_{C^{k+1,α}} ≤ C (S + ‖∇w‖_{C^{k,α}})` for every `C^{k+1,α}` section `w` of `Mult^j(TM, V)` with
`‖w x‖ ≤ S` for all `x`, where `∇w` is the total covariant derivative. -/
theorem exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection (A.tangentMultilinear j) (k + 1) α) (S : ℝ≥0),
      (∀ x, ‖HolderSection.toSection w x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖totalCovariantDerivativeHolderL covT cov hα w‖) := by
  -- Pass to an atlas with convex chart images, which leaves the underlying sections unchanged.
  have := A.t2Space
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨B, hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : ℕ∞ω) + 1 ≤ ∞ := mod_cast le_top
  obtain ⟨C, hC⟩ := exists_norm_le_mul_add_norm_totalCovariantDerivativeHolderL_of_convex
    (j := j) (k := k) covT cov hconv hα
  obtain ⟨D, hD⟩ := HolderSection.exists_norm_atlasEquiv_le (A := A.tangentMultilinear j)
    (B := B.tangentMultilinear j) (k := k + 1) hα (hn (k + 1))
  obtain ⟨D', hD'⟩ := HolderSection.exists_norm_atlasEquiv_le (A := A.tangentMultilinear (j + 1))
    (B := B.tangentMultilinear (j + 1)) (k := k) hα (hn k)
  refine ⟨D.toNNReal * C * (1 + D'.toNNReal), fun w S hS ↦ ?_⟩
  set w' := HolderSection.atlasEquiv (A.tangentMultilinear j) (B.tangentMultilinear j) (k + 1) α hα
    (hn (k + 1)) w
  have hw' : totalCovariantDerivativeHolderL covT cov hα w' =
      HolderSection.atlasEquiv (A.tangentMultilinear (j + 1)) (B.tangentMultilinear (j + 1)) k α hα
        (hn k) (totalCovariantDerivativeHolderL covT cov hα w) :=
    HolderSection.ext (by simp [w'])
  have h₁ := hC w' S (by simpa [w'] using hS)
  have h₂ := (hD' (totalCovariantDerivativeHolderL covT cov hα w)).1
  rw [← hw'] at h₂
  set N := ‖totalCovariantDerivativeHolderL covT cov hα w‖
  calc ‖w‖ ≤ D.toNNReal * ‖w'‖ := (hD w).2.trans (by gcongr; exact D.le_coe_toNNReal)
    _ ≤ D.toNNReal * (C * (S + D'.toNNReal * N)) := by
      gcongr
      refine h₁.trans ?_
      gcongr
      exact h₂.trans (by gcongr; exact D'.le_coe_toNNReal)
    _ ≤ D.toNNReal * (C * ((1 + D'.toNNReal) * (S + N))) := by
      gcongr
      have h₃ : 0 ≤ (D'.toNNReal : ℝ) * S := by positivity
      linarith [norm_nonneg (totalCovariantDerivativeHolderL covT cov hα w)]
    _ = _ := by push_cast; ring

/-- **The norm of `C^{k+j,α}(V)` through the `j`-th covariant derivative.** For smooth connections,
`α ≤ 1` and `m = k + j` there is `C` with `‖w‖_{C^{m,α}} ≤ C (S + ‖∇ʲw‖_{C^{k,α}})` for every
`w ∈ C^{m,α}(V)` whose covariant derivatives `∇ⁱw` of orders `i < j` are bounded by `S`. This is
`TauCeti.HolderSection.exists_norm_le_mul_add_of_toSection_eq_iteratedCovariantDerivative` for the
bounded operator `∇ʲ`. -/
theorem exists_norm_le_mul_add_norm_iteratedCovariantDerivativeHolderL (hα : α ≤ 1)
    (hm : m = k + j) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A m α) (S : ℝ≥0),
      (∀ i < j, ∀ x, ‖iteratedCovariantDerivative covT cov i (HolderSection.toSection w) x‖ ≤ S) →
        ‖w‖ ≤ C * (S + ‖iteratedCovariantDerivativeHolderL covT cov hα hm w‖) :=
  let ⟨C, hC⟩ := HolderSection.exists_norm_le_mul_add_of_toSection_eq_iteratedCovariantDerivative
    (A := A) hα covT cov hm
  ⟨C, fun w S hS ↦ hC w _ S (toSection_iteratedCovariantDerivativeHolderL covT cov hα hm w)
    S.coe_nonneg hS⟩

end CovariantDerivative
