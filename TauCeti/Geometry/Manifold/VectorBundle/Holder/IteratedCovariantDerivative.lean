/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.CovariantDerivative

/-!
# Iterated covariant derivatives of Hölder sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre over a compact
manifold without boundary modelled on `E`, and let `∇ᵀ` and `∇` be smooth connections on `TM` and
`V`. The `j`-th covariant derivative `∇ʲs` of a section `s` of `V`
(`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle `Mult^j(TM, V)` of
`V`-valued covariant tensors of rank `j`, which is read in the charts of the atlas
`TauCeti.FiniteBundleAtlas.tangentMultilinear` on the charts of an atlas of `V`. This file shows
that for `α ≤ 1` it maps sections of class `C^{k+j,α}` to sections of class `C^{k,α}`
(`CovariantDerivative.memHolderSection_iteratedCovariantDerivative`).

The step from `∇ʲs` to `∇ʲ⁺¹s` is the total covariant derivative
`(∇B)(u₀, u₁, …, u_j) = (∇_{u₀} B)(u₁, …, u_j)`. In each chart it is read as the covariant
derivative of `B` for the connection induced on `Mult^j(TM, V)`, followed by the constant isometry
`(E →L[ℝ] Mult^j(E, F)) ≃ Mult^(j+1)(E, F)` which uncurries the first variable
(`CovariantDerivative.coord_totalCovariantDerivative`). A constant linear map of the values
preserves `C^{k,α}` readings, so the statement follows from the one for a single connection
(`IsCovariantDerivativeOn.memHolderSection_tangentHom`).

## Main results

* `CovariantDerivative.coord_iteratedCovariantDerivative_zero`,
  `CovariantDerivative.coord_totalCovariantDerivative`: the chart readings of `∇⁰s` and of a total
  covariant derivative.
* `CovariantDerivative.memHolderSection_totalCovariantDerivative`: the total covariant derivative
  maps `C^{k+1,α}` tensor fields to `C^{k,α}` tensor fields.
* `CovariantDerivative.memHolderSection_iteratedCovariantDerivative`: the `j`-th covariant
  derivative maps `C^{k+j,α}` sections to `C^{k,α}` tensor fields.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives).
* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
-/

public section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff NNReal

universe u

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  (A : FiniteBundleAtlas E M F V) {j k : ℕ} {α : ℝ≥0}

/-- On the image of a chart, the zeroth covariant derivative `∇⁰s` is read as the reading of `s`,
through the constant identification of rank-`0` tensors on the model space with their values. -/
theorem coord_iteratedCovariantDerivative_zero (s : ∀ x, V x) (i : Fin A.n) {y : E}
    (hy : y ∈ A.image i) :
    (A.tangentMultilinear 0).coord i (iteratedCovariantDerivative covT cov 0 s) y =
      (continuousMultilinearCurryFin0 ℝ E F).symm (A.coord i s y) := by
  rw [← A.coord_tangentMultilinear_zero i s hy]
  congr 1
  funext x
  ext u
  simp

/-- On the image of a chart, the total covariant derivative of a section `B` of `Mult^j(TM, V)` is
read as the reading of the covariant derivative of `B` for the induced connection, through the
constant isometry which uncurries the first variable on the model space. -/
theorem coord_totalCovariantDerivative
    (B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x))
    (i : Fin A.n) {y : E} (hy : y ∈ A.image i) :
    (A.tangentMultilinear (j + 1)).coord i (totalCovariantDerivative covT cov j B) y =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm
        ((A.tangentMultilinear j).tangentHom.coord i
          (covT.continuousMultilinearMap (Fin j) cov B) y) :=
  A.coord_tangentMultilinear_succ i (totalCovariantDerivative_apply covT cov j B) hy

variable [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]

variable {A}

/-- The case of an atlas with convex chart images of
`CovariantDerivative.memHolderSection_totalCovariantDerivative`. -/
private theorem memHolderSection_totalCovariantDerivative_of_convex
    (hconv : ∀ i, Convex ℝ (A.image i : Set E)) (hα : α ≤ 1)
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hB : (A.tangentMultilinear j).MemHolderSection (k + 1) α B) :
    (A.tangentMultilinear (j + 1)).MemHolderSection k α
      (totalCovariantDerivative covT cov j B) := by
  have hs : ContMDiffCovariantDerivative (covT.continuousMultilinearMap (Fin j) cov) (k + 1) :=
    mod_cast contMDiffCovariantDerivative_continuousMultilinearMap covT cov (k + 1)
  have h := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
    |>.memHolderSection_tangentHom hs.contMDiff (A.tangentMultilinear j)
      (convex_image_tangentMultilinear j hconv) hα hB
  -- The charts of both tensor atlases are those of `A`, so their index types are `Fin A.n`.
  exact h.of_coord_eq_clm_apply (A := (A.tangentMultilinear j).tangentHom)
    (B := A.tangentMultilinear (j + 1)) (fun i : Fin A.n ↦ i)
    (fun i ↦ (A.image_tangentMultilinear_succ j i).le)
    (fun _ ↦ ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).symm :
      (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F))
    fun i y hy ↦ coord_totalCovariantDerivative covT cov A B i
      ((A.image_tangentMultilinear (j + 1) i).le hy)

/-- **Hölder regularity of the total covariant derivative.** For smooth connections and `α ≤ 1`,
the total covariant derivative maps sections of `Mult^j(TM, V)` with `C^{k+1,α}` readings to
sections of `Mult^(j+1)(TM, V)` with `C^{k,α}` readings. -/
theorem memHolderSection_totalCovariantDerivative (hα : α ≤ 1)
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hB : (A.tangentMultilinear j).MemHolderSection (k + 1) α B) :
    (A.tangentMultilinear (j + 1)).MemHolderSection k α
      (totalCovariantDerivative covT cov j B) := by
  -- Pass to an atlas with convex chart images.
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨A', hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  exact (memHolderSection_totalCovariantDerivative_of_convex covT cov hconv hα
    (hB.of_atlas _ (n := ∞) hα (mod_cast le_top))).of_atlas _ (n := ∞) hα (mod_cast le_top)

/-- **Hölder regularity of the iterated covariant derivatives.** For smooth connections and
`α ≤ 1`, the `j`-th covariant derivative of a section of `V` with `C^{k+j,α}` readings is a section
of `Mult^j(TM, V)` with `C^{k,α}` readings. -/
theorem memHolderSection_iteratedCovariantDerivative (hα : α ≤ 1) {s : ∀ x, V x}
    (hs : A.MemHolderSection (k + j) α s) :
    (A.tangentMultilinear j).MemHolderSection k α (iteratedCovariantDerivative covT cov j s) := by
  induction j generalizing k with
  | zero =>
    exact hs.of_coord_eq_clm_apply (A := A) (B := A.tangentMultilinear 0) (fun i : Fin A.n ↦ i)
      (fun i ↦ (A.image_tangentMultilinear 0 i).le)
      (fun _ ↦ ((continuousMultilinearCurryFin0 ℝ E F).symm :
        F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) F))
      fun i y hy ↦ coord_iteratedCovariantDerivative_zero covT cov A s i
        ((A.image_tangentMultilinear 0 i).le hy)
  | succ j ih =>
    rw [iteratedCovariantDerivative_succ]
    exact memHolderSection_totalCovariantDerivative covT cov hα
      (ih (by rwa [add_right_comm, add_assoc]))

end CovariantDerivative
