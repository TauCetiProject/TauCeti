/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Orientation
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.Interior
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Basis.Fin

/-!
# The boundary orientation of the rounded product

Let `M` and `N` be manifolds modelled on `H^(p+1)` and `H^(q+1)`, with smooth collars and
orientations `o₁` and `o₂`. The boundary of the rounded product `M × N` is `∂M × N ∪ M × ∂N`
(`TauCeti.boundary_roundedChartedSpace`). Off the corner `∂M × ∂N`, the orientation it induces from
`TauCeti.roundedOrientation` (outward-first) is a product orientation:
* on the face `∂M × N°`, the product of the induced boundary orientation of `o₁` and the orientation
  of the interior of `N`;
* on the face `M° × ∂N`, `(-1) ^ (p + 1)` times the product of the orientation of the interior of
  `M` and the induced boundary orientation of `o₂`.

These are the usual signs of the boundary of a product, `∂(M × N) = ∂M × N ∪ (-1) ^ dim M M × ∂N`.

The faces `∂M × N°` and `M° × ∂N` are the maps `TauCeti.roundedBoundaryInl` and
`TauCeti.roundedBoundaryInr` into the boundary of the rounded product.

## Main results

* `TauCeti.isOrientationPreservingAt_roundedBoundaryInl`: on `∂M × N°` the boundary orientation is
  the product orientation.
* `TauCeti.isOrientationPreservingAt_roundedBoundaryInr_ite`: on `M° × ∂N` it is the product
  orientation for `p` odd and its opposite for `p` even
  (`TauCeti.isOrientationPreservingAt_roundedBoundaryInr`,
  `TauCeti.isOrientationReversingAt_roundedBoundaryInr`).

## References

* P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Chapter I, §3.
-/

public noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open Manifold.Orientation

attribute [local instance] isManifold_boundary

variable {p q : ℕ} {k : WithTop ℕ∞} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]
  [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))

/-! ### Outward vectors and product bases off the corner -/

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, at a boundary point `z` of the rounded product, a vector read as `v` in the
product atlas is outward when a function `G`, differentiable at `z` in the product atlas and with a
local minimum at `z`, has negative derivative along `v`. -/
private theorem isOutwardPointing_symm_of_isLocalMin {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) {G : M × N → ℝ}
    (hG : MDifferentiableAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) 𝓘(ℝ) G z) (hmin : IsLocalMin G z)
    (v : TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z)
    (hv : mvfderiv ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) G z v < 0) :
    letI := roundedChartedSpace c d
    z ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) →
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm v) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro hzb D hD
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z :=
    (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hk)
  have hv' : mvfderiv (𝓡∂ (p + q + 1 + 1)) (G ∘ id) z (D.symm v) < 0 := by
    rw [mvfderiv_comp_apply z hG hid, ← hD, D.apply_symm_apply]
    exact hv
  have hmin' : IsLocalMin (G ∘ id) z := hmin
  exact (isOutwardPointing_iff_mvfderiv_neg_of_isLocalMin hzb hmin'
    (fun h ↦ hv'.ne (by rw [h]; simp)) _).2 hv'

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, at a boundary point `z` of the rounded product, a vector read as `v` in the
product atlas is outward when a map `π` from `M × N` to a manifold `X` modelled on `H^(n+1)`,
differentiable at `z` in the product atlas, sends `z` to the boundary of `X` and `v` to `-e₀`. -/
private theorem isOutwardPointing_symm_of_mfderiv_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) 1 X] {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) {π : M × N → X}
    (hπ : MDifferentiableAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (𝓡∂ (n + 1)) π z)
    (hx : π z ∈ (𝓡∂ (n + 1)).boundary X) (v : TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z)
    (hv : mfderiv ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (𝓡∂ (n + 1)) π z v =
      -EuclideanSpace.single 0 1) :
    letI := roundedChartedSpace c d
    z ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) →
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm v) := by
  -- The normal coordinate `g` of `X` at `π z` has a minimum at `π z`, and `g ∘ π` decreases
  -- along `v` because `π` sends `v` to the inward-negative vector `-e₀`.
  let g : X → ℝ := fun u ↦ (chartAt (EuclideanHalfSpace (n + 1)) (π z) u).val 0
  have hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) g (π z) :=
    mdifferentiableAt_normal (IsManifold.chart_mem_maximalAtlas (π z)) (mem_chart_source _ _)
  refine isOutwardPointing_symm_of_isLocalMin c d hk hz (hg.comp z hπ)
    (Filter.Eventually.of_forall fun u ↦ normal_le_of_mem_boundary hx (mem_chart_source _ _) (π u))
    v ?_
  rw [mvfderiv_comp_apply z hg hπ, hv]
  exact (isOutwardPointing_iff_mvfderiv_chartAt_normal_neg hx _).1
    (isOutwardPointing_neg_single_zero hx)

omit [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, at a point of `∂M × N`, the vector of the rounded product read as `(-e₀, 0)` in
the product atlas is outward. -/
private theorem isOutwardPointing_symm_inl {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (hz₁ : z.1 ∈ (𝓡∂ (p + 1)).boundary M) :
    letI := roundedChartedSpace c d
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm (-EuclideanSpace.single 0 1, 0)) :=
  isOutwardPointing_symm_of_mfderiv_eq c d hk hz mdifferentiableAt_fst hz₁ _
    (mfderiv_fst_apply _ _)
    (by rw [boundary_roundedChartedSpace]; exact Or.inl ⟨hz₁, trivial⟩)

omit [IsManifold (𝓡∂ (p + 1)) 1 M] in
include hk in
/-- Off the corner, at a point of `M × ∂N`, the vector of the rounded product read as `(0, -e₀)` in
the product atlas is outward. -/
private theorem isOutwardPointing_symm_inr {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (hz₂ : z.2 ∈ (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm (0, -EuclideanSpace.single 0 1)) :=
  isOutwardPointing_symm_of_mfderiv_eq c d hk hz mdifferentiableAt_snd hz₂ _
    (mfderiv_snd_apply _ _)
    (by rw [boundary_roundedChartedSpace]; exact Or.inr ⟨trivial, hz₂⟩)

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, a map `F` into the boundary of the rounded product whose underlying map is a
product `fA × fB` of `C¹` maps with injective derivatives has invertible derivative, read in the
product atlas as the product of the derivatives of `fA` and `fB`. -/
private theorem exists_mfderiv_eq_prodMap {EA HA A EB HB B : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {fA : A → M} {fB : B → N} (hA : ContMDiff IA (𝓡∂ (p + 1)) 1 fA)
    (hB : ContMDiff IB (𝓡∂ (q + 1)) 1 fB) (w : A × B)
    (hAi : Injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1))
    (hBi : Injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2))
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB = p + q + 1)
    (hz : (fA w.1, fB w.2) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    ∀ F : A × B → (𝓡∂ (p + q + 1 + 1)).boundary (M × N), (∀ w, (F w : M × N) = (fA w.1, fB w.2)) →
      ∃ Dj : TangentSpace (IA.prod IB) w ≃L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w),
        (Dj : TangentSpace (IA.prod IB) w →L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w)) =
          mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w ∧
        ∀ t, mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
          (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
            (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
          ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro F hF
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hFz : (F w : M × N) = (fA w.1, fB w.2) := hF w
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id
      (F w : M × N) :=
    hFz ▸ (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt hk0
  have hJ : ContMDiff (IA.prod IB) (𝓡∂ (p + q + 1 + 1)) 1 (Subtype.val ∘ F) := by
    have h : Subtype.val ∘ F = id ∘ Prod.map fA fB := funext hF
    rw [h]
    exact ((contMDiff_id_roundedChartedSpace c d).of_le hk).comp (hA.prodMap hB)
  have hj : MDifferentiableAt (IA.prod IB) (𝓡 (p + q + 1)) F w :=
    ((contMDiff_iff_comp_subtypeVal_boundary.2 hJ) w).mdifferentiableAt one_ne_zero
  have hvalr : MDifferentiableAt (𝓡 (p + q + 1)) (𝓡∂ (p + q + 1 + 1))
      (Subtype.val : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) → M × N) (F w) :=
    (contMDiff_subtypeVal_boundary (k := 1) _).mdifferentiableAt one_ne_zero
  have hchain (t : TangentSpace (IA.prod IB) w) :
      mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
        (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
        (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
        ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
    have h1 := mfderiv_comp_apply (F w) hid hvalr (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t)
    have h2 := mfderiv_comp_apply w hvalr hj t
    have h3 := mfderiv_comp_apply w hid ((hJ w).mdifferentiableAt one_ne_zero) t
    have h4 := mfderiv_prodMap (p := w) ((hA w.1).mdifferentiableAt one_ne_zero)
      ((hB w.2).mdifferentiableAt one_ne_zero)
    have h5 : mfderiv (IA.prod IB) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (Subtype.val ∘ F) w =
        (mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2) := by
      rw [show Subtype.val ∘ F = Prod.map fA fB from funext hF]
      exact h4
    -- By definition `fun u ↦ id ↑u` is `id ∘ Subtype.val` and `id ∘ (Subtype.val ∘ F)` is
    -- `Subtype.val ∘ F`. The chain rule at `F w` (`h1`, `h2`) and at `w` (`h3`) reduces the left
    -- side to the derivative of `Subtype.val ∘ F = fA × fB` (`h5`).
    calc _ = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id (F w : M × N)
          (mfderiv (IA.prod IB) (𝓡∂ (p + q + 1 + 1)) (Subtype.val ∘ F) w t) := by
          rw [h2]
          exact h1
      _ = mfderiv (IA.prod IB) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (Subtype.val ∘ F) w t := h3.symm
      _ = _ := DFunLike.congr_fun h5 t
  have hinj : Injective (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w) := fun t t' h ↦ by
    have hP := hAi.prodMap hBi
    rw [← ContinuousLinearMap.coe_prodMap'] at hP
    exact hP <| (hchain t).symm.trans ((congrArg _ h).trans (hchain t'))
  obtain ⟨Dj, hDj⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (by simp [Module.finrank_prod, hdim])).2 hinj
  exact ⟨Dj, hDj, hchain⟩

include hk in
/-- Off the corner, let `F` be a map into the boundary of the rounded product whose underlying map
is a product `fA × fB` of `C¹` maps with injective derivatives, and let `B'` be a basis of the
product tangent space at `F w` that starts with an outward vector and continues with the image of a
basis `b` at `w`. Then the image `b'` of `b` under the derivative of `F` is oriented for the
boundary orientation of `TauCeti.roundedOrientation` exactly when `B'` is oriented for the product
orientation. -/
private theorem exists_basis_orientation_roundedFace_iff {EA HA A EB HB B : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {fA : A → M} {fB : B → N} (hA : ContMDiff IA (𝓡∂ (p + 1)) 1 fA)
    (hB : ContMDiff IB (𝓡∂ (q + 1)) 1 fB) (w : A × B)
    (hAi : Injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1))
    (hBi : Injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2))
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB = p + q + 1)
    (hz : (fA w.1, fB w.2) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (b : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace (IA.prod IB) w))
    (B' : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (fA w.1, fB w.2)))
    (hB' : ∀ i, B' i.succ =
      ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) (b i)) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    (∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) (fA w.1, fB w.2) ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (fA w.1, fB w.2)),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id
        (fA w.1, fB w.2) u) → IsOutwardPointing (fA w.1, fB w.2) (D.symm (B' 0))) →
    ∀ F : A × B → (𝓡∂ (p + q + 1 + 1)).boundary (M × N), (∀ w, (F w : M × N) = (fA w.1, fB w.2)) →
      ∃ b' : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace (𝓡 (p + q + 1)) (F w)),
        (∀ i, mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w (b i) = b' i) ∧
        (b'.orientation =
            (boundaryOrientation (roundedOrientation c d hk o₁ o₂)).orientationAt (F w) ↔
          B'.orientation = (reindexedProdOrientation o₁ o₂).orientationAt (fA w.1, fB w.2)) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro hv F hF'
  have hF (w : A × B) : (fA w.1, fB w.2) ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
    hF' w ▸ (F w).property
  rw [show F = fun w ↦ ⟨(fA w.1, fB w.2), hF w⟩ from funext fun w ↦ Subtype.ext (hF' w)]
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  obtain ⟨D, hD⟩ := (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).isInvertible_mfderiv hk0
  obtain ⟨Dj, hDj, hchain⟩ := exists_mfderiv_eq_prodMap c d hk hA hB w hAi hBi hdim hz
    (fun w ↦ ⟨(fA w.1, fB w.2), hF w⟩) fun _ ↦ rfl
  let b' := b.map Dj.toLinearEquiv
  refine ⟨b', fun i ↦ by
    rw [Module.Basis.map_apply, ← hDj, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_coe],
    boundaryOrientation_spec_of_isOrientationPreservingAt
    (⟨(fA w.1, fB w.2), hF w⟩ : (𝓡∂ (p + q + 1 + 1)).boundary (M × N))
    (isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂ hz)
    (hv D (DFunLike.congr_fun hD)) b' B' (funext fun i ↦ ?_)⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, ← hD]
    exact (D.apply_symm_apply _).symm
  · rw [Fin.cons_succ, hB', ← hchain]
    rw [Module.Basis.map_apply, ← hDj, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_coe]

/-! ### The faces are open pieces of the boundary -/

omit [IsManifold (𝓡∂ (p + 1)) 1 M] in
include hk in
/-- The face `∂M × N°` is a `C^k` local diffeomorphism into the boundary of the rounded product. -/
theorem isLocalDiffeomorph_roundedBoundaryInl :
    letI := roundedChartedSpace c d
    haveI := isManifold_roundedChartedSpace c d
    IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡 (p + q + 1)) k (roundedBoundaryInl c d) := by
  let _ := roundedChartedSpace c d
  have := isManifold_roundedChartedSpace c d
  rintro ⟨x, y⟩
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left y.property h.2
  obtain ⟨E, hE⟩ := ((𝓡∂ (q + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    y).isInvertible_mfderiv one_ne_zero
  obtain ⟨Dj, hDj, -⟩ := exists_mfderiv_eq_prodMap c d hk (contMDiff_subtypeVal_boundary (k := 1))
    ((𝓡∂ (q + 1)).contMDiff_subtypeVal_interior (n := 1)) (x, y)
    (injective_mfderiv_subtypeVal_boundary x) (hE ▸ E.injective) (by simp; omega) hz
    (roundedBoundaryInl c d) (coe_roundedBoundaryInl c d)
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_roundedBoundaryInl c d).contMDiffOn
    isOpen_univ (mem_univ _) (BoundarylessManifold.isInteriorPoint) hk hDj

omit [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- The face `M° × ∂N` is a `C^k` local diffeomorphism into the boundary of the rounded product. -/
theorem isLocalDiffeomorph_roundedBoundaryInr :
    letI := roundedChartedSpace c d
    haveI := isManifold_roundedChartedSpace c d
    IsLocalDiffeomorph ((𝓡 (p + 1)).prod (𝓡 q)) (𝓡 (p + q + 1)) k (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  have := isManifold_roundedChartedSpace c d
  rintro ⟨x, y⟩
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left x.property h.1
  obtain ⟨E, hE⟩ := ((𝓡∂ (p + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    x).isInvertible_mfderiv one_ne_zero
  obtain ⟨Dj, hDj, -⟩ := exists_mfderiv_eq_prodMap c d hk
    ((𝓡∂ (p + 1)).contMDiff_subtypeVal_interior (n := 1)) (contMDiff_subtypeVal_boundary (k := 1))
    (x, y) (hE ▸ E.injective) (injective_mfderiv_subtypeVal_boundary y) (by simp; omega) hz
    (roundedBoundaryInr c d) (coe_roundedBoundaryInr c d)
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_roundedBoundaryInr c d).contMDiffOn
    isOpen_univ (mem_univ _) (BoundarylessManifold.isInteriorPoint) hk hDj

omit [IsManifold (𝓡∂ (p + 1)) 1 M] in
include hk in
/-- The face `∂M × N°` is an open embedding into the boundary of the rounded product. -/
theorem isOpenEmbedding_roundedBoundaryInl :
    letI := roundedChartedSpace c d
    IsOpenEmbedding (roundedBoundaryInl c d) := by
  let _ := roundedChartedSpace c d
  refine (isLocalDiffeomorph_roundedBoundaryInl c d hk).isLocalHomeomorph
    |>.isOpenEmbedding_of_injective fun w w' h ↦ ?_
  have h' := congrArg Subtype.val h
  simp only [coe_roundedBoundaryInl, Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)

omit [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- The face `M° × ∂N` is an open embedding into the boundary of the rounded product. -/
theorem isOpenEmbedding_roundedBoundaryInr :
    letI := roundedChartedSpace c d
    IsOpenEmbedding (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  refine (isLocalDiffeomorph_roundedBoundaryInr c d hk).isLocalHomeomorph
    |>.isOpenEmbedding_of_injective fun w w' h ↦ ?_
  have h' := congrArg Subtype.val h
  simp only [coe_roundedBoundaryInr, Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2)

/-! ### The boundary orientation on the faces -/

include hk in
/-- **The boundary orientation of the rounded product on the face `∂M × N°`.** The inclusion of
`∂M × N°` into the boundary of the rounded product preserves orientations from the product of the
induced boundary orientation of `o₁` and the orientation of the interior of `N` to the boundary
orientation of `TauCeti.roundedOrientation`. -/
theorem isOrientationPreservingAt_roundedBoundaryInl
    (w : (𝓡∂ (p + 1)).boundary M × (𝓡∂ (q + 1)).interior N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt ((boundaryOrientation o₁).prod o₂.interior)
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInl c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  obtain ⟨x, y⟩ := w
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left y.property h.2
  obtain ⟨E, hE⟩ := ((𝓡∂ (q + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    y).isInvertible_mfderiv one_ne_zero
  -- Bases of the two sides: the product basis `b` of `∂M × N°`, and the outward-first basis `B'`
  -- of the product, read in the product atlas.
  let bL : Module.Basis (Fin p) ℝ (TangentSpace (𝓡 p) x) := (EuclideanSpace.basisFun _ ℝ).toBasis
  let bR : Module.Basis (Fin (q + 1)) ℝ (TangentSpace (𝓡 (q + 1)) y) :=
    (EuclideanSpace.basisFun _ ℝ).toBasis
  let b : Module.Basis (Fin (p + (q + 1))) ℝ (TangentSpace ((𝓡 p).prod (𝓡 (q + 1))) (x, y)) :=
    (bL.prod bR).reindex finSumFinEquiv
  let BM := outwardBasis x bL
  let BN := bR.map E.toLinearEquiv
  let B' : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((x : M), (y : N))) :=
    ((BM.prod BN).reindex finSumFinEquiv).reindex (finCongr (Nat.add_right_comm p 1 (q + 1)))
  have hB' := Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr_eq_cons_prodMap BM BN bL bR
    (mfderiv (𝓡 p) (𝓡∂ (p + 1)) (Subtype.val : (𝓡∂ (p + 1)).boundary M → M) x : _ →ₗ[ℝ] _)
    (mfderiv (𝓡 (q + 1)) (𝓡∂ (q + 1)) (Subtype.val : (𝓡∂ (q + 1)).interior N → N) y : _ →ₗ[ℝ] _)
    (fun l ↦ congrFun (coe_outwardBasis x bL) l.succ)
    (fun l ↦ (Module.Basis.map_apply _ _ _).trans (DFunLike.congr_fun hE (bR l)))
  obtain ⟨b', hbb', hspec⟩ := exists_basis_orientation_roundedFace_iff c d hk o₁ o₂
    (contMDiff_subtypeVal_boundary (k := 1)) ((𝓡∂ (q + 1)).contMDiff_subtypeVal_interior (n := 1))
    (x, y) (injective_mfderiv_subtypeVal_boundary x) (hE ▸ E.injective) (by simp; omega) hz b B'
    (fun i ↦
      (congrFun hB' i.succ).trans (congrFun (ContinuousLinearMap.coe_prodMap' _ _) _).symm)
    (fun D hD ↦ by
      rw [show B' 0 = (BM 0, 0) from congrFun hB' 0]
      simp only [BM, coe_outwardBasis]
      exact isOutwardPointing_symm_inl c d hk hz x.property D hD)
    (roundedBoundaryInl c d) (coe_roundedBoundaryInl c d)
  rw [isOrientationPreservingAt_iff_of_basis b b' hbb', hspec]
  have hN := (isOrientationPreservingAt_iff_of_basis bR BN fun i ↦ by simp [BN, ← hE]).1
    (isOrientationPreservingAt_interior o₂ y)
  exact (orientation_eq_orientationAt_prod_iff (boundaryOrientation o₁) o₂.interior
    (x := (x, y)) bL bR).trans ((iff_congr (outwardBasis_orientation_iff o₁ x bL) hN).trans
      (orientation_eq_orientationAt_reindexedProdOrientation_iff o₁ o₂ ((x : M), (y : N)) BM
        BN).symm)

/-- Let `b'` and `B'` be bases with `b'` oriented for `oV` exactly when `B'` is oriented for `oW`,
and let `B'` differ from `C` by a permutation of sign `(-1) ^ (p + 1)`. Then `b'` is oriented for
`oV` if `p` is odd and for `-oV` if `p` is even exactly when `C` is oriented for `oW`. -/
private theorem orientation_eq_ite_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {m n : ℕ}
    (hV : Nat.card (Fin m) = Module.finrank ℝ V) (hW : Nat.card (Fin n) = Module.finrank ℝ W)
    {b' : Module.Basis (Fin m) ℝ V} {oV : Orientation ℝ V (Fin m)}
    {B' C : Module.Basis (Fin n) ℝ W} {oW : Orientation ℝ W (Fin n)} (p : ℕ)
    (hspec : b'.orientation = oV ↔ B'.orientation = oW)
    (hcyc : B'.orientation = (-1 : ℝˣ) ^ (p + 1) • C.orientation) :
    b'.orientation = (if Even p then -oV else oV) ↔ C.orientation = oW := by
  rcases Nat.even_or_odd p with hp | hp
  · simp only [hp, ↓reduceIte]
    have hs : B'.orientation = -C.orientation := by
      rw [hcyc, hp.add_one.neg_one_pow]
      exact Module.Ray.units_smul_of_neg (-1) (by simp) _
    -- `b'` is oriented for `-oV` exactly when it is not oriented for `oV`, that is, when `B'` is
    -- not oriented for `oW`. As `B'` is oriented for `-[C]`, this means `C` is oriented for `oW`.
    rw [← Orientation.ne_iff_eq_neg _ _ hV, ne_eq, hspec, hs,
      neg_eq_iff_eq_neg (G := Orientation ℝ W (Fin n)), ← Orientation.ne_iff_eq_neg _ _ hW, ne_eq,
      not_not]
  · simp only [Nat.not_even_iff_odd.2 hp, ↓reduceIte]
    have hs : B'.orientation = C.orientation := by
      rw [hcyc, (Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hp)).neg_one_pow, one_smul]
    exact hspec.trans (Eq.congr_left hs)

include hk in
/-- **The boundary orientation of the rounded product on the face `M° × ∂N`.** The inclusion of
`M° × ∂N` into the boundary of the rounded product preserves orientations from the product of the
orientation of the interior of `M` and the induced boundary orientation of `o₂` to the boundary
orientation of `TauCeti.roundedOrientation` if `p` is odd, and to its opposite if `p` is even. -/
theorem isOrientationPreservingAt_roundedBoundaryInr_ite
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (if Even p then -boundaryOrientation (roundedOrientation c d hk o₁ o₂)
        else boundaryOrientation (roundedOrientation c d hk o₁ o₂))
      (roundedBoundaryInr c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  obtain ⟨x, y⟩ := w
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left x.property h.1
  obtain ⟨E, hE⟩ := ((𝓡∂ (p + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    x).isInvertible_mfderiv one_ne_zero
  -- Bases of the two sides: the product basis `b` of `M° × ∂N`, the product basis `C` of the
  -- product, and the outward-first basis obtained from `C` by moving `(0, -e₀)` to the front.
  let eF := finCongr (by omega : p + 1 + q = p + q + 1)
  let bL : Module.Basis (Fin (p + 1)) ℝ (TangentSpace (𝓡 (p + 1)) x) :=
    (EuclideanSpace.basisFun _ ℝ).toBasis
  let bR : Module.Basis (Fin q) ℝ (TangentSpace (𝓡 q) y) := (EuclideanSpace.basisFun _ ℝ).toBasis
  let b : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace ((𝓡 (p + 1)).prod (𝓡 q)) (x, y)) :=
    ((bL.prod bR).reindex finSumFinEquiv).reindex eF
  let BM := bL.map E.toLinearEquiv
  let BN := outwardBasis y bR
  let C : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((x : M), (y : N))) :=
    ((BM.prod BN).reindex finSumFinEquiv).reindex (finCongr (by omega))
  let i₀ : Fin (p + q + 1 + 1) := ⟨p + 1, by omega⟩
  have hB' := Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr_cycleRange_eq_cons_prodMap
    BM BN bL bR (k := p + q + 1)
    (mfderiv (𝓡 (p + 1)) (𝓡∂ (p + 1)) (Subtype.val : (𝓡∂ (p + 1)).interior M → M) x : _ →ₗ[ℝ] _)
    (mfderiv (𝓡 q) (𝓡∂ (q + 1)) (Subtype.val : (𝓡∂ (q + 1)).boundary N → N) y : _ →ₗ[ℝ] _)
    (fun l ↦ (Module.Basis.map_apply _ _ _).trans (DFunLike.congr_fun hE (bL l)))
    (fun l ↦ congrFun (coe_outwardBasis y bR) l.succ) (by omega)
  obtain ⟨b', hbb', hspec⟩ := exists_basis_orientation_roundedFace_iff c d hk o₁ o₂
    ((𝓡∂ (p + 1)).contMDiff_subtypeVal_interior (n := 1)) (contMDiff_subtypeVal_boundary (k := 1))
    (x, y) (hE ▸ E.injective) (injective_mfderiv_subtypeVal_boundary y) (by simp; omega) hz b
    (C.reindex i₀.cycleRange) (fun i ↦
      (congrFun hB' i.succ).trans (congrFun (ContinuousLinearMap.coe_prodMap' _ _) _).symm)
    (fun D hD ↦ by
      rw [show C.reindex i₀.cycleRange 0 = (0, BN 0) from congrFun hB' 0]
      simp only [BN, coe_outwardBasis]
      exact isOutwardPointing_symm_inr c d hk hz y.property D hD)
    (roundedBoundaryInr c d) (coe_roundedBoundaryInr c d)
  rw [isOrientationPreservingAt_iff_of_basis b b' hbb']
  have hM := (isOrientationPreservingAt_iff_of_basis bL BM fun i ↦ by simp [BM, ← hE]).1
    (isOrientationPreservingAt_interior o₁ x)
  have hb := (orientation_reindex_eq_orientationAt_reindex_iff (o₁.interior.prod
    (boundaryOrientation o₂)) eF ((bL.prod bR).reindex finSumFinEquiv)).trans
    (orientation_eq_orientationAt_prod_iff o₁.interior (boundaryOrientation o₂) (x := (x, y)) bL bR)
  have hprod := (orientation_eq_orientationAt_reindexedProdOrientation_iff o₁ o₂
    ((x : M), (y : N)) BM BN).trans
    (iff_congr hM.symm (outwardBasis_orientation_iff o₂ y bR).symm)
  have key := orientation_eq_ite_iff (by simp) (by simp; omega) p hspec
    (Module.Basis.orientation_reindex_cycleRange C i₀)
  by_cases hp : Even p <;> simp only [hp, ↓reduceIte, orientationAt_neg] at key ⊢ <;>
    exact hb.trans (hprod.symm.trans key.symm)

include hk in
/-- On the face `M° × ∂N`, for `p` odd, the boundary orientation of the rounded product is the
product of the orientation of the interior of `M` and the induced boundary orientation of `o₂`. -/
theorem isOrientationPreservingAt_roundedBoundaryInr (hp : Odd p)
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInr c d) w := by
  simpa [Nat.not_even_iff_odd.2 hp] using
    isOrientationPreservingAt_roundedBoundaryInr_ite c d hk o₁ o₂ w

include hk in
/-- On the face `M° × ∂N`, for `p` even, the boundary orientation of the rounded product is the
opposite of the product of the orientation of the interior of `M` and the induced boundary
orientation of `o₂`. -/
theorem isOrientationReversingAt_roundedBoundaryInr (hp : Even p)
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationReversingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInr c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  rw [← isOrientationPreservingAt_neg_right]
  simpa [hp] using isOrientationPreservingAt_roundedBoundaryInr_ite c d hk o₁ o₂ w

end TauCeti
