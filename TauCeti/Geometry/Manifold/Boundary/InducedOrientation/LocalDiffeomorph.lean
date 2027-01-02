/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Boundary.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.LinearAlgebra.Basis.Fin

/-!
# Boundary orientations under local diffeomorphisms

Let `W` and `W'` be oriented manifolds modelled on the half-space `𝓡∂ (n + 1)`, and let `f` be a
local diffeomorphism from `W` to `W'` at a boundary point `x`. Near `x` it restricts to a map of
the boundaries. For the induced orientations of the boundaries, outward normal first, this
restriction preserves orientation at `x` exactly when `f` does, and reverses it exactly when `f`
does.

The restriction may be given together with a parametrization of the boundary: if `a : M → ∂W`
preserves orientation at `x` and `a' : M → ∂W'` agrees with `f ∘ a` near `x`, then `a'` preserves
orientation at `x` exactly when `f` does at `a x`. In this form the statement applies to a manifold
built from `W`, such as a disjoint union or a gluing, whose boundary is identified with a given
manifold.

## Main results

* `IsLocalDiffeomorphAt.isOrientationPreservingAt_boundaryOrientation_iff`,
  `IsLocalDiffeomorphAt.isOrientationReversingAt_boundaryOrientation_iff`: a map of boundaries
  which agrees with `f` near `x`.
* `IsLocalDiffeomorphAt.isOrientationPreservingAt_boundaryOrientation_comp_iff`,
  `IsLocalDiffeomorphAt.isOrientationReversingAt_boundaryOrientation_comp_iff`: the same with a
  parametrization of the boundary.
* `IsLocalDiffeomorph.isOrientationPreservingAt_restrictBoundary_iff`,
  `Diffeomorph.isOrientationPreservingAt_restrictBoundary_iff`, and the versions for reversal: the
  restrictions of a local diffeomorphism and of a diffeomorphism to the boundaries.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in Mathematics
  218, Springer (2013), Chapter 15 (the induced orientation of the boundary).
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology

open TauCeti TauCeti.Manifold.Orientation

variable {n : ℕ} {k : ℕ∞ω} {W W' : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) 1 W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (n + 1)) W']
  [IsManifold (𝓡∂ (n + 1)) 1 W'] {f : W → W'}
  {o : TauCeti.Manifold.Orientation (𝓡∂ (n + 1)) W (Fin (n + 1))}
  {o' : TauCeti.Manifold.Orientation (𝓡∂ (n + 1)) W' (Fin (n + 1))}

attribute [local instance] isManifold_boundary

namespace IsLocalDiffeomorphAt

section Boundary

variable {x : (𝓡∂ (n + 1)).boundary W} {g : (𝓡∂ (n + 1)).boundary W → (𝓡∂ (n + 1)).boundary W'}

/-- **Boundary orientations under local diffeomorphisms.** Let `f` be a local diffeomorphism at a
boundary point `x`, of class `C^k` with `k ≠ 0`, and let `g` be a map of the boundaries which
agrees with `f` near `x`. For the induced orientations of the boundaries, `g` preserves orientation
at `x` exactly when `f` does. -/
theorem isOrientationPreservingAt_boundaryOrientation_iff
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f x) (hk : k ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, (g y : W') = f y) :
    IsOrientationPreservingAt (boundaryOrientation o) (boundaryOrientation o') g x ↔
      IsOrientationPreservingAt o o' f x := by
  have hd := (hf.mdifferentiableAt hk).boundaryTangentCorr_mfderiv hg
  obtain ⟨L, hL⟩ := hf.isInvertible_mfderiv hk
  have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) g x) :=
    (injective_iff_map_eq_zero _).2 fun u ↦
      ((hd u).eq_zero_iff (hf.isInvertible_mfderiv hk).injective).1
  -- The tangent spaces at `x` and at `g x` are both the model space.
  let D : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (g x) :=
    LinearEquiv.ofInjectiveEndo (mfderiv (𝓡 n) (𝓡 n) g x).toLinearMap hinj
  let b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) := (EuclideanSpace.basisFun _ ℝ).toBasis
  have hv := isOutwardPointing_neg_single_zero x.property
  let B := (b.map (boundaryTangentEquiv x)).mkFinConsOfNotMem _ hv.notMem_boundaryTangentSpace
    finrank_euclideanSpace_fin
  have hB : ⇑B = Fin.cons _ fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary W → W) x (b i) :=
    (Module.Basis.coe_mkFinConsOfNotMem _ _ _ _).trans (congrArg _ (funext fun i ↦ by simp))
  -- The outward-first rule at the image point, which is `f x` and `g x`.
  have key (q : W') (hq : (g x : W') = q) (u : TangentSpace (𝓡∂ (n + 1)) q)
      (C : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) q)) (hu : IsOutwardPointing q u)
      (hC : ⇑C = Fin.cons u fun i ↦ (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary W' → W') (g x) (D (b i)) :
          EuclideanSpace ℝ (Fin (n + 1)))) :
      (b.map D).orientation = (boundaryOrientation o').orientationAt (g x) ↔
        C.orientation = o'.orientationAt q := by
    subst hq
    exact boundaryOrientation_spec o' (g x) hu (b.map D) C hC
  -- Both `rfl` hold because `D` and `L` are, as maps, the derivatives of `g` and of `f`.
  rw [isOrientationPreservingAt_iff_of_basis b (b.map D) fun i ↦ rfl,
    boundaryOrientation_spec o x hv b B hB,
    key _ hg.self_of_nhds _ (B.map L.toLinearEquiv) ((hf.isOutwardPointing_mfderiv_iff hk _).2 hv)
      ?_,
    isOrientationPreservingAt_iff_of_basis B (B.map L.toLinearEquiv) fun i ↦ by rw [← hL]; rfl]
  funext i
  rw [Module.Basis.map_apply, hB, ← hL]
  -- At `0` both sides are the image of the outward vector under `L`.
  refine Fin.cases rfl (fun i ↦ ?_) i
  exact (DFunLike.congr_fun hL _).trans (hd (b i)).symm

/-- Let `f` be a local diffeomorphism at a boundary point `x`, of class `C^k` with `k ≠ 0`, and let
`g` be a map of the boundaries which agrees with `f` near `x`. For the induced orientations of the
boundaries, `g` reverses orientation at `x` exactly when `f` does. -/
theorem isOrientationReversingAt_boundaryOrientation_iff
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f x) (hk : k ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, (g y : W') = f y) :
    IsOrientationReversingAt (boundaryOrientation o) (boundaryOrientation o') g x ↔
      IsOrientationReversingAt o o' f x := by
  rw [← isOrientationPreservingAt_neg_right, ← isOrientationPreservingAt_neg_right,
    ← boundaryOrientation_neg, hf.isOrientationPreservingAt_boundaryOrientation_iff hk hg]

end Boundary

section Parametrization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {p : TauCeti.Manifold.Orientation I M (Fin n)} {x : M}
  {a : M → (𝓡∂ (n + 1)).boundary W} {a' : M → (𝓡∂ (n + 1)).boundary W'}

/-- Let `f` be a local diffeomorphism at `a x`, of class `C^k` with `k ≠ 0`, where `a : M → ∂W`
preserves orientation at `x`, and let `a' : M → ∂W'` agree with `f ∘ a` near `x`. For the induced
orientations of the boundaries, `a'` preserves orientation at `x` exactly when `f` does at
`a x`. -/
theorem isOrientationPreservingAt_boundaryOrientation_comp_iff
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f (a x)) (hk : k ≠ 0)
    (ha : IsOrientationPreservingAt p (boundaryOrientation o) a x)
    (h : ∀ᶠ y in 𝓝 x, (a' y : W') = f (a y)) :
    IsOrientationPreservingAt p (boundaryOrientation o') a' x ↔
      IsOrientationPreservingAt o o' f (a x) := by
  classical
  -- A map of the boundaries which agrees with `f` near `a x`.
  let g : (𝓡∂ (n + 1)).boundary W → (𝓡∂ (n + 1)).boundary W' := fun y ↦
    if hy : f y ∈ (𝓡∂ (n + 1)).boundary W' then ⟨f y, hy⟩ else a' x
  have hg : ∀ᶠ y in 𝓝 (a x), (g y : W') = f y := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hf.eventually] with y hy
    have hfy : f y ∈ (𝓡∂ (n + 1)).boundary W' := hy.mem_boundary_iff.2 y.property
    simp only [g, dite_eq_left hfy]
  have had := mdifferentiableAt_of_isInvertible_mfderiv ha.isInvertible_mfderiv
  have hga : a' =ᶠ[𝓝 x] g ∘ a := by
    filter_upwards [h, had.continuousAt.eventually hg] with y hy hgy
    exact Subtype.ext (hy.trans hgy.symm)
  rw [hga.isOrientationPreservingAt_iff,
    ← hf.isOrientationPreservingAt_boundaryOrientation_iff hk hg]
  exact ⟨fun hgp ↦ hgp.of_comp_right ha <|
    (hf.mdifferentiableAt hk).boundary_of_eventually_coe_eq hg,
    fun hgp ↦ hgp.comp ha⟩

/-- Let `f` be a local diffeomorphism at `a x`, of class `C^k` with `k ≠ 0`, where `a : M → ∂W`
preserves orientation at `x`, and let `a' : M → ∂W'` agree with `f ∘ a` near `x`. For the induced
orientations of the boundaries, `a'` reverses orientation at `x` exactly when `f` does at
`a x`. -/
theorem isOrientationReversingAt_boundaryOrientation_comp_iff
    (hf : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f (a x)) (hk : k ≠ 0)
    (ha : IsOrientationPreservingAt p (boundaryOrientation o) a x)
    (h : ∀ᶠ y in 𝓝 x, (a' y : W') = f (a y)) :
    IsOrientationReversingAt p (boundaryOrientation o') a' x ↔
      IsOrientationReversingAt o o' f (a x) := by
  rw [← isOrientationPreservingAt_neg_right, ← isOrientationPreservingAt_neg_right,
    ← boundaryOrientation_neg, hf.isOrientationPreservingAt_boundaryOrientation_comp_iff hk ha h]

end Parametrization

end IsLocalDiffeomorphAt

/-! ### The restriction of a map to the boundaries -/

/-- For the induced orientations of the boundaries, the restriction of a local diffeomorphism `f`
to the boundaries preserves orientation at a point exactly when `f` does. -/
@[simp]
theorem IsLocalDiffeomorph.isOrientationPreservingAt_restrictBoundary_iff
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f) (hk : k ≠ 0)
    {x : (𝓡∂ (n + 1)).boundary W} :
    IsOrientationPreservingAt (boundaryOrientation o) (boundaryOrientation o')
      hf.restrictBoundary x ↔ IsOrientationPreservingAt o o' f x :=
  (hf x).isOrientationPreservingAt_boundaryOrientation_iff hk
    (.of_forall fun _ ↦ hf.coe_restrictBoundary_apply _)

/-- For the induced orientations of the boundaries, the restriction of a local diffeomorphism `f`
to the boundaries reverses orientation at a point exactly when `f` does. -/
@[simp]
theorem IsLocalDiffeomorph.isOrientationReversingAt_restrictBoundary_iff
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k f) (hk : k ≠ 0)
    {x : (𝓡∂ (n + 1)).boundary W} :
    IsOrientationReversingAt (boundaryOrientation o) (boundaryOrientation o')
      hf.restrictBoundary x ↔ IsOrientationReversingAt o o' f x :=
  (hf x).isOrientationReversingAt_boundaryOrientation_iff hk
    (.of_forall fun _ ↦ hf.coe_restrictBoundary_apply _)

/-- For the induced orientations of the boundaries, the restriction of a diffeomorphism `Φ` to the
boundaries preserves orientation at a point exactly when `Φ` does. -/
@[simp]
theorem Diffeomorph.isOrientationPreservingAt_restrictBoundary_iff
    (Φ : W ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W') (hk : k ≠ 0) {x : (𝓡∂ (n + 1)).boundary W} :
    IsOrientationPreservingAt (boundaryOrientation o) (boundaryOrientation o')
      Φ.restrictBoundary x ↔ IsOrientationPreservingAt o o' Φ x :=
  (Φ.isLocalDiffeomorph x).isOrientationPreservingAt_boundaryOrientation_iff hk
    (.of_forall fun _ ↦ Φ.coe_restrictBoundary_apply _)

/-- For the induced orientations of the boundaries, the restriction of a diffeomorphism `Φ` to the
boundaries reverses orientation at a point exactly when `Φ` does. -/
@[simp]
theorem Diffeomorph.isOrientationReversingAt_restrictBoundary_iff
    (Φ : W ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W') (hk : k ≠ 0) {x : (𝓡∂ (n + 1)).boundary W} :
    IsOrientationReversingAt (boundaryOrientation o) (boundaryOrientation o')
      Φ.restrictBoundary x ↔ IsOrientationReversingAt o o' Φ x :=
  (Φ.isLocalDiffeomorph x).isOrientationReversingAt_boundaryOrientation_iff hk
    (.of_forall fun _ ↦ Φ.coe_restrictBoundary_apply _)
