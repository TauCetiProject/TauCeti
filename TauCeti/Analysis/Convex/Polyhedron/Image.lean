/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl

/-!
# Affine images of convex polyhedra

The image of a convex polyhedron under an affine map into a finite-dimensional real topological
vector space is again a convex polyhedron (`TauCeti.IsConvexPolyhedron.image`). In particular a
projection of a convex polyhedron, such as the set of right-hand sides `r` for which a system
`M *ᵥ x ≤ r` is feasible, is itself cut out by finitely many affine inequalities, so it is closed
and no closure needs to be taken. For a general closed convex set this fails: the projection of
the closed convex region `{(x, y) | 0 < x ∧ 1 ≤ x * y}` to the `x`-axis is the open half-line.

For a finite-dimensional source the theorem follows from the Minkowski–Weyl theorem
(`TauCeti.isConvexPolyhedron_iff_convexHull_add_hull`): an affine map `f` sends
`convexHull ℝ P + PointedCone.hull ℝ D` to
`convexHull ℝ (f '' P) + PointedCone.hull ℝ (f.linear '' D)`. An arbitrary source reduces to this
case. If `s` is cut out by the affine inequalities `g i ≤ 0`, then `f '' s` is the projection of
the intersection of the range of `x ↦ ((g i x)ᵢ, f x)` with the convex polyhedron
`{(u, y) | ∀ i, u i ≤ 0}`, and that range is the translate of a subspace of a finite-dimensional
space, hence the image of a finite-dimensional space.

## Main results

* `TauCeti.IsConvexPolyhedron.image`: the image of a convex polyhedron under an affine map into a
  finite-dimensional space is a convex polyhedron.
* `Matrix.isConvexPolyhedron_setOf_exists_mulVec_le`: the right-hand sides `r` for which
  `M *ᵥ x ≤ r` is feasible form a convex polyhedron.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 19.3.
-/

public section

open Set
open scoped Pointwise Matrix

namespace TauCeti

section FiniteDimensional

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F]

/-- The image of a convex polyhedron under an affine map between finite-dimensional spaces is a
convex polyhedron: the map sends the Minkowski–Weyl decomposition `convexHull ℝ P + hull D` of the
polyhedron to `convexHull ℝ (f '' P) + hull (f.linear '' D)`. -/
private theorem IsConvexPolyhedron.image_of_finiteDimensional {s : Set E}
    (hs : IsConvexPolyhedron s) (f : E →ᵃ[ℝ] F) : IsConvexPolyhedron (f '' s) := by
  classical
  obtain ⟨P, D, rfl⟩ := isConvexPolyhedron_iff_convexHull_add_hull.1 hs
  refine isConvexPolyhedron_iff_convexHull_add_hull.2 ⟨P.image f, D.image f.linear, ?_⟩
  have hD : (PointedCone.hull ℝ (f.linear '' D) : Set F) =
      f.linear '' (PointedCone.hull ℝ (D : Set E) : Set E) := by
    rw [← PointedCone.coe_map, PointedCone.map, Submodule.map_span, LinearMap.coe_restrictScalars]
  have hf (a d : E) : f (a + d) = f a + f.linear d := by
    rw [add_comm a, ← vadd_eq_add, f.map_vadd, vadd_eq_add, add_comm]
  rw [Finset.coe_image, Finset.coe_image, ← f.image_convexHull, hD]
  ext y
  simp only [mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, d, hd, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f.linear d, ⟨d, hd, rfl⟩, (hf a d).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨a + d, ⟨a, ha, d, hd, rfl⟩, hf a d⟩

end FiniteDimensional

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F]

/-- **Affine images of convex polyhedra are convex polyhedra.** The image of a convex polyhedron
under an affine map into a finite-dimensional real topological vector space is a convex
polyhedron. In particular it is closed: a projection of a convex polyhedron is described exactly
by finitely many affine inequalities, with no closure taken. -/
theorem IsConvexPolyhedron.image {s : Set E} (hs : IsConvexPolyhedron s) (f : E →ᵃ[ℝ] F) :
    IsConvexPolyhedron (f '' s) := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.1 hs
  -- Record the values of the defining inequalities together with the map.
  let G : E →ᵃ[ℝ] (Fin n → ℝ) × F := (AffineMap.pi fun i => (g i).toAffineMap).prod f
  -- Its range is the translate of a subspace, hence the image of a finite-dimensional space.
  let V := LinearMap.range G.linear
  let H : V →ᵃ[ℝ] (Fin n → ℝ) × F :=
    V.subtype.toAffineMap + AffineMap.const ℝ V (G 0)
  have hG (x : E) : G x = G.linear x + G 0 := by
    simpa using G.map_vadd 0 x
  have hrange : range G = H '' univ := by
    ext w
    simp only [mem_range, image_univ]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨G.linear x, LinearMap.mem_range_self _ x⟩, ?_⟩
      simp [H, hG x]
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, by simp [H, hG x]⟩
  -- The values of the defining inequalities are nonpositive on a convex polyhedron.
  let Q : Set ((Fin n → ℝ) × F) := {w | ∀ i, w.1 i ≤ 0}
  have hQ : IsConvexPolyhedron Q := isConvexPolyhedron_setOf_forall fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) F)).toContinuousAffineMap
  have himage : f '' {x | ∀ i, g i x ≤ 0} =
      (LinearMap.snd ℝ (Fin n → ℝ) F).toAffineMap '' (Q ∩ range G) := by
    ext y
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨G x, ⟨fun i => by simpa [G] using hx i, x, rfl⟩, by simp [G]⟩
    · rintro ⟨_, ⟨hw, x, rfl⟩, rfl⟩
      exact ⟨x, fun i => by simpa [G] using hw i, by simp [G]⟩
  rw [himage, hrange]
  exact (hQ.inter (isConvexPolyhedron_univ.image_of_finiteDimensional H)).image_of_finiteDimensional
    _

end TauCeti

namespace Matrix

variable {ι κ : Type*} [Finite ι] [Fintype κ]

/-- **The feasible right-hand sides of a linear system form a convex polyhedron.** For a real
matrix `M`, the set of `r` for which `M *ᵥ x ≤ r` has a solution is a convex polyhedron: it is the
projection of the convex polyhedron `{(x, r) | M *ᵥ x ≤ r}`. -/
theorem isConvexPolyhedron_setOf_exists_mulVec_le (M : Matrix ι κ ℝ) :
    TauCeti.IsConvexPolyhedron {r : ι → ℝ | ∃ x, M *ᵥ x ≤ r} := by
  let g (i : ι) : (κ → ℝ) × (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (LinearMap.proj i ∘ₗ
      (M.mulVecLin ∘ₗ LinearMap.fst ℝ _ _ - LinearMap.snd ℝ _ _))).toContinuousAffineMap
  convert (TauCeti.isConvexPolyhedron_setOf_forall g).image
    (LinearMap.snd ℝ (κ → ℝ) (ι → ℝ)).toAffineMap using 1
  ext r
  simp [g, Pi.le_def]

end Matrix
