/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.JordanCurve.Sides
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.InnerProductSpace.Hemisphere

/-!
# The 2-sphere has Jordan separation

The unit sphere `S²` of a three-dimensional real inner product space has Jordan separation
(`TauCeti.hasJordanSeparation_sphere`). A Jordan curve `C ⊆ S²` misses some point `v`, and by the
Schoenflies theorem on the sphere a homeomorphism of `S²` carries the great circle orthogonal to `v`
onto `C`. The two open hemispheres cut out by the great circle are a pair of sides of it
(`TauCeti.isSidePair_setOf_inner_eq_zero`), and their images are a pair of sides of `C`.

With `TauCeti.HasJordanSeparation.of_isOpenEmbedding` it follows that every space admitting an open
embedding into `S²` has Jordan separation, such as an open subset of the sphere.

## Main results

* `TauCeti.isSidePair_setOf_inner_eq_zero`: the open hemispheres around `p` and `-p` are a pair
  of sides of the equator.
* `TauCeti.hasJordanSeparation_sphere`: the unit sphere of a three-dimensional real inner product
  space has Jordan separation.
* `TauCeti.instHasJordanSeparationSphere`: the unit sphere of
  `EuclideanSpace ℝ (Fin 3)` has Jordan separation.
-/

public section

open Metric Module Set
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The open hemispheres around `p` and `-p` are a pair of sides of the equator.** They are
disjoint open subsets of the unit sphere covering the complement of the equator `{x | ⟪x, p⟫ = 0}`,
and every point of the equator is a limit of points of each of them. -/
theorem isSidePair_setOf_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : sphere (0 : E) 1) :
    IsSidePair {x : sphere (0 : E) 1 | ⟪(x : E), (p : E)⟫ = 0}
      {x | 0 < ⟪(x : E), (p : E)⟫} {x | ⟪(x : E), (p : E)⟫ < 0} := by
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪(x : E), (p : E)⟫ := by fun_prop
  -- The equator of `q` is the frontier of the closed hemisphere around `q`, hence also of its
  -- complement, the open hemisphere around `-q`.
  have hneg (q : sphere (0 : E) 1) :
      {x : sphere (0 : E) 1 | ⟪(x : E), (q : E)⟫ = 0} ⊆
        closure {x | ⟪(x : E), (q : E)⟫ < 0} := by
    intro x (hx : ⟪(x : E), (q : E)⟫ = 0)
    have : x ∈ frontier {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), (q : E)⟫}ᶜ := by
      rw [frontier_compl, frontier_setOf_inner_nonneg, range_equatorInclusion]
      simp [hx]
    simpa [compl_ofPred] using frontier_subset_closure this
  refine
    { isOpen_left := isOpen_lt continuous_const hc
      isOpen_right := isOpen_lt hc continuous_const
      disjoint := Set.disjoint_left.2 fun _ (h₁ : 0 < _) (h₂ : _ < 0) ↦ lt_asymm h₁ h₂
      union_eq := Set.ext fun x ↦ ?_
      subset_closure_left := fun x hx ↦ ?_
      subset_closure_right := hneg p }
  · simp only [mem_union, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  · simpa using hneg (-p) (by simpa using hx)

/-- **The 2-sphere has Jordan separation.** Every Jordan curve in the unit sphere of a
three-dimensional real inner product space has a pair of sides. -/
theorem hasJordanSeparation_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 3)] : HasJordanSeparation (sphere (0 : E) 1) where
  exists_isSidePair {C} hC := by
    -- The curve misses a point `v` of the sphere, since the sphere is simply connected.
    obtain ⟨v, hv⟩ := hC.exists_notMem_sphere
    -- A homeomorphism `H` of the sphere carries the great circle orthogonal to `v` onto `C`, so
    -- the images of the two open hemispheres are sides of `C`.
    obtain ⟨H, -, hH⟩ := hC.exists_homeomorph_image_inner_eq_zero hv
    have hG : H.symm '' C = {x : sphere (0 : E) 1 | ⟪(x : E), (v : E)⟫ = 0} := by
      rw [← hH, H.image_symm, H.preimage_image]
    exact ⟨_, _, IsSidePair.preimage H.symm.isOpenEmbedding
      (by rw [hG]; exact isSidePair_setOf_inner_eq_zero v)⟩

/-- The unit sphere of `EuclideanSpace ℝ (Fin 3)` has Jordan separation. -/
instance instHasJordanSeparationSphere :
    HasJordanSeparation (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  hasJordanSeparation_sphere

end TauCeti
