/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.JordanCurve.Sides
import TauCeti.AlgebraicTopology.Sphere.CircleEmbedding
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

* `TauCeti.hasJordanSeparation_sphere`: the unit sphere of a three-dimensional real inner product
  space has Jordan separation.
* `TauCeti.instHasJordanSeparationSphere`: the unit sphere of
  `EuclideanSpace ℝ (Fin 3)` has Jordan separation.
-/

public section

open Metric Module Set
open scoped RealInnerProductSpace

namespace TauCeti

/-- **The 2-sphere has Jordan separation.** Every Jordan curve in the unit sphere of a
three-dimensional real inner product space has a pair of sides. -/
theorem hasJordanSeparation_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 3)] : HasJordanSeparation (sphere (0 : E) 1) where
  exists_isSidePair {C} hC := by
    -- The curve misses a point `v` of the sphere, since the sphere is simply connected.
    have hrank : 2 < Module.rank ℝ E := by
      have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 2
      rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ E = 3)]
      norm_num
    obtain ⟨e⟩ := isJordanCurve_iff.mp hC
    let γ : sphere (0 : ℂ) 1 → sphere (0 : E) 1 :=
      Subtype.val ∘ e.symm ∘ sphereCircleHomeomorph 0 one_pos
    have hγ : range γ = C := by
      simp [γ, range_comp, (sphereCircleHomeomorph 0 one_pos).range_coe, e.symm.range_coe]
    obtain ⟨v, hv⟩ := not_forall.mp (not_surjective_of_continuous_injective_circle_sphere hrank
      (γ := γ) (by fun_prop) (Subtype.val_injective.comp (e.symm.injective.comp
        (sphereCircleHomeomorph 0 one_pos).injective)))
    replace hv : v ∉ C := hγ ▸ hv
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
