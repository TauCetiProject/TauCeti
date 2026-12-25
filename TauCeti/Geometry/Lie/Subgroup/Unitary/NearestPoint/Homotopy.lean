/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
import TauCeti.Topology.Homotopy.Affine

/-!
# Uniformly close maps into a closed subgroup of the unitary group are homotopic

Let `G` be a closed subgroup of `U(n)`. There is an `ε > 0`, depending only on `G`, such that two
continuous maps `f, g : X → G` from any space with `‖f x - g x‖ < ε` for all `x` are homotopic
(`ClosedSubgroup.exists_pos_forall_homotopic_of_norm_sub_lt`). Indeed the segment from `f x` to
`g x` stays in the neighbourhood of `G` on which the nearest-point retraction
`ClosedSubgroup.matrixNearestPoint` is continuous, and the retraction moves the affine homotopy
into `G`.

The file also packages a continuous matrix-valued map with values in `G` as a continuous map into
`G` (`ClosedSubgroup.exists_continuousMap_coe_eq`).
-/

public section

noncomputable section

open Metric Set
open scoped Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}

/-- A continuous matrix-valued map with values in `G` is a continuous map into `G`. -/
theorem exists_continuousMap_coe_eq {X : Type*} [TopologicalSpace X] {f : X → Matrix n n 𝕜}
    (hf : Continuous f)
    (hG : ∀ x, f x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∃ g : C(X, G), ∀ x, ((g x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = f x := by
  choose g hgG hg using hG
  exact ⟨⟨fun x ↦ ⟨g x, hgG x⟩, continuous_induced_rng.2 (continuous_induced_rng.2
    (hf.congr fun x ↦ (hg x).symm))⟩, hg⟩

variable (G) in
/-- **Uniformly close maps into `G` are homotopic.** For a closed subgroup `G` of `U(n)` there is
`ε > 0` such that any two continuous maps `f, g : X → G` with `‖f x - g x‖ < ε` for all `x`, in the
Frobenius norm, are homotopic. -/
theorem exists_pos_forall_homotopic_of_norm_sub_lt :
    ∃ ε > 0, ∀ {X : Type*} [TopologicalSpace X] (f g : C(X, G)),
      (∀ x : X, ‖((f x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) -
        ((g x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)‖ < ε) → f.Homotopic g := by
  obtain ⟨ε, hε, hπ, -, -⟩ := G.exists_pos_contDiffOn_matrixNearestPoint
  refine ⟨ε, hε, fun {X} _ f g hfg ↦ ?_⟩
  let ι : C(G, Matrix n n 𝕜) := ⟨fun x ↦ ((x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜),
    continuous_subtypeVal.comp continuous_subtypeVal⟩
  let H := ContinuousMap.Homotopy.affine (ι.comp f) (ι.comp g)
  have hH : ∀ q, H q ∈
      thickening ε (((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) := fun q ↦
    mem_thickening_iff.2 ⟨ι (g q.2), mem_image_of_mem _ (g q.2).property,
      (ContinuousMap.Homotopy.dist_affine_apply_right_le _ _ q).trans_lt
        (by rw [dist_eq_norm]; exact hfg q.2)⟩
  obtain ⟨K, hK⟩ := exists_continuousMap_coe_eq (G := G)
    (hπ.continuousOn.comp_continuous (map_continuous H) hH) fun _ ↦ G.matrixNearestPoint_mem _
  refine ⟨⟨K, fun x ↦ ?_, fun x ↦ ?_⟩⟩ <;> refine Subtype.ext (Subtype.ext ((hK _).trans ?_))
  · rw [Function.comp_apply, H.apply_zero]
    exact G.matrixNearestPoint_coe (f x).property
  · rw [Function.comp_apply, H.apply_one]
    exact G.matrixNearestPoint_coe (g x).property

end ClosedSubgroup
