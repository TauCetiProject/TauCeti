/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Homotopy.HomotopyClassGroup.Basic
import TauCeti.Topology.Homotopy.Affine

/-!
# Uniformly close maps into a closed subgroup of the unitary group are homotopic

Let `G` be a closed subgroup of `U(n)`. There is an `ε > 0`, depending only on `G`, such that two
continuous maps `f, g : X → G` from any space with `‖f x - g x‖ < ε` for all `x` are homotopic
(`ClosedSubgroup.exists_pos_forall_homotopic_of_norm_sub_lt`). Indeed the segment from `f x` to
`g x` stays in the neighbourhood of `G` on which the nearest-point retraction
`ClosedSubgroup.matrixNearestPoint` is continuous, and the retraction moves the affine homotopy
into `G`. Homotopies into `G` are built from matrix-valued maps by
`ClosedSubgroup.homotopic_of_continuous_coe`.

Consequently, if continuous maps into `G` converge uniformly, then their homotopy classes are
eventually that of the limit (`ClosedSubgroup.exists_eventually_mk_eq_of_tendstoUniformly`).
-/

public section

noncomputable section

open Filter Metric Set TauCeti
open scoped Matrix.Norms.Frobenius Topology unitInterval

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}

/-- A continuous matrix-valued map on `I × X` with values in `G` is a homotopy between the maps
`X → G` that it restricts to at times `0` and `1`. -/
theorem homotopic_of_continuous_coe {X : Type*} [TopologicalSpace X] {f g : C(X, G)}
    {H : I × X → Matrix n n 𝕜} (hH : Continuous H)
    (hG : ∀ q, H q ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (h₀ : ∀ x, H (0, x) = ((f x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
    (h₁ : ∀ x, H (1, x) = ((g x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) : f.Homotopic g := by
  obtain ⟨K, hK⟩ := exists_continuousMap_coe_eq hH hG
  exact ⟨⟨K, fun x ↦ Subtype.ext (Subtype.ext ((hK _).trans (h₀ x))),
    fun x ↦ Subtype.ext (Subtype.ext ((hK _).trans (h₁ x)))⟩⟩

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
  refine homotopic_of_continuous_coe
    (hπ.continuousOn.comp_continuous (map_continuous H) hH) (fun _ ↦ G.matrixNearestPoint_mem _)
    (fun x ↦ ?_) fun x ↦ ?_
  · rw [Function.comp_apply, H.apply_zero]
    exact G.matrixNearestPoint_coe (f x).property
  · rw [Function.comp_apply, H.apply_one]
    exact G.matrixNearestPoint_coe (g x).property

/-- **Homotopy classes are locally constant under uniform convergence.** If continuous maps `W j`
with values in `G` converge uniformly to `f`, then `f` is a continuous map into `G`, and its
homotopy class is eventually that of `W j`. The class of `W j` is given as `c j`. -/
theorem exists_eventually_mk_eq_of_tendstoUniformly {X ι : Type*} [TopologicalSpace X]
    {l : Filter ι} [l.NeBot] {W : ι → X → Matrix n n 𝕜} {f : X → Matrix n n 𝕜}
    {c : ι → HomotopyClassGroup X G} (hW : ∀ j, Continuous (W j))
    (hWG : ∀ j x, W j x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hf : TendstoUniformly W f l)
    (hc : ∀ j (h : C(X, G)), (∀ x, ((h x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = W j x) →
      HomotopyClassGroup.mk X G h = c j) :
    ∃ g : C(X, G), (∀ x, ((g x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = f x) ∧
      ∀ᶠ j in l, c j = HomotopyClassGroup.mk X G g := by
  obtain ⟨ε, hε, hεG⟩ := G.exists_pos_forall_homotopic_of_norm_sub_lt
  obtain ⟨g, hg⟩ := exists_continuousMap_coe_eq (G := G)
    (hf.continuous (Eventually.of_forall hW).frequently) fun x ↦
      G.isCompact_image_coe_matrix.isClosed.mem_of_tendsto (hf.tendsto_at x)
        (Eventually.of_forall fun j ↦ hWG j x)
  refine ⟨g, hg, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hf ε hε] with j hj
  obtain ⟨h, hh⟩ := exists_continuousMap_coe_eq (G := G) (hW j) (hWG j)
  rw [← hc j h hh]
  refine HomotopyClassGroup.mk_eq_mk_iff.2 (hεG _ _ fun x ↦ ?_)
  rw [hg, hh, ← dist_eq_norm, dist_comm]
  exact hj x

end ClosedSubgroup
