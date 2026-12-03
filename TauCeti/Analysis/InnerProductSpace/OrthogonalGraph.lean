/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Function

/-!
# Orthogonal projection of sets with bounded normal chords

A set whose chords have sufficiently small orthogonal component is a Lipschitz graph over
its projection onto a subspace. The horizontal projection has a quantitative Lipschitz inverse,
and when the orthogonal complement is finite-dimensional, the height extends to the subspace.
-/

public noncomputable section

open Function Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal graph over the horizontal projection of a set, with quantitative bounds on
both its height function and the inverse of the horizontal projection. -/
structure OrthogonalGraphSelection (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : Set E) (L : ℝ≥0) where
  /-- The normal height as a function of the horizontal coordinates. -/
  height : S → Sᗮ
  /-- The height is Lipschitz over the projection of the set. -/
  lipschitzOn_height : LipschitzOnWith L height (S.orthogonalProjectionOnto '' A)
  /-- The projection on the selected set is injective with a Lipschitz inverse. -/
  antilipschitz_projection : AntilipschitzWith (1 + L)
    (fun x : A ↦ S.orthogonalProjectionOnto (x : E))
  /-- The graph over the projected set is exactly the selected set. -/
  graph_eq : A = (fun z : S ↦ (z : E) + (height z : E)) '' (S.orthogonalProjectionOnto '' A)

variable {S : Submodule ℝ E} [S.HasOrthogonalProjection] {A : Set E} {L : ℝ≥0}

/-- Horizontal projection is injective on the selected points. -/
theorem OrthogonalGraphSelection.injOn_projection (h : OrthogonalGraphSelection S A L) :
    InjOn S.orthogonalProjectionOnto A := by
  intro x hx y hy hxy
  exact congrArg Subtype.val (h.antilipschitz_projection.injective (a₁ := ⟨x, hx⟩)
    (a₂ := ⟨y, hy⟩) hxy)

/-- The inverse of horizontal projection is Lipschitz over the projected set. -/
theorem OrthogonalGraphSelection.lipschitzOn_invProjection (h : OrthogonalGraphSelection S A L) :
    LipschitzOnWith (1 + L) (invFunOn S.orthogonalProjectionOnto A)
      (S.orthogonalProjectionOnto '' A) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [h.injOn_projection.leftInvOn_invFunOn hx, h.injOn_projection.leftInvOn_invFunOn hy]
  exact h.antilipschitz_projection.le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩

/-- Extend the height to the entire horizontal space, with the finite-dimensional extension
constant for the normal space. The extended graph contains the selected points. -/
theorem OrthogonalGraphSelection.exists_lipschitz_extension [FiniteDimensional ℝ Sᗮ]
    (h : OrthogonalGraphSelection S A L) :
    ∃ g : S → Sᗮ, LipschitzWith (lipschitzExtensionConstant ↥Sᗮ * L) g ∧
      EqOn g h.height (S.orthogonalProjectionOnto '' A) ∧
      A ⊆ range (fun z : S ↦ (z : E) + (g z : E)) := by
  obtain ⟨g, hg, heq⟩ := h.lipschitzOn_height.extend_finite_dimension
  refine ⟨g, hg, heq.symm, ?_⟩
  rw [h.graph_eq]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_⟩
  change (z : E) + (g z : E) = (z : E) + (h.height z : E)
  rw [← heq hz]

private theorem dist_le_add_dist_projections (x y : E) :
    dist x y ≤ dist (S.orthogonalProjectionOnto x) (S.orthogonalProjectionOnto y) +
      dist (Sᗮ.orthogonalProjectionOnto x) (Sᗮ.orthogonalProjectionOnto y) := by
  simp only [dist_eq_norm, ← map_sub]
  change ‖x - y‖ ≤ ‖S.starProjection (x - y)‖ + ‖Sᗮ.starProjection (x - y)‖
  calc
    ‖x - y‖ = ‖S.starProjection (x - y) + Sᗮ.starProjection (x - y)‖ :=
      congrArg norm (S.starProjection_add_starProjection_orthogonal (x - y)).symm
    _ ≤ _ := norm_add_le _ _

/-- If every chord of a set has vertical part of norm at most `L / (1 + L)` times the chord
length, the set is a graph of an `L`-Lipschitz function over its horizontal projection. -/
theorem nonempty_orthogonalGraphSelection_of_normalChord_le
    (h : ∀ x ∈ A, ∀ y ∈ A,
      ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) / (1 + L) * dist x y) :
    Nonempty (OrthogonalGraphSelection S A L) := by
  let p := S.orthogonalProjectionOnto
  let q := Sᗮ.orthogonalProjectionOnto
  have hv (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) :
      dist (q x) (q y) ≤ (L : ℝ) * dist (p x) (p y) := by
    have hq : dist (q x) (q y) = ‖Sᗮ.starProjection (x - y)‖ := by
      rw [dist_eq_norm, ← map_sub]
      rfl
    have hm : dist (q x) (q y) * (1 + (L : ℝ)) ≤ (L : ℝ) * dist x y := by
      rw [hq, ← le_div_iff₀ (by positivity : 0 < 1 + (L : ℝ))]
      simpa only [div_mul_eq_mul_div] using h x hx y hy
    have hsum := mul_le_mul_of_nonneg_left (dist_le_add_dist_projections (S := S) x y) L.coe_nonneg
    have hcomp : dist (q x) (q y) * (1 + (L : ℝ)) ≤
        (L : ℝ) * (dist (p x) (p y) + dist (q x) (q y)) := hm.trans hsum
    linarith only [hcomp]
  have hp : AntilipschitzWith (1 + L) (fun x : A ↦ p (x : E)) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have hsum : dist (x : E) (y : E) ≤
        dist (p x) (p y) + (L : ℝ) * dist (p x) (p y) :=
      (dist_le_add_dist_projections (S := S) (x : E) (y : E)).trans
        (add_le_add le_rfl (hv x x.property y y.property))
    simpa only [Subtype.dist_eq, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul] using hsum
  have hinj : InjOn p A := fun _ hx _ hy heq ↦
    congrArg Subtype.val (hp.injective (a₁ := ⟨_, hx⟩) (a₂ := ⟨_, hy⟩) heq)
  let f : S → Sᗮ := q ∘ invFunOn p A
  have hsplit (x : E) (hx : x ∈ A) : (p x : E) + (f (p x) : E) = x := by
    change (p x : E) + (q (invFunOn p A (p x)) : E) = x
    rw [hinj.leftInvOn_invFunOn hx]
    exact S.starProjection_add_starProjection_orthogonal x
  refine ⟨⟨f, ?_, hp, ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (q (invFunOn p A (p x))) (q (invFunOn p A (p y))) ≤
      (L : ℝ) * dist (p x) (p y)
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy]
    exact hv x hx y hy
  · ext x
    refine ⟨fun hx ↦ ⟨p x, mem_image_of_mem p hx, hsplit x hx⟩, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change (p y : E) + (f (p y) : E) ∈ A
    rwa [hsplit y hy]

end TauCeti
