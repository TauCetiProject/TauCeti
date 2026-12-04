/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Chord
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Function

/-!
# Orthogonal projection of sets with bounded normal chords

A set whose normal chords are bounded by `L` times its horizontal chords is a Lipschitz graph
over its projection onto a subspace. Its canonical height and the inverse of horizontal
projection are Lipschitz, and a finite-dimensional normal space permits extending the height.
The stronger bound by `L / (1 + L)` times the full chord length is a sufficient criterion.
-/

public noncomputable section

open Function Set
open scoped NNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The canonical normal height, obtained by inverting horizontal projection on the set.
Only its values on the projected set are geometrically meaningful. -/
def orthogonalGraphHeight (S : Submodule ℝ E) [S.HasOrthogonalProjection] (A : Set E) : S → Sᗮ :=
  Sᗮ.orthogonalProjectionOnto ∘ invFunOn S.orthogonalProjectionOnto A

/-- The defining formula for the canonical normal height. -/
theorem orthogonalGraphHeight_def (S : Submodule ℝ E) [S.HasOrthogonalProjection] (A : Set E) :
    S.orthogonalGraphHeight A =
      Sᗮ.orthogonalProjectionOnto ∘ invFunOn S.orthogonalProjectionOnto A :=
  (rfl)

/-- The height of the projection of a point in the set is its normal component, provided
horizontal projection is injective on the set. -/
@[simp]
theorem orthogonalGraphHeight_orthogonalProjectionOnto
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] {A : Set E}
    (h : InjOn S.orthogonalProjectionOnto A) {x : E} (hx : x ∈ A) :
    S.orthogonalGraphHeight A (S.orthogonalProjectionOnto x) = Sᗮ.orthogonalProjectionOnto x := by
  simp only [orthogonalGraphHeight_def, comp_apply, h.leftInvOn_invFunOn hx]

end Submodule

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set is an orthogonal Lipschitz graph when its normal chords obey the slope bound and
horizontal projection has a quantitative Lipschitz inverse. This predicate carries no choice
of height outside the projected set. -/
structure OrthogonalGraphSelection (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : Set E) (L : ℝ≥0) : Prop where
  /-- The normal chord is bounded by the horizontal chord times the slope. -/
  normalChord_le : ∀ x ∈ A, ∀ y ∈ A,
    ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) * ‖S.starProjection (x - y)‖
  /-- Horizontal projection is injective with a Lipschitz inverse. -/
  antilipschitz_projection : AntilipschitzWith (1 + L) (A.domRestrict S.orthogonalProjectionOnto)

variable {S : Submodule ℝ E} [S.HasOrthogonalProjection] {A : Set E} {L : ℝ≥0}

/-- Horizontal projection is injective on the selected points. -/
theorem OrthogonalGraphSelection.injOn_projection (h : OrthogonalGraphSelection S A L) :
    InjOn S.orthogonalProjectionOnto A :=
  injOn_iff_injective.2 h.antilipschitz_projection.injective

/-- The inverse of horizontal projection is Lipschitz over the projected set. -/
theorem OrthogonalGraphSelection.lipschitzOnWith_invFunOn_projection
    (h : OrthogonalGraphSelection S A L) :
    LipschitzOnWith (1 + L) (invFunOn S.orthogonalProjectionOnto A)
      (S.orthogonalProjectionOnto '' A) :=
  lipschitzOnWith_iff_restrict.2 (h.antilipschitz_projection.to_rightInvOn'
    (surjOn_image _ _).mapsTo_invFunOn (surjOn_image _ _).rightInvOn_invFunOn)

/-- The canonical height is `L`-Lipschitz on the horizontal projection of the set. -/
theorem OrthogonalGraphSelection.lipschitzOnWith_height (h : OrthogonalGraphSelection S A L) :
    LipschitzOnWith L (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [S.orthogonalGraphHeight_orthogonalProjectionOnto h.injOn_projection hx,
    S.orthogonalGraphHeight_orthogonalProjectionOnto h.injOn_projection hy]
  simpa only [dist_eq_norm, ← map_sub, ← Submodule.norm_coe,
    Submodule.coe_orthogonalProjectionOnto_apply] using h.normalChord_le x hx y hy

/-- The graph of the canonical height over the projected set is exactly the selected set. -/
theorem OrthogonalGraphSelection.graph_eq (h : OrthogonalGraphSelection S A L) :
    A = (fun z : S ↦ (z : E) + (S.orthogonalGraphHeight A z : E)) ''
      (S.orthogonalProjectionOnto '' A) := by
  ext x
  refine ⟨fun hx ↦ ⟨S.orthogonalProjectionOnto x, mem_image_of_mem _ hx,
    by simp [h.injOn_projection, hx]⟩, ?_⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simp [h.injOn_projection, hy]

/-- Membership in the selected set is membership in the graph over its horizontal projection. -/
theorem OrthogonalGraphSelection.mem_iff (h : OrthogonalGraphSelection S A L) {x : E} :
    x ∈ A ↔ ∃ z ∈ S.orthogonalProjectionOnto '' A,
      (z : E) + (S.orthogonalGraphHeight A z : E) = x := by
  conv_lhs => rw [h.graph_eq]
  rfl

/-- Extend the height to the entire horizontal space, with the finite-dimensional extension
constant for the normal space. The extended graph contains the selected points. -/
theorem OrthogonalGraphSelection.exists_lipschitz_extension [FiniteDimensional ℝ Sᗮ]
    (h : OrthogonalGraphSelection S A L) :
    ∃ g : S → Sᗮ, LipschitzWith (lipschitzExtensionConstant ↥Sᗮ * L) g ∧
      EqOn g (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A) ∧
      A ⊆ range (fun z : S ↦ (z : E) + (g z : E)) := by
  obtain ⟨g, hg, heq⟩ := h.lipschitzOnWith_height.extend_finite_dimension
  refine ⟨g, hg, heq.symm, ?_⟩
  intro x hx
  refine ⟨S.orthogonalProjectionOnto x, ?_⟩
  dsimp only
  rw [← heq (mem_image_of_mem _ hx)]
  simp [h.injOn_projection, hx]

/-- The natural slope bound constructs an orthogonal Lipschitz graph. -/
theorem orthogonalGraphSelection_of_normalChord_le
    (h : ∀ x ∈ A, ∀ y ∈ A,
      ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) * ‖S.starProjection (x - y)‖) :
    OrthogonalGraphSelection S A L := by
  refine ⟨h, AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_⟩
  have hv : dist (Sᗮ.orthogonalProjectionOnto (x : E)) (Sᗮ.orthogonalProjectionOnto (y : E)) ≤
      (L : ℝ) * dist (S.orthogonalProjectionOnto (x : E)) (S.orthogonalProjectionOnto (y : E)) := by
    simpa only [dist_eq_norm, ← map_sub, ← Submodule.norm_coe,
      Submodule.coe_orthogonalProjectionOnto_apply] using h x x.property y y.property
  have hsum := (S.dist_le_dist_orthogonalProjection_add (x : E) (y : E)).trans
    (add_le_add le_rfl hv)
  simpa only [Subtype.dist_eq, domRestrict_apply, NNReal.coe_add, NNReal.coe_one,
    add_mul, one_mul] using hsum

/-- Bounding the normal part by `L / (1 + L)` times the whole chord is a sufficient
condition for an `L`-Lipschitz graph. -/
theorem orthogonalGraphSelection_of_normalChord_le_mul_dist
    (h : ∀ x ∈ A, ∀ y ∈ A,
      ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) / (1 + L) * dist x y) :
    OrthogonalGraphSelection S A L := by
  have hθ : (L : ℝ) / (1 + L) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hc : (Real.toNNReal (1 - (L : ℝ) / (1 + L)))⁻¹ = 1 + L := by
    apply NNReal.coe_injective
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (sub_pos.2 hθ).le, NNReal.coe_add, NNReal.coe_one]
    field_simp
    ring
  have hp := S.antilipschitzWith_orthogonalProjectionOnto_of_normalChord_le hθ h
  rw [hc] at hp
  apply orthogonalGraphSelection_of_normalChord_le
  intro x hx y hy
  have hd := hp.le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Subtype.dist_eq, domRestrict_apply, NNReal.coe_add, NNReal.coe_one,
    dist_eq_norm, ← map_sub, ← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    at hd
  exact (h x hx y hy).trans <| by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + (L : ℝ)), dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg]

end TauCeti
