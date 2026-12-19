/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Chord
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Function
import TauCeti.Analysis.Normed.Module.Ball.LipschitzExtension

/-!
# Orthogonal projection of sets with bounded normal chords

A set whose normal chords are bounded by `L` times its horizontal chords is a Lipschitz graph
over its projection onto a subspace. Its canonical height and the inverse of horizontal
projection are Lipschitz, and a finite-dimensional normal space permits extending the height.
When the selected heights lie in a fixed closed ball, the extended height can take values in
that ball with twice the extension constant.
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
structure IsOrthogonalLipschitzGraph (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (A : Set E) (L : ℝ≥0) : Prop where
  /-- The normal chord is bounded by the horizontal chord times the slope. -/
  normalChord_le : ∀ x ∈ A, ∀ y ∈ A,
    ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) * ‖S.starProjection (x - y)‖
  /-- Horizontal projection is injective with a Lipschitz inverse. -/
  antilipschitzWith_domRestrict_orthogonalProjectionOnto :
    AntilipschitzWith (1 + L) (A.domRestrict S.orthogonalProjectionOnto)

variable {S : Submodule ℝ E} [S.HasOrthogonalProjection] {A : Set E} {L : ℝ≥0}

/-- Horizontal projection is injective on the selected points. -/
theorem IsOrthogonalLipschitzGraph.injOn_orthogonalProjectionOnto
    (h : IsOrthogonalLipschitzGraph S A L) :
    InjOn S.orthogonalProjectionOnto A :=
  injOn_iff_injective.2 h.antilipschitzWith_domRestrict_orthogonalProjectionOnto.injective

/-- The inverse of horizontal projection is Lipschitz over the projected set. -/
theorem IsOrthogonalLipschitzGraph.lipschitzOnWith_invFunOn_orthogonalProjectionOnto
    (h : IsOrthogonalLipschitzGraph S A L) :
    LipschitzOnWith (1 + L) (invFunOn S.orthogonalProjectionOnto A)
      (S.orthogonalProjectionOnto '' A) :=
  lipschitzOnWith_iff_restrict.2
    (h.antilipschitzWith_domRestrict_orthogonalProjectionOnto.to_rightInvOn'
      (surjOn_image _ _).mapsTo_invFunOn (surjOn_image _ _).rightInvOn_invFunOn)

/-- The canonical height is `L`-Lipschitz on the horizontal projection of the set. -/
theorem IsOrthogonalLipschitzGraph.lipschitzOnWith_orthogonalGraphHeight
    (h : IsOrthogonalLipschitzGraph S A L) :
    LipschitzOnWith L (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [S.orthogonalGraphHeight_orthogonalProjectionOnto h.injOn_orthogonalProjectionOnto hx,
    S.orthogonalGraphHeight_orthogonalProjectionOnto h.injOn_orthogonalProjectionOnto hy]
  simpa only [S.dist_orthogonalProjectionOnto, Sᗮ.dist_orthogonalProjectionOnto]
    using h.normalChord_le x hx y hy

/-- The graph of the canonical height over the projected set is exactly the selected set. -/
theorem IsOrthogonalLipschitzGraph.graph_eq (h : IsOrthogonalLipschitzGraph S A L) :
    A = (fun z : S ↦ (z : E) + (S.orthogonalGraphHeight A z : E)) ''
      (S.orthogonalProjectionOnto '' A) := by
  ext x
  refine ⟨fun hx ↦ ⟨S.orthogonalProjectionOnto x, mem_image_of_mem _ hx,
    by simp [h.injOn_orthogonalProjectionOnto, hx]⟩, ?_⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simp [h.injOn_orthogonalProjectionOnto, hy]

/-- Membership in the selected set is membership in the graph over its horizontal projection. -/
theorem IsOrthogonalLipschitzGraph.mem_iff (h : IsOrthogonalLipschitzGraph S A L) {x : E} :
    x ∈ A ↔ ∃ z ∈ S.orthogonalProjectionOnto '' A,
      (z : E) + (S.orthogonalGraphHeight A z : E) = x := by
  nth_rw 1 [h.graph_eq]
  exact Set.mem_image _ _ _

/-- Extend the height to the entire horizontal space, with the finite-dimensional extension
constant for the normal space. The extended graph contains the selected points. -/
theorem IsOrthogonalLipschitzGraph.exists_lipschitz_extension [FiniteDimensional ℝ Sᗮ]
    (h : IsOrthogonalLipschitzGraph S A L) :
    ∃ g : S → Sᗮ, LipschitzWith (lipschitzExtensionConstant ↥Sᗮ * L) g ∧
      EqOn g (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A) ∧
      A ⊆ range (fun z : S ↦ (z : E) + (g z : E)) := by
  obtain ⟨g, hg, heq⟩ := h.lipschitzOnWith_orthogonalGraphHeight.extend_finite_dimension
  refine ⟨g, hg, heq.symm, ?_⟩
  intro x hx
  refine ⟨S.orthogonalProjectionOnto x, ?_⟩
  dsimp only
  rw [← heq (mem_image_of_mem _ hx)]
  simp [h.injOn_orthogonalProjectionOnto, hx]

/-- Extend the height to the entire horizontal space while retaining the closed-ball bound.
The extended graph contains the selected points, with twice the Lipschitz extension constant. -/
theorem IsOrthogonalLipschitzGraph.exists_lipschitz_extension_mem_closedBall
    [FiniteDimensional ℝ Sᗮ] (hA : IsOrthogonalLipschitzGraph S A L)
    (c : Sᗮ) {q : ℝ} (hq : 0 ≤ q)
    (hheight : ∀ z ∈ A, dist (Sᗮ.orthogonalProjectionOnto z) c ≤ q) :
    ∃ u : S → Sᗮ, LipschitzWith (2 * (lipschitzExtensionConstant Sᗮ * L)) u ∧
      EqOn u (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A) ∧
      A ⊆ range (fun z : S ↦ (z : E) + (u z : E)) ∧ ∀ z, u z ∈ Metric.closedBall c q := by
  have hball : MapsTo (S.orthogonalGraphHeight A) (S.orthogonalProjectionOnto '' A)
      (Metric.closedBall c q) := by
    refine Set.mapsTo_image_iff.mpr fun x hx ↦ ?_
    rw [Function.comp_apply,
      S.orthogonalGraphHeight_orthogonalProjectionOnto hA.injOn_orthogonalProjectionOnto hx]
    exact Metric.mem_closedBall.mpr (hheight x hx)
  obtain ⟨u, hu, he, hb⟩ :=
    hA.lipschitzOnWith_orthogonalGraphHeight.extend_finite_dimension_mem_closedBall hq hball
  refine ⟨u, hu, he, ?_, hb⟩
  intro x hx
  obtain ⟨z, hz, hzx⟩ := hA.mem_iff.mp hx
  exact ⟨z, (congrArg (fun w : Sᗮ ↦ (z : E) + (w : E)) (he hz)).trans hzx⟩

/-- The natural slope bound constructs an orthogonal Lipschitz graph. -/
theorem isOrthogonalLipschitzGraph_of_normalChord_le
    (h : ∀ x ∈ A, ∀ y ∈ A,
      ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) * ‖S.starProjection (x - y)‖) :
    IsOrthogonalLipschitzGraph S A L := by
  refine ⟨h, AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_⟩
  have hv : dist (Sᗮ.orthogonalProjectionOnto (x : E)) (Sᗮ.orthogonalProjectionOnto (y : E)) ≤
      (L : ℝ) * dist (S.orthogonalProjectionOnto (x : E)) (S.orthogonalProjectionOnto (y : E)) := by
    simpa only [S.dist_orthogonalProjectionOnto, Sᗮ.dist_orthogonalProjectionOnto]
      using h x x.property y y.property
  have hsum := (S.dist_le_dist_orthogonalProjectionOnto_add_dist (x : E) (y : E)).trans
    (add_le_add le_rfl hv)
  simpa only [Subtype.dist_eq, domRestrict_apply, NNReal.coe_add, NNReal.coe_one,
    add_mul, one_mul] using hsum

/-- Bounding the normal part by `L / (1 + L)` times the whole chord is a sufficient
condition for an `L`-Lipschitz graph. -/
theorem isOrthogonalLipschitzGraph_of_normalChord_le_mul_dist
    (h : ∀ x ∈ A, ∀ y ∈ A,
      ‖Sᗮ.starProjection (x - y)‖ ≤ (L : ℝ) / (1 + L) * dist x y) :
    IsOrthogonalLipschitzGraph S A L := by
  apply isOrthogonalLipschitzGraph_of_normalChord_le
  intro x hx y hy
  have htri := S.dist_le_dist_orthogonalProjectionOnto_add_dist x y
  rw [S.dist_orthogonalProjectionOnto, Sᗮ.dist_orthogonalProjectionOnto] at htri
  have hn := (h x hx y hy).trans (mul_le_mul_of_nonneg_left htri (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + (L : ℝ))] at hn
  linarith

end TauCeti
