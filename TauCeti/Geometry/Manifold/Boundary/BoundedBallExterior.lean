/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

/-!
# The exterior of a bounded embedded ball

Deleting an embedded open ball from a manifold is the first step of a connected sum. The ball is
usually given by an embedding `e` of an open ball of some radius `R > 1` in
`EuclideanSpace ℝ (Fin n)` into an `n`-manifold `M`, and the image of the open unit ball is deleted;
the condition `1 < R` leaves a collar of the unit sphere outside the deleted ball. This file puts a
manifold-with-boundary structure on the complement. The embedded open ball, unit sphere, closed ball
and their membership criteria are defined in every dimension and for every `R`.

For `1 < R`, put `φ := e ∘ ballDiffeomorph hR` and `a := unitBallParameter R`. Then `φ` is an open
embedding and a `C^k` local diffeomorphism of the whole Euclidean space, and the bounded exterior is
`ballExterior φ a`, with matching open-ball, sphere and closed-ball images. So the results on
exteriors under embeddings of the whole space apply.

The charted-space structure needs `n ≥ 1` and a `C^k` embedding with `1 ≤ k`; that it is a `C^k`
manifold structure, and that it is the one induced from `M`, also needs `k ≤ ∞`.

## Main declarations

* `TauCeti.SmoothEmbedding.boundedBallExterior_eq_ballExterior` and its three image companions.
* `TauCeti.SmoothEmbedding.boundedBallExteriorChartedSpace` and
  `TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace`: the transported `C^k` atlas.
* `TauCeti.SmoothEmbedding.boundary_boundedBallExteriorChartedSpace` and
  `TauCeti.SmoothEmbedding.interior_boundedBallExteriorChartedSpace`: the embedded unit sphere and
  the complement of the embedded closed unit ball.
* `TauCeti.SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace`: the `C^k`
  inclusion into `M`.
* `TauCeti.SmoothEmbedding.contMDiff_iff_comp_subtypeVal_boundedBallExteriorChartedSpace`: a map
  into the exterior is `C^k` exactly when it is `C^k` as a map into `M`.
* `TauCeti.SmoothEmbedding.boundedBallExteriorBoundaryDiffeomorph`: the round-sphere boundary
  diffeomorphism through `e`.
* `TauCeti.SmoothEmbedding.isClosed_boundedBallExterior`,
  `TauCeti.SmoothEmbedding.compactSpace_boundedBallExterior`,
  `TauCeti.SmoothEmbedding.connectedSpace_boundedBallExterior` and
  `TauCeti.SmoothEmbedding.frontier_boundedBallExterior`: topological consequences.
* `TauCeti.SmoothEmbedding.nonempty_boundedBallExterior`: in positive dimension and for `1 < R`, the
  exterior is nonempty.
* `TauCeti.boundedBallExterior_ofOpens_ballOpens`: the exterior for the Euclidean inclusion.
-/

public section
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

section Images

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The image under `e` of the source points of norm `< 1`. -/
def imageOpenUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) : Set M :=
  e '' (Subtype.val ⁻¹' ball 0 1)

/-- The embedded open unit ball is the image of the source open unit ball. -/
theorem imageOpenUnitBall_def (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) : imageOpenUnitBall e = e '' (Subtype.val ⁻¹' ball 0 1) :=
  (rfl)

/-- The image under `e` of the source points of norm `= 1`. -/
def imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) : Set M :=
  e '' (Subtype.val ⁻¹' sphere 0 1)

/-- The embedded unit sphere is the image of the source unit sphere. -/
theorem imageUnitSphere_def (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) : imageUnitSphere e = e '' (Subtype.val ⁻¹' sphere 0 1) :=
  (rfl)

/-- The image under `e` of the source points of norm `≤ 1`. -/
def imageClosedUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) : Set M :=
  e '' (Subtype.val ⁻¹' closedBall 0 1)

/-- The embedded closed unit ball is the image of the source closed unit ball. -/
theorem imageClosedUnitBall_def (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) : imageClosedUnitBall e = e '' (Subtype.val ⁻¹' closedBall 0 1) :=
  (rfl)

/-- The complement of the embedded open unit ball. -/
def boundedBallExterior
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) : Set M :=
  (imageOpenUnitBall e)ᶜ

/-- The bounded exterior is the complement of the embedded open unit ball. -/
theorem boundedBallExterior_def (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) : boundedBallExterior e = (imageOpenUnitBall e)ᶜ :=
  (rfl)

/-- The point `e z` lies in the embedded open unit ball if and only if `‖z‖ < 1`. -/
@[simp]
theorem mem_imageOpenUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageOpenUnitBall e ↔ ‖(z : 𝔼)‖ < 1 := by
  simpa only [imageOpenUnitBall_def, mem_preimage, mem_ball_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' ball (0 : 𝔼) 1) (a := z))

/-- The point `e z` lies in the embedded unit sphere if and only if `‖z‖ = 1`. -/
@[simp]
theorem mem_imageUnitSphere_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageUnitSphere e ↔ ‖(z : 𝔼)‖ = 1 := by
  simpa only [imageUnitSphere_def, mem_preimage, mem_sphere_zero_iff_norm] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' sphere (0 : 𝔼) 1) (a := z))

/-- The point `e z` lies in the embedded closed unit ball if and only if `‖z‖ ≤ 1`. -/
@[simp]
theorem mem_imageClosedUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageClosedUnitBall e ↔ ‖(z : 𝔼)‖ ≤ 1 := by
  simpa only [imageClosedUnitBall_def, mem_preimage, mem_closedBall_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' closedBall (0 : 𝔼) 1) (a := z))

/-- The point `e z` lies in the bounded exterior if and only if `1 ≤ ‖z‖`. -/
@[simp]
theorem mem_boundedBallExterior_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ boundedBallExterior e ↔ 1 ≤ ‖(z : 𝔼)‖ := by
  simp only [boundedBallExterior_def, mem_compl_iff, mem_imageOpenUnitBall_iff, not_lt]

/-- In positive dimension, the bounded exterior of a ball embedded with radius `R > 1` is nonempty:
it contains the embedded unit sphere. -/
theorem nonempty_boundedBallExterior [NeZero n] (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) : (boundedBallExterior e).Nonempty := by
  have hu : ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 := by simp
  exact ⟨e ⟨EuclideanSpace.single 0 1, mem_ballOpens.2 (hu.trans_lt hR)⟩,
    (mem_boundedBallExterior_iff e _).2 hu.ge⟩

/-- The embedded closed unit ball is the range of `e` restricted to the closed unit ball. -/
theorem imageClosedUnitBall_eq_range (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) :
    imageClosedUnitBall e = range (e ∘ Set.inclusion
      ((closedBall_subset_ball hR).trans_eq (coe_ballOpens 𝔼 R).symm)) := by
  rw [imageClosedUnitBall_def, range_comp, range_inclusion]
  -- The remaining equality is the subtype preimage's set notation.
  rfl

/-- The embedded closed unit ball is compact. -/
theorem isCompact_imageClosedUnitBall (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) :
    IsCompact (imageClosedUnitBall e) := by
  rw [imageClosedUnitBall_eq_range hR e]
  exact isCompact_range (e.contMDiff.continuous.comp (continuous_inclusion _))

/-- Removing the embedded unit sphere leaves the complement of the embedded closed unit ball. -/
theorem boundedBallExterior_sdiff_imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (ballOpens 𝔼 R) M) :
    boundedBallExterior e \ imageUnitSphere e = (imageClosedUnitBall e)ᶜ := by
  rw [boundedBallExterior_def, imageClosedUnitBall_def, imageUnitSphere_def,
    imageOpenUnitBall_def, ← ball_union_sphere, preimage_union, image_union, compl_union,
    Set.sdiff_eq]

end Images

section Parametrization

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable [IsManifold (𝓡 n) k M] in
/-- Precomposing a same-dimensional smooth embedding with `ballDiffeomorph` gives an open
embedding of the whole Euclidean space. -/
theorem isOpenEmbedding_comp_ballDiffeomorph (hR : 0 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    IsOpenEmbedding (e ∘ ballDiffeomorph hR) :=
  (e.isOpenEmbedding (by simp) hk).comp (ballDiffeomorph hR).toHomeomorph.isOpenEmbedding

variable [IsManifold (𝓡 n) k M] in
/-- Precomposing a same-dimensional smooth embedding with `ballDiffeomorph` gives a `C^k`
local diffeomorphism of the whole Euclidean space. -/
theorem isLocalDiffeomorph_comp_ballDiffeomorph (hR : 0 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk₁ : 1 ≤ k) (hk : k ≤ ∞) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (e ∘ ballDiffeomorph hR) := by
  intro x
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph (by simp) hk₁ _)
    (hf := IsLocalDiffeomorph.of_le (ballDiffeomorph hR).isLocalDiffeomorph hk x)

/-- The reparametrized embedding is `C^k` on the whole Euclidean space. -/
theorem contMDiff_comp_ballDiffeomorph (hR : 0 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk : k ≤ ∞) :
    ContMDiff (𝓡 n) (𝓡 n) k (e ∘ ballDiffeomorph hR) :=
  e.contMDiff.comp ((ballDiffeomorph hR).contMDiff.of_le hk)

private theorem preimage_ballDiffeomorph_ball (hR : 1 < R) :
    ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR) ⁻¹' (Subtype.val ⁻¹' ball 0 1) =
      ball 0 (unitBallParameter R) := by
  ext x
  simp only [mem_preimage, mem_ball_zero_iff, coe_ballDiffeomorph_apply,
    OpenPartialHomeomorph.norm_univBall_lt_one_iff hR]

private theorem preimage_ballDiffeomorph_sphere (hR : 1 < R) :
    ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR) ⁻¹' (Subtype.val ⁻¹' sphere 0 1) =
      sphere 0 (unitBallParameter R) := by
  ext x
  simp only [mem_preimage, mem_sphere_zero_iff_norm, coe_ballDiffeomorph_apply,
    OpenPartialHomeomorph.norm_univBall_eq_one_iff hR]

private theorem preimage_ballDiffeomorph_closedBall (hR : 1 < R) :
    ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR) ⁻¹' (Subtype.val ⁻¹' closedBall 0 1) =
      closedBall 0 (unitBallParameter R) := by
  ext x
  simp only [mem_preimage, mem_closedBall_zero_iff, coe_ballDiffeomorph_apply,
    le_iff_lt_or_eq, OpenPartialHomeomorph.norm_univBall_lt_one_iff hR,
    OpenPartialHomeomorph.norm_univBall_eq_one_iff hR]

/-- The embedded open unit ball is the image of the parameter ball under the reparametrized
embedding. -/
theorem imageOpenUnitBall_eq_image_ball (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) :
    imageOpenUnitBall e = (e ∘ ballDiffeomorph (zero_lt_one.trans hR)) ''
      ball 0 (unitBallParameter R) := by
  rw [imageOpenUnitBall_def, ← preimage_ballDiffeomorph_ball hR]
  conv_rhs => rw [Function.comp_def, ← Set.image_image,
    ← Diffeomorph.coe_toEquiv, Equiv.image_preimage]

/-- The embedded unit sphere is the image of the parameter sphere under the reparametrized
embedding. -/
theorem imageUnitSphere_eq_image_sphere (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) :
    imageUnitSphere e = (e ∘ ballDiffeomorph (zero_lt_one.trans hR)) ''
      sphere 0 (unitBallParameter R) := by
  rw [imageUnitSphere_def, ← preimage_ballDiffeomorph_sphere hR]
  conv_rhs => rw [Function.comp_def, ← Set.image_image,
    ← Diffeomorph.coe_toEquiv, Equiv.image_preimage]

/-- The embedded closed unit ball is the image of the parameter closed ball under the
reparametrized embedding. -/
theorem imageClosedUnitBall_eq_image_closedBall (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) :
    imageClosedUnitBall e = (e ∘ ballDiffeomorph (zero_lt_one.trans hR)) ''
      closedBall 0 (unitBallParameter R) := by
  rw [imageClosedUnitBall_def, ← preimage_ballDiffeomorph_closedBall hR]
  conv_rhs => rw [Function.comp_def, ← Set.image_image,
    ← Diffeomorph.coe_toEquiv, Equiv.image_preimage]

/-- The bounded exterior is the exterior of the parameter ball under the reparametrized
embedding. -/
theorem boundedBallExterior_eq_ballExterior (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) :
    boundedBallExterior e = ballExterior (e ∘ ballDiffeomorph (zero_lt_one.trans hR))
      (unitBallParameter R) := by
  ext x
  simp only [mem_ballExterior, boundedBallExterior_def, mem_compl_iff,
    imageOpenUnitBall_eq_image_ball hR]

variable [IsManifold (𝓡 n) k M] in
/-- The bounded exterior is closed. -/
theorem isClosed_boundedBallExterior (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M)
    (hk : 1 ≤ k) : IsClosed (boundedBallExterior e) := by
  rw [boundedBallExterior_def, imageOpenUnitBall_def]
  exact ((e.isOpenEmbedding (by simp) hk).isOpenMap _
    (isOpen_ball.preimage continuous_subtypeVal)).isClosed_compl

variable [CompactSpace M] [IsManifold (𝓡 n) k M] in
/-- The bounded exterior in a compact manifold is a compact space. -/
theorem compactSpace_boundedBallExterior
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    CompactSpace (boundedBallExterior e) :=
  isCompact_iff_compactSpace.1 (isClosed_boundedBallExterior e hk).isCompact

variable [T2Space M] [PreconnectedSpace M] [IsManifold (𝓡 n) k M] in
/-- In a preconnected manifold of dimension at least two, the bounded exterior is connected. -/
theorem connectedSpace_boundedBallExterior (hR : 1 < R) (hn : 2 ≤ n)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    ConnectedSpace (boundedBallExterior e) := by
  rw [boundedBallExterior_eq_ballExterior hR e]
  apply (isOpenEmbedding_comp_ballDiffeomorph
    (zero_lt_one.trans hR) e hk).connectedSpace_ballExterior (unitBallParameter_pos hR)
  exact Module.one_lt_rank_of_one_lt_finrank (by simpa using (show 1 < n by omega))

variable [T2Space M] [IsManifold (𝓡 n) k M] in
/-- The frontier of the bounded exterior is the embedded unit sphere. -/
theorem frontier_boundedBallExterior (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    frontier (boundedBallExterior e) = imageUnitSphere e := by
  rw [boundedBallExterior_eq_ballExterior hR e, imageUnitSphere_eq_image_sphere hR e]
  exact (isOpenEmbedding_comp_ballDiffeomorph
    (zero_lt_one.trans hR) e hk).frontier_ballExterior (unitBallParameter_pos hR).ne'

private theorem ballDiffeomorph_unitBallParameter_smul (hR : 1 < R) (u : sphere (0 : 𝔼) 1) :
    ballDiffeomorph (zero_lt_one.trans hR) (unitBallParameter R • (u : 𝔼)) =
      ⟨u, mem_ballOpens.mpr
        ((mem_sphere_zero_iff_norm.mp u.property).trans_lt hR)⟩ := by
  apply Subtype.ext
  simp only [coe_ballDiffeomorph_apply]
  exact OpenPartialHomeomorph.univBall_unitBallParameter_smul hR
    (mem_sphere_zero_iff_norm.mp u.property)

end Parametrization

section Transport

variable {m : ℕ} {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = m + 1)] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] {φ : E → X} {a : ℝ} {C : Set X}

@[instance_reducible]
private def ballExteriorChartedSpace_of_eq (hφ : IsOpenEmbedding φ) (ha : 0 < a)
    (hC : C = ballExterior φ a) : ChartedSpace (EuclideanHalfSpace (m + 1)) C := by
  subst C
  exact hφ.ballExteriorChartedSpace ha

private theorem boundary_ballExterior_of_eq (hφ : IsOpenEmbedding φ) (ha : 0 < a)
    (hC : C = ballExterior φ a) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    (𝓡∂ (m + 1)).boundary C = Subtype.val ⁻¹' (φ '' sphere 0 a) := by
  subst C
  exact hφ.boundary_ballExteriorChartedSpace ha

private theorem interior_ballExterior_of_eq (hφ : IsOpenEmbedding φ) (ha : 0 < a)
    (hC : C = ballExterior φ a) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    (𝓡∂ (m + 1)).interior C = Subtype.val ⁻¹' (φ '' closedBall 0 a)ᶜ := by
  subst C
  exact hφ.interior_ballExteriorChartedSpace ha

variable {k : WithTop ℕ∞}

private theorem isManifold_ballExterior_of_eq [IsManifold (𝓡 (m + 1)) k X]
    (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (m + 1)) k φ) (hk : k ≤ ∞) (ha : 0 < a)
    (hC : C = ballExterior φ a) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    IsManifold (𝓡∂ (m + 1)) k C := by
  subst C
  exact hφ.isManifold_ballExteriorChartedSpace hφd hk ha

private theorem contMDiff_subtypeVal_ballExterior_of_eq [IsManifold (𝓡 (m + 1)) k X]
    (hφ : IsOpenEmbedding φ)
    (hφd : ContMDiff 𝓘(ℝ, E) (𝓡 (m + 1)) k φ) (ha : 0 < a)
    (hC : C = ballExterior φ a) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) k (Subtype.val : C → X) := by
  subst C
  exact hφ.contMDiff_subtypeVal_ballExteriorChartedSpace hφd ha

private theorem contMDiff_iff_comp_subtypeVal_ballExterior_of_eq {E' H' P : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P] [IsManifold (𝓡 (m + 1)) k X] (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡 (m + 1)) k φ) (hk : k ≤ ∞) (ha : 0 < a)
    (hC : C = ballExterior φ a) {g : P → C} :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    ContMDiff I' (𝓡∂ (m + 1)) k g ↔ ContMDiff I' (𝓡 (m + 1)) k (Subtype.val ∘ g) := by
  subst C
  exact hφ.contMDiff_iff_comp_subtypeVal_ballExteriorChartedSpace hφd hk ha

private def ballExteriorBoundaryDiffeomorph_of_eq (hφ : IsOpenEmbedding φ) (ha : 0 < a)
    (hC : C = ballExterior φ a) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    (𝓡∂ (m + 1)).boundary C ≃ₘ^k⟮𝓡 m, 𝓡 m⟯ sphere (0 : E) 1 := by
  subst C
  exact hφ.ballExteriorBoundaryDiffeomorph (n := m) (k := k) ha

private theorem coe_ballExteriorBoundaryDiffeomorph_of_eq_symm_apply
    (hφ : IsOpenEmbedding φ) (ha : 0 < a) (hC : C = ballExterior φ a) (u : sphere (0 : E) 1) :
    letI := ballExteriorChartedSpace_of_eq (m := m) hφ ha hC
    ((ballExteriorBoundaryDiffeomorph_of_eq (m := m) (k := k) hφ ha hC).symm u : X) =
      φ (a • (u : E)) := by
  subst C
  exact hφ.coe_ballExteriorBoundaryDiffeomorph_symm_apply (n := m) (k := k) ha u

end Transport

end TauCeti.SmoothEmbedding

namespace TauCeti

/-- For the inclusion of the open ball of radius `R ≥ 1` in Euclidean space, the exterior is the
complement of the open unit ball. -/
theorem boundedBallExterior_ofOpens_ballOpens (n : ℕ) {k : WithTop ℕ∞} {R : ℝ}
    (hR : 1 ≤ R) :
    SmoothEmbedding.boundedBallExterior
      (SmoothEmbedding.ofOpens (n := k) (ballOpens (EuclideanSpace ℝ (Fin n)) R)) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
  rw [SmoothEmbedding.boundedBallExterior_def, SmoothEmbedding.imageOpenUnitBall_def,
    SmoothEmbedding.coe_ofOpens, image_preimage_eq_of_subset fun x hx ↦
      ⟨⟨x, mem_ballOpens.2 ((mem_ball_zero_iff.1 hx).trans_le hR)⟩, rfl⟩]

end TauCeti

namespace TauCeti.SmoothEmbedding

section ChartedExterior

variable {n : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M]

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩

/-- The half-space charted structure on the bounded exterior, transported from the general
ball-exterior atlas. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) (hk : 1 ≤ k) :
    ChartedSpace (EuclideanHalfSpace n) (boundedBallExterior e) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact ballExteriorChartedSpace_of_eq (m := m)
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk)
      (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

/-- For `1 ≤ k` and `k ≤ ∞`, the bounded exterior is a `C^k` manifold with boundary. -/
theorem isManifold_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    IsManifold (𝓡∂ n) k (boundedBallExterior e) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact isManifold_ballExterior_of_eq
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
      (isLocalDiffeomorph_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁ hk)
      hk (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

/-- For `1 ≤ k`, the boundary of the bounded exterior is the embedded unit sphere. -/
theorem boundary_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk
    (𝓡∂ n).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [imageUnitSphere_eq_image_sphere hR e]
    exact boundary_ballExterior_of_eq
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk)
      (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

/-- For `1 ≤ k`, the manifold interior of the bounded exterior is the complement of the embedded
closed unit ball. -/
theorem interior_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk
    (𝓡∂ n).interior (boundedBallExterior e) =
      Subtype.val ⁻¹' (imageClosedUnitBall e)ᶜ := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [imageClosedUnitBall_eq_image_closedBall hR e]
    exact interior_ballExterior_of_eq
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk)
      (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

/-- For `1 ≤ k` and `k ≤ ∞`, inclusion of the bounded exterior into the ambient manifold
is `C^k`. -/
theorem contMDiff_subtypeVal_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ContMDiff (𝓡∂ n) (𝓡 n) k (Subtype.val : boundedBallExterior e → M) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact contMDiff_subtypeVal_ballExterior_of_eq
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
      (contMDiff_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk)
      (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

/-- For `1 ≤ k` and `k ≤ ∞`, a map into the bounded exterior, from any manifold, is `C^k` if and
only if its composite with the inclusion into the ambient manifold is. -/
theorem contMDiff_iff_comp_subtypeVal_boundedBallExteriorChartedSpace {E' H' P : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P] [NeZero n] (hR : 1 < R) (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k (ballOpens (EuclideanSpace ℝ (Fin n)) R) M)
    {g : P → boundedBallExterior e} :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ContMDiff I' (𝓡∂ n) k g ↔ ContMDiff I' (𝓡 n) k (Subtype.val ∘ g) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact contMDiff_iff_comp_subtypeVal_ballExterior_of_eq
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
      (isLocalDiffeomorph_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁ hk)
      hk (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

end ChartedExterior

section BoundaryDiffeomorphism

variable {m : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) k M]

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

variable (hR : 1 < R) (hk₁ : 1 ≤ k)
  (e : SmoothEmbedding (𝓡 (m + 1)) (𝓡 (m + 1)) k
    (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R) M)

/-- The bounded-exterior boundary is `C^k`-diffeomorphic to the round unit sphere. -/
def boundedBallExteriorBoundaryDiffeomorph :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) ≃ₘ^k⟮𝓡 m, 𝓡 m⟯
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  exact ballExteriorBoundaryDiffeomorph_of_eq (m := m) (k := k)
    (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
    (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e)

private theorem boundedBallExteriorBoundaryDiffeomorph_eq :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    boundedBallExteriorBoundaryDiffeomorph hR hk₁ e =
      ballExteriorBoundaryDiffeomorph_of_eq (m := m) (k := k)
        (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
        (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e) :=
  (rfl)

/-- The inverse boundary diffeomorphism is the unit-sphere embedding written through `e`. -/
@[simp]
theorem coe_boundedBallExteriorBoundaryDiffeomorph_symm_apply
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ((boundedBallExteriorBoundaryDiffeomorph hR hk₁ e).symm u : M) =
      e ⟨u, mem_ballOpens.mpr
        ((mem_sphere_zero_iff_norm.mp u.property).trans_lt hR)⟩ := by
  rw [boundedBallExteriorBoundaryDiffeomorph_eq hR hk₁ e]
  simpa only [Function.comp_apply, ballDiffeomorph_unitBallParameter_smul hR] using
    coe_ballExteriorBoundaryDiffeomorph_of_eq_symm_apply (m := m)
      (isOpenEmbedding_comp_ballDiffeomorph (zero_lt_one.trans hR) e hk₁)
      (unitBallParameter_pos hR) (boundedBallExterior_eq_ballExterior hR e) u

/-- Applying the unit-sphere embedding through `e` to the forward boundary point recovers it. -/
theorem apply_boundedBallExteriorBoundaryDiffeomorph :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ∀ x : (𝓡∂ (m + 1)).boundary (boundedBallExterior e),
      e ⟨(boundedBallExteriorBoundaryDiffeomorph hR hk₁ e x :
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), mem_ballOpens.mpr
          ((mem_sphere_zero_iff_norm.mp (boundedBallExteriorBoundaryDiffeomorph
            hR hk₁ e x).property).trans_lt hR)⟩ = (x : M) := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  intro x
  rw [← coe_boundedBallExteriorBoundaryDiffeomorph_symm_apply hR hk₁ e]
  exact congrArg (fun y : (𝓡∂ (m + 1)).boundary (boundedBallExterior e) => (y : M))
    ((boundedBallExteriorBoundaryDiffeomorph hR hk₁ e).symm_apply_apply x)

end BoundaryDiffeomorphism

end TauCeti.SmoothEmbedding
