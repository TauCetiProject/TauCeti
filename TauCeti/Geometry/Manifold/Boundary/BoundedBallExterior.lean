/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Analysis.Normed.Module.Ball
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The exterior of a bounded embedded ball

Deleting an embedded open ball from a manifold is the local input to constructions such as
connected sums. This file treats a `C^k` embedding `e` of the open ball of radius `R` in
`EuclideanSpace ℝ (Fin n)` into an `n`-manifold `M`, and puts a manifold-with-boundary structure
on the complement of the embedded open unit ball. The embedded open ball, unit sphere and closed
ball, and their membership characterizations, are available in every dimension.

This differs from `TauCeti.ballExterior`: that construction accepts an open embedding of the whole
Euclidean space, whereas here `e` is defined only on a bounded ball. For `1 < R`, the bounded radial
parametrization in dimension `m + 1` therefore rescales the source before applying exponential
polar coordinates. At `unitBallParameter R = (√(R ^ 2 - 1))⁻¹`, its zero slice is the embedded unit
sphere and its nonnegative time side is the bounded exterior.

## Main declarations

* `TauCeti.SmoothEmbedding.boundedBallExteriorChartedSpace`: the half-space charted structure,
  with bounded-radial collar charts on the embedded unit sphere and ambient charts elsewhere.
* `TauCeti.SmoothEmbedding.isManifold_boundedBallExteriorChartedSpace`: for `[NeZero n]`,
  `1 < R`, `1 ≤ k` and `k ≤ ∞`, the exterior is a `C^k` manifold with boundary.
* `TauCeti.SmoothEmbedding.boundary_boundedBallExteriorChartedSpace` and
  `TauCeti.SmoothEmbedding.interior_boundedBallExteriorChartedSpace`: its boundary is the embedded
  unit sphere and its interior avoids the embedded closed unit ball.
* `TauCeti.SmoothEmbedding.contMDiff_subtypeVal_boundedBallExteriorChartedSpace`: the inclusion
  of the exterior into `M` is `C^k`.
* `TauCeti.SmoothEmbedding.boundedBallExteriorBoundaryDiffeomorph`: the boundary is
  diffeomorphic to the round unit sphere through the bounded radial parametrization.
* `TauCeti.boundedBallExterior_ofOpens_ballOpens` and
  `TauCeti.nonempty_boundedBallExterior_ofOpens_ballOpens`: the Euclidean inclusion and a
  nonempty exterior witness.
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

/-- Membership in the embedded open unit ball is norm membership in the source. -/
@[simp]
theorem mem_imageOpenUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageOpenUnitBall e ↔ ‖(z : 𝔼)‖ < 1 := by
  simpa only [imageOpenUnitBall_def, mem_preimage, mem_ball_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' ball (0 : 𝔼) 1) (a := z))

/-- Membership in the embedded unit sphere is norm membership in the source. -/
@[simp]
theorem mem_imageUnitSphere_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageUnitSphere e ↔ ‖(z : 𝔼)‖ = 1 := by
  simpa only [imageUnitSphere_def, mem_preimage, mem_sphere_zero_iff_norm] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' sphere (0 : 𝔼) 1) (a := z))

/-- Membership in the embedded closed unit ball is norm membership in the source. -/
@[simp]
theorem mem_imageClosedUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ imageClosedUnitBall e ↔ ‖(z : 𝔼)‖ ≤ 1 := by
  simpa only [imageClosedUnitBall_def, mem_preimage, mem_closedBall_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' closedBall (0 : 𝔼) 1) (a := z))

/-- Membership of a source-image point in the bounded exterior is the exterior norm condition. -/
@[simp]
theorem mem_boundedBallExterior_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (ballOpens 𝔼 R) M) (z : ballOpens 𝔼 R) :
    e z ∈ boundedBallExterior e ↔ 1 ≤ ‖(z : 𝔼)‖ := by
  simp only [boundedBallExterior_def, mem_compl_iff, mem_imageOpenUnitBall_iff, not_lt]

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

section Radial

variable {m : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The bounded radial map `(u, t) ↦ e (univBall 0 R ((a * exp t) • u))`, where
`a = unitBallParameter R`. -/
abbrev boundedRadialBicollar (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) :
    sphere (0 : 𝔼) 1 × ℝ → M :=
  e ∘ (ballDiffeomorph hR) ∘
    TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R)

/-- The zero slice of the bounded radial map. -/
abbrev boundedRadialZeroSlice (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) :
    sphere (0 : 𝔼) 1 → M :=
  fun u => e (ballDiffeomorph hR (unitBallParameter R • (u : 𝔼)))

/-- The zero-slice range is the embedded unit sphere. -/
theorem range_boundedRadialZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) :
    range (boundedRadialZeroSlice (zero_lt_one.trans hR) e) = imageUnitSphere e := by
  -- Expose the three composing maps before computing their ranges.
  change range (e ∘ ballDiffeomorph (zero_lt_one.trans hR) ∘
    fun u : sphere (0 : 𝔼) 1 => unitBallParameter R • (u : 𝔼)) =
      e '' (Subtype.val ⁻¹' sphere 0 1)
  rw [range_comp, range_comp, range_smul_coe_sphere (unitBallParameter_pos hR)]
  apply congrArg (fun s : Set (ballOpens 𝔼 R) => e '' s)
  apply Set.image_val_injective
  calc
    (Subtype.val : ballOpens 𝔼 R → 𝔼) '' (ballDiffeomorph (zero_lt_one.trans hR) ''
        sphere 0 (unitBallParameter R)) =
        OpenPartialHomeomorph.univBall (0 : 𝔼) R ''
          sphere 0 (unitBallParameter R) := by
      rw [Set.image_image]
      simp only [coe_ballDiffeomorph_apply]
    _ = sphere 0 1 := OpenPartialHomeomorph.univBall_image_sphere hR
    _ = (ballOpens 𝔼 R : Set 𝔼) ∩ sphere 0 1 := by
      symm
      apply Set.inter_eq_right.mpr
      intro x hx
      exact mem_ballOpens.2 ((mem_sphere_zero_iff_norm.1 hx).trans_lt hR)
    _ = (Subtype.val : ballOpens 𝔼 R → 𝔼) '' Subtype.val ⁻¹' sphere 0 1 :=
      (Subtype.image_preimage_coe (ballOpens 𝔼 R : Set 𝔼) (sphere 0 1)).symm

variable [IsManifold (𝓡 (m + 1)) k M] in
/-- The bounded radial map is a bicollar of its zero slice when `1 ≤ k`. -/
theorem isBicollar_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    IsBicollar (boundedRadialZeroSlice (zero_lt_one.trans hR) e)
      (boundedRadialBicollar (zero_lt_one.trans hR) e) :=
  (Topology.IsOpenEmbedding.id.isBicollar_sphereBicollar
    (unitBallParameter_pos hR)).isOpenEmbedding_comp
      ((e.isOpenEmbedding (by simp) hk).comp
        ((ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR)).toHomeomorph.isOpenEmbedding))

/-- Evaluation of the bounded radial map uses the scalar `unitBallParameter R * exp t`. -/
theorem boundedRadialBicollar_apply (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M)
    (q : sphere (0 : 𝔼) 1 × ℝ) :
    boundedRadialBicollar hR e q =
      e (ballDiffeomorph hR
        ((unitBallParameter R * Real.exp q.2) • (q.1 : 𝔼))) := by
  -- Keep the public `sphereBicollar` API visible until its evaluation lemma applies.
  change e (ballDiffeomorph hR
    (TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R) q)) = _
  rw [TauCeti.sphereBicollar_apply, _root_.id_eq]

private theorem norm_ballDiffeomorph_exp_unitBallParameter_smul_lt_one_iff
    {R : ℝ} (hR : 1 < R) (t : ℝ) (u : sphere (0 : 𝔼) 1) :
    ‖(ballDiffeomorph (zero_lt_one.trans hR)
      ((unitBallParameter R * Real.exp t) • (u : 𝔼)) : 𝔼)‖ < 1 ↔ t < 0 := by
  have ha : 0 ≤ unitBallParameter R * Real.exp t :=
    (mul_pos (unitBallParameter_pos hR) (Real.exp_pos t)).le
  rw [coe_ballDiffeomorph_apply, OpenPartialHomeomorph.norm_univBall_lt_one_iff hR, norm_smul,
    Real.norm_of_nonneg ha, norm_eq_of_mem_sphere, mul_one]
  simpa only [mul_one] using
    (mul_lt_mul_iff_of_pos_left (unitBallParameter_pos hR)).trans Real.exp_lt_one_iff

/-- The nonnegative radial half is the part lying in the bounded exterior. -/
theorem preimage_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) :
    boundedRadialBicollar (zero_lt_one.trans hR) e ⁻¹' boundedBallExterior e =
      univ ×ˢ Ici 0 := by
  ext ⟨u, t⟩
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici,
    boundedBallExterior_def, mem_compl_iff]
  rw [boundedRadialBicollar_apply, mem_imageOpenUnitBall_iff,
    norm_ballDiffeomorph_exp_unitBallParameter_smul_lt_one_iff hR, not_lt]

variable [T2Space M] in
/-- Away from the embedded unit sphere, the bounded exterior is open. -/
theorem isOpen_boundedBallExterior_sdiff (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) :
    IsOpen (boundedBallExterior e \ range (boundedRadialZeroSlice (zero_lt_one.trans hR) e)) := by
  rw [range_boundedRadialZeroSlice hR e, boundedBallExterior_sdiff_imageUnitSphere]
  exact (isCompact_imageClosedUnitBall hR e).isClosed.isOpen_compl

variable [IsManifold (𝓡 (m + 1)) k M] in
/-- The bounded radial map is a `C^k` local diffeomorphism of the cylinder for `1 ≤ k` and
`k ≤ ∞`. -/
theorem isLocalDiffeomorph_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have hid : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) k (_root_.id : 𝔼 → 𝔼) := by
    rw [← Diffeomorph.coe_refl (𝓡 (m + 1)) 𝔼 k]
    exact (Diffeomorph.refl (𝓡 (m + 1)) 𝔼 k).isLocalDiffeomorph
  -- Keep the root-identity radial composition visible during composition.
  change IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
    (e ∘ (ballDiffeomorph (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  intro q
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph (by simp) hk₁ _)
    (hf := IsLocalDiffeomorphAt.comp
      (hg := ((ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR)).isLocalDiffeomorph).of_le hk _)
      (hf := (TauCeti.isLocalDiffeomorph_sphereBicollar hid hk
        (unitBallParameter_pos hR).ne') q))

/-- The bounded radial map is `C^k` as a map from the cylinder to the ambient manifold when
`k ≤ ∞`. -/
theorem contMDiff_boundedRadialBicollar
    (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) (hk : k ≤ ∞) :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have hid : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) k (_root_.id : 𝔼 → 𝔼) :=
    contMDiff_id
  -- Smoothness is proved for precisely the three maps defining the bounded bicollar.
  change ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
    (e ∘ (ballDiffeomorph (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  have hball : IsLocalDiffeomorph 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞
      (ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR)) :=
    (ballDiffeomorph (E := 𝔼) (zero_lt_one.trans hR)).isLocalDiffeomorph
  exact e.contMDiff.comp
    (hball.of_le hk |>.contMDiff.comp (TauCeti.contMDiff_sphereBicollar hid))

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- The radial atlas on the bounded exterior subtype, constructed when `1 ≤ k`. -/
@[instance_reducible]
private def boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (boundedBallExterior e) :=
  (isBicollar_boundedRadialBicollar hR e hk).sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k`, the manifold boundary is the embedded unit sphere. -/
private theorem boundary_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorSuccChartedSpace hR e hk
  rw [← range_boundedRadialZeroSlice hR e]
  exact (isBicollar_boundedRadialBicollar hR e hk).boundary_sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k`, the manifold interior is the complement of the embedded closed unit ball. -/
private theorem interior_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M) (hk : 1 ≤ k) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk
    (𝓡∂ (m + 1)).interior (boundedBallExterior e) =
      Subtype.val ⁻¹' (imageClosedUnitBall e)ᶜ := by
  let := boundedBallExteriorSuccChartedSpace hR e hk
  rw [← ModelWithCorners.compl_boundary, boundary_boundedBallExteriorSuccChartedSpace hR e,
    ← preimage_compl, ← boundedBallExterior_sdiff_imageUnitSphere, Set.sdiff_eq,
    preimage_inter, preimage_compl]
  ext x
  simp

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k` and `k ≤ ∞`, the bounded radial atlas makes the exterior a `C^k`
manifold with boundary. -/
private theorem isManifold_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk₁
    IsManifold (𝓡∂ (m + 1)) k (boundedBallExterior e) := by
  let := boundedBallExteriorSuccChartedSpace hR e hk₁
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have : IsManifold (𝓡 m) k (sphere (0 : 𝔼) 1) := IsManifold.of_le le_top
  exact (isBicollar_boundedRadialBicollar hR e hk₁).isManifold_sideChartedSpace
    (isLocalDiffeomorph_boundedRadialBicollar hR e hk₁ hk)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k` and `k ≤ ∞`, inclusion of the bounded exterior into the ambient
manifold is `C^k`. -/
private theorem contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (ballOpens 𝔼 R) M)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk₁
    ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) k
      (Subtype.val : boundedBallExterior e → M) := by
  let := boundedBallExteriorSuccChartedSpace hR e hk₁
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have : IsManifold (𝓡 m) k (sphere (0 : 𝔼) 1) := IsManifold.of_le le_top
  exact (isBicollar_boundedRadialBicollar hR e hk₁).contMDiff_subtypeVal_sideChartedSpace
    (contMDiff_boundedRadialBicollar hR e hk)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

end Radial

end TauCeti.SmoothEmbedding

namespace TauCeti

/-- For the Euclidean inclusion, the exterior is the complement of the open unit ball. -/
theorem boundedBallExterior_ofOpens_ballOpens (n : ℕ) {k : WithTop ℕ∞} {R : ℝ}
    (hR : 1 < R) :
    SmoothEmbedding.boundedBallExterior
      (SmoothEmbedding.ofOpens (n := k) (ballOpens (EuclideanSpace ℝ (Fin n)) R)) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
  have himage : SmoothEmbedding.imageOpenUnitBall
      (SmoothEmbedding.ofOpens (n := k) (ballOpens (EuclideanSpace ℝ (Fin n)) R)) =
      ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [SmoothEmbedding.imageOpenUnitBall_def]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Set.mem_preimage, mem_ball_zero_iff] at hz
      simpa only [SmoothEmbedding.ofOpens_apply, mem_ball_zero_iff] using hz
    · intro hx
      have hxR : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
        mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans hR)
      refine ⟨⟨x, ?_⟩, hx, ?_⟩
      · rw [← SetLike.mem_coe, coe_ballOpens]
        exact hxR
      · simp
  rw [SmoothEmbedding.boundedBallExterior_def, himage]

/-- The Euclidean exterior is nonempty. -/
theorem nonempty_boundedBallExterior_ofOpens_ballOpens (m : ℕ) {k : WithTop ℕ∞} {R : ℝ} :
    (SmoothEmbedding.boundedBallExterior
      (SmoothEmbedding.ofOpens (n := k)
        (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R))).Nonempty := by
  let u : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one
      (0 : Fin (m + 1))
  refine ⟨(2 : ℝ) • u, ?_⟩
  rw [SmoothEmbedding.boundedBallExterior_def, Set.mem_compl_iff]
  intro h
  rw [SmoothEmbedding.imageOpenUnitBall_def] at h
  obtain ⟨z, hz, heq⟩ := h
  rw [Set.mem_preimage, mem_ball_zero_iff] at hz
  simp only [SmoothEmbedding.ofOpens_apply] at heq
  rw [heq] at hz
  simp only [norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hz
  norm_num at hz

end TauCeti

namespace TauCeti.SmoothEmbedding

section ChartedExterior

variable {n : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M]

/-- The half-space charted structure on the complement of the embedded open unit ball, with
bounded-radial collar charts on the embedded unit sphere and ambient manifold charts elsewhere. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) (hk : 1 ≤ k) :
    ChartedSpace (EuclideanHalfSpace n) (boundedBallExterior e) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact boundedBallExteriorSuccChartedSpace hR e hk

end ChartedExterior

section SuccChartedExterior

variable {m : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) k M]

private theorem boundedBallExteriorChartedSpace_succ [NeZero (m + 1)]
    (hR : 1 < R) (e : SmoothEmbedding (𝓡 (m + 1)) (𝓡 (m + 1)) k
      (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R) M) (hk : 1 ≤ k) :
    boundedBallExteriorChartedSpace hR e hk =
      boundedBallExteriorSuccChartedSpace hR e hk := rfl

/-- The bounded radial parametrization identifies the boundary of the exterior with the round
unit sphere. Its inverse is the zero slice of the bounded radial bicollar. -/
def boundedBallExteriorBoundaryDiffeomorph [NeZero (m + 1)] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 (m + 1)) (𝓡 (m + 1)) k
      (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) ≃ₘ^k⟮𝓡 m, 𝓡 m⟯
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  let : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact (isBicollar_boundedRadialBicollar hR e hk₁).sideBoundaryDiffeomorph
    (isLocalDiffeomorph_boundedRadialBicollar hR e hk₁ hk)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

/-- The inverse of the bounded-exterior boundary diffeomorphism is the bounded radial inclusion. -/
@[simp]
theorem coe_boundedBallExteriorBoundaryDiffeomorph_symm_apply [NeZero (m + 1)] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 (m + 1)) (𝓡 (m + 1)) k
      (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R) M)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ((boundedBallExteriorBoundaryDiffeomorph hR hk₁ hk e).symm u : M) =
      e (ballDiffeomorph (zero_lt_one.trans hR)
        (unitBallParameter R • (u : EuclideanSpace ℝ (Fin (m + 1))))) := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  let : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact (isBicollar_boundedRadialBicollar hR e hk₁).coe_sideBoundaryDiffeomorph_symm_apply
    (isLocalDiffeomorph_boundedRadialBicollar hR e hk₁ hk)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e) u

/-- The bounded radial embedding of the forward image of a boundary point is that point. -/
theorem apply_boundedBallExteriorBoundaryDiffeomorph [NeZero (m + 1)] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 (m + 1)) (𝓡 (m + 1)) k
      (ballOpens (EuclideanSpace ℝ (Fin (m + 1))) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ∀ x : (𝓡∂ (m + 1)).boundary (boundedBallExterior e),
      e (ballDiffeomorph (zero_lt_one.trans hR)
        (unitBallParameter R •
          ((boundedBallExteriorBoundaryDiffeomorph hR hk₁ hk e x :
            sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
              EuclideanSpace ℝ (Fin (m + 1))))) = (x : M) := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  let : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  exact (isBicollar_boundedRadialBicollar hR e hk₁).apply_sideBoundaryDiffeomorph
    (isLocalDiffeomorph_boundedRadialBicollar hR e hk₁ hk)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

end SuccChartedExterior

section ChartedExterior

variable {n : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M]

/-- For `1 ≤ k` and `k ≤ ∞`, the bounded exterior is a `C^k` manifold with boundary. -/
theorem isManifold_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    IsManifold (𝓡∂ n) k (boundedBallExterior e) := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [boundedBallExteriorChartedSpace_succ]
    exact isManifold_boundedBallExteriorSuccChartedSpace hR e hk₁ hk

/-- For `1 ≤ k`, the boundary of the bounded exterior is the embedded unit sphere. -/
theorem boundary_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk
    (𝓡∂ n).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorChartedSpace hR e hk
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [boundedBallExteriorChartedSpace_succ]
    exact boundary_boundedBallExteriorSuccChartedSpace hR e hk

/-- For `1 ≤ k`, the interior of the bounded exterior avoids the embedded closed ball. -/
theorem interior_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk
    (𝓡∂ n).interior (boundedBallExterior e) =
      Subtype.val ⁻¹' (imageClosedUnitBall e)ᶜ := by
  let := boundedBallExteriorChartedSpace hR e hk
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [boundedBallExteriorChartedSpace_succ]
    exact interior_boundedBallExteriorSuccChartedSpace hR e hk

/-- For `1 ≤ k` and `k ≤ ∞`, inclusion of the bounded exterior into the ambient manifold
is `C^k`. -/
theorem contMDiff_subtypeVal_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (ballOpens (EuclideanSpace ℝ (Fin n)) R) M) :
    letI := boundedBallExteriorChartedSpace hR e hk₁
    ContMDiff (𝓡∂ n) (𝓡 n) k (Subtype.val : boundedBallExterior e → M) := by
  let := boundedBallExteriorChartedSpace hR e hk₁
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [boundedBallExteriorChartedSpace_succ]
    exact contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace hR e hk₁ hk

end ChartedExterior

end TauCeti.SmoothEmbedding
