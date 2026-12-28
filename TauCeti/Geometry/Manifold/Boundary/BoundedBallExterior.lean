/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Analysis.Normed.Module.Ball
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Ball
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exterior of a bounded smoothly embedded ball

Let `e` be a `C^k` embedding of the open ball of radius `R` in a Euclidean space into a
boundaryless manifold of the same dimension. The embedded open ball, unit sphere and closed ball,
and the complement of the embedded open ball, are defined in every dimension.

For `1 < R`, the bounded radial parametrization in dimension `m + 1` is the composition of `e`,
Mathlib's homeomorphism `OpenPartialHomeomorph.univBall`, and exponential polar coordinates
`TauCeti.sphereBicollar (_root_.id)`. At parameter radius
`unitBallParameter R = (sqrt (R^2 - 1))⁻¹`, the zero slice is the embedded unit sphere.
The nonnegative time side has radial coordinates `1 ≤ r < R`.

For `[NeZero n]`, `1 < R`, `1 ≤ k` and `k ≤ ∞`, `boundedBallExteriorChartedSpace` gives a `C^k`
manifold-with-boundary structure on the complement of the embedded open unit ball. The construction
uses `TauCeti.IsBicollar.sideChartedSpace` and does not extend `e` beyond its bounded source. A
concrete Euclidean inclusion and a nonempty exterior witness are also supplied.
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
abbrev imageOpenUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' ball 0 1)

/-- The image under `e` of the source points of norm `= 1`. -/
abbrev imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' sphere 0 1)

/-- The image under `e` of the source points of norm `≤ 1`. -/
abbrev imageClosedUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' closedBall 0 1)

/-- The complement of the embedded open unit ball. -/
abbrev boundedBallExterior
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (openBall (0 : 𝔼) R) M) : Set M :=
  (imageOpenUnitBall e)ᶜ

/-- Membership in the embedded open unit ball is norm membership in the source. -/
theorem mem_imageOpenUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (openBall (0 : 𝔼) R) M) (z : openBall (0 : 𝔼) R) :
    e z ∈ imageOpenUnitBall e ↔ ‖(z : 𝔼)‖ < 1 := by
  simpa only [imageOpenUnitBall, mem_preimage, mem_ball_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' ball (0 : 𝔼) 1) (a := z))

/-- Removing the embedded unit sphere leaves the complement of the embedded closed unit ball. -/
theorem boundedBallExterior_sdiff_imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k (openBall (0 : 𝔼) R) M) :
    boundedBallExterior e \ imageUnitSphere e = (imageClosedUnitBall e)ᶜ := by
  unfold boundedBallExterior imageClosedUnitBall imageUnitSphere imageOpenUnitBall
  rw [← ball_union_sphere, preimage_union, image_union, compl_union, Set.sdiff_eq]

variable [IsManifold (𝓡 n) k M] in
/-- An equal-dimension `C^k` embedding from the bounded open ball is open when `1 ≤ k`. -/
theorem isOpenEmbedding_bounded (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 n) k
    (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) : IsOpenEmbedding e := by
  rw [isOpenEmbedding_iff_isEmbedding_isOpenMap]
  exact ⟨e.isEmbedding, (e.isLocalDiffeomorph (by simp) hk).isOpenMap⟩

end Images

section Radial

variable {m : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The bounded radial map `(u, t) ↦ e (univBall 0 R ((a * exp t) • u))`, where
`a = unitBallParameter R`. -/
abbrev boundedRadialBicollar (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 × ℝ → M :=
  e ∘ (univBallToOpenBall 0 hR) ∘
    TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R)

/-- The zero slice of the bounded radial map. -/
abbrev boundedRadialZeroSlice (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 → M :=
  fun u => e (univBallToOpenBall 0 hR (unitBallParameter R • (u : 𝔼)))

/-- The zero-slice range is the embedded unit sphere. -/
theorem range_boundedRadialZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    range (boundedRadialZeroSlice (zero_lt_one.trans hR) e) = imageUnitSphere e := by
  -- Expose the three composing maps before computing their ranges.
  change range (e ∘ univBallToOpenBall 0 (zero_lt_one.trans hR) ∘
    fun u : sphere (0 : 𝔼) 1 => unitBallParameter R • (u : 𝔼)) =
      e '' (Subtype.val ⁻¹' sphere 0 1)
  rw [range_comp, range_comp, range_smul_coe_sphere (unitBallParameter_pos hR),
    univBallToOpenBall_image_sphere hR]

variable [IsManifold (𝓡 (m + 1)) k M] in
/-- The bounded radial map is a bicollar of its zero slice when `1 ≤ k`. -/
theorem isBicollar_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    IsBicollar (boundedRadialZeroSlice (zero_lt_one.trans hR) e)
      (boundedRadialBicollar (zero_lt_one.trans hR) e) :=
  (Topology.IsOpenEmbedding.id.isBicollar_sphereBicollar
    (unitBallParameter_pos hR)).isOpenEmbedding_comp
      ((isOpenEmbedding_bounded e hk).comp
        (isOpenEmbedding_univBallToOpenBall 0 (zero_lt_one.trans hR)))

/-- Evaluation of the bounded radial map uses the scalar `unitBallParameter R * exp t`. -/
theorem boundedRadialBicollar_apply (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M)
    (q : sphere (0 : 𝔼) 1 × ℝ) :
    boundedRadialBicollar hR e q =
      e (univBallToOpenBall 0 hR
        ((unitBallParameter R * Real.exp q.2) • (q.1 : 𝔼))) := by
  -- Keep the public `sphereBicollar` API visible until its evaluation lemma applies.
  change e (univBallToOpenBall 0 hR
    (TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R) q)) = _
  rw [TauCeti.sphereBicollar_apply]
  rfl

/-- The nonnegative radial half is the part lying in the bounded exterior. -/
theorem preimage_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    boundedRadialBicollar (zero_lt_one.trans hR) e ⁻¹' boundedBallExterior e =
      univ ×ˢ Ici 0 := by
  ext ⟨u, t⟩
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici,
    boundedBallExterior, mem_compl_iff]
  calc
    _ ↔ ¬(R * (unitBallParameter R * Real.exp t) /
        √(1 + (unitBallParameter R * Real.exp t) ^ 2) < 1) := by
      rw [boundedRadialBicollar_apply, mem_imageOpenUnitBall_iff,
        norm_univBallToOpenBall_exp_unitBallParameter_smul hR]
    _ ↔ 1 ≤ R * (unitBallParameter R * Real.exp t) /
        √(1 + (unitBallParameter R * Real.exp t) ^ 2) := not_lt
    _ ↔ 0 ≤ t := (time_nonneg_iff_one_le_norm_univBallToOpenBall hR t).symm

/-- The embedded closed unit ball is the range of `e` restricted to the closed unit ball. -/
theorem imageClosedUnitBall_eq_range (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    imageClosedUnitBall e = range (e ∘ Set.inclusion
      ((closedBall_subset_ball hR).trans_eq (coe_openBall (0 : 𝔼) R).symm)) := by
  rw [range_comp, range_inclusion]
  rfl

/-- The embedded closed unit ball is compact. -/
theorem isCompact_imageClosedUnitBall (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    IsCompact (imageClosedUnitBall e) := by
  rw [imageClosedUnitBall_eq_range hR e]
  exact isCompact_range (e.contMDiff.continuous.comp (continuous_inclusion _))

variable [T2Space M] in
/-- Away from the embedded unit sphere, the bounded exterior is open. -/
theorem isOpen_boundedBallExterior_sdiff (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    IsOpen (boundedBallExterior e \ range (boundedRadialZeroSlice (zero_lt_one.trans hR) e)) := by
  rw [range_boundedRadialZeroSlice hR e, boundedBallExterior_sdiff_imageUnitSphere]
  exact (isCompact_imageClosedUnitBall hR e).isClosed.isOpen_compl

variable [IsManifold (𝓡 (m + 1)) k M] in
/-- The bounded radial map is a `C^k` local diffeomorphism of the cylinder for `1 ≤ k` and
`k ≤ ∞`. -/
theorem isLocalDiffeomorph_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have hid : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) k (_root_.id : 𝔼 → 𝔼) := by
    rw [← Diffeomorph.coe_refl (𝓡 (m + 1)) 𝔼 k]
    exact (Diffeomorph.refl (𝓡 (m + 1)) 𝔼 k).isLocalDiffeomorph
  -- Keep the root-identity radial composition visible during composition.
  change IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
    (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  intro q
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph (by simp) hk₁ _)
    (hf := IsLocalDiffeomorphAt.comp
      (hg := (isLocalDiffeomorph_univBallToOpenBall 0 (zero_lt_one.trans hR)).of_le hk _)
      (hf := (TauCeti.isLocalDiffeomorph_sphereBicollar hid hk
        (unitBallParameter_pos hR).ne') q))

/-- The bounded radial map is `C^k` as a map from the cylinder to the ambient manifold when
`k ≤ ∞`. -/
theorem contMDiff_boundedRadialBicollar
    (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : k ≤ ∞) :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have hid : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) k (_root_.id : 𝔼 → 𝔼) :=
    contMDiff_id
  -- Smoothness is proved for precisely the three maps defining the bounded bicollar.
  change ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
    (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  exact e.contMDiff.comp ((isLocalDiffeomorph_univBallToOpenBall 0
    (zero_lt_one.trans hR)).of_le hk |>.contMDiff.comp (TauCeti.contMDiff_sphereBicollar hid))

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- The radial atlas on the bounded exterior subtype, constructed when `1 ≤ k`. -/
@[instance_reducible]
private def boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (boundedBallExterior e) :=
  (isBicollar_boundedRadialBicollar hR e hk).sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k`, the manifold boundary is the embedded unit sphere. -/
private theorem boundary_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorSuccChartedSpace hR e hk
  rw [← range_boundedRadialZeroSlice hR e]
  exact (isBicollar_boundedRadialBicollar hR e hk).boundary_sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

variable [T2Space M] [IsManifold (𝓡 (m + 1)) k M] in
/-- For `1 ≤ k`, the manifold interior is the complement of the embedded closed unit ball. -/
private theorem interior_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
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
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M)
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
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M)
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
theorem boundedBallExterior_ofOpens_openBall (m : ℕ) {R : ℝ} (hR : 1 < R) :
    SmoothEmbedding.boundedBallExterior
      (SmoothEmbedding.ofOpens (n := ∞) (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) =
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)ᶜ := by
  have himage : SmoothEmbedding.imageOpenUnitBall
      (SmoothEmbedding.ofOpens (n := ∞) (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) =
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Set.mem_preimage, mem_ball_zero_iff] at hz
      simpa only [SmoothEmbedding.ofOpens_apply, mem_ball_zero_iff] using hz
    · intro hx
      have hxR : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
        mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans hR)
      refine ⟨⟨x, ?_⟩, hx, ?_⟩
      · rw [← SetLike.mem_coe, coe_openBall]
        exact hxR
      · simp
  unfold SmoothEmbedding.boundedBallExterior
  rw [himage]

/-- The Euclidean exterior is nonempty. -/
theorem nonempty_boundedBallExterior_ofOpens_openBall (m : ℕ) {R : ℝ} (hR : 1 < R) :
    (SmoothEmbedding.boundedBallExterior
      (SmoothEmbedding.ofOpens (n := ∞)
        (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R))).Nonempty := by
  rw [boundedBallExterior_ofOpens_openBall m hR]
  let u : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one
      (0 : Fin (m + 1))
  refine ⟨(2 : ℝ) • u, ?_⟩
  simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end TauCeti

namespace TauCeti.SmoothEmbedding

section ChartedExterior

variable {n : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M]

/-- The bounded radial atlas on the exterior when `1 ≤ k`. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) R) M) (hk : 1 ≤ k) :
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
      (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) M) (hk : 1 ≤ k) :
    boundedBallExteriorChartedSpace hR e hk =
      boundedBallExteriorSuccChartedSpace hR e hk := rfl

end SuccChartedExterior

section ChartedExterior

variable {n : ℕ} {k : WithTop ℕ∞} {R : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) k M]

/-- For `1 ≤ k` and `k ≤ ∞`, the bounded exterior is a `C^k` manifold with boundary. -/
theorem isManifold_boundedBallExteriorChartedSpace [NeZero n] (hR : 1 < R)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) R) M) :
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
      (openBall (0 : EuclideanSpace ℝ (Fin n)) R) M) :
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
      (openBall (0 : EuclideanSpace ℝ (Fin n)) R) M) :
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
      (openBall (0 : EuclideanSpace ℝ (Fin n)) R) M) :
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
