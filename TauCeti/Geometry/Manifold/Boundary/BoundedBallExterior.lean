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
boundaryless manifold of the same dimension, where `1 < R`. For `1 ≤ k` and `k ≤ ∞`, this file
constructs a `C^k` manifold-with-boundary structure on the literal complement of `e` applied to
the open unit ball. It does not extend `e` beyond its bounded source.

The bounded radial parametrization is the composition of `e`, Mathlib's homeomorphism
`OpenPartialHomeomorph.univBall` from Euclidean space onto that bounded ball, and exponential
polar coordinates `TauCeti.sphereBicollar (_root_.id)`. At parameter radius
`unitBallParameter R = (sqrt (R^2 - 1))⁻¹`, the zero slice is exactly the embedded unit sphere.
The nonnegative time side has radial coordinates `1 ≤ r < R`. Applying
`TauCeti.IsBicollar.sideChartedSpace` gives radial boundary charts and retains the ambient
manifold's interior charts, including their compatibility with the radial atlas.

The declarations use dimension `n ≥ 1` and source radius `R = 1 + δ` with `δ > 0` directly. In
particular, they include one-dimensional manifolds and their two-point zero-dimensional sphere.
No connectedness or compactness assumption on the ambient manifold and no global collar theorem
is needed. A concrete Euclidean inclusion and a nonempty exterior witness are also supplied.
-/

public section
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The open unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageOpenUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' ball 0 1)

/-- The unit sphere inside the bounded source and its actual image under `e`. -/
abbrev imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' sphere 0 1)

/-- The closed unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageClosedUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' closedBall 0 1)

/-- The literal exterior of the embedded open unit ball. -/
abbrev boundedBallExterior
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  (imageOpenUnitBall e)ᶜ

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Membership in the embedded open unit ball is computed in the bounded source by injectivity. -/
theorem mem_imageOpenUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k
    (openBall (0 : 𝔼) R) M) (z : openBall (0 : 𝔼) R) :
    e z ∈ imageOpenUnitBall e ↔ ‖(z : 𝔼)‖ < 1 := by
  simpa only [imageOpenUnitBall, mem_preimage, mem_ball_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' ball (0 : 𝔼) 1) (a := z))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Removing the boundary sphere gives the complement of the actual embedded closed unit ball. -/
theorem boundedBallExterior_sdiff_imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    boundedBallExterior e \ imageUnitSphere e = (imageClosedUnitBall e)ᶜ := by
  unfold boundedBallExterior imageClosedUnitBall imageUnitSphere imageOpenUnitBall
  rw [← ball_union_sphere, preimage_union, image_union, compl_union, Set.sdiff_eq]

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- An equal-dimension `C^k` embedding from the bounded open ball is open when `1 ≤ k`. -/
theorem isOpenEmbedding_bounded (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k
    (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) : IsOpenEmbedding e := by
  rw [isOpenEmbedding_iff_isEmbedding_isOpenMap]
  exact ⟨e.isEmbedding, (e.isLocalDiffeomorph (by simp) hk).isOpenMap⟩

/-- The bounded exponential radial map. Its middle map has the given bounded open-ball codomain;
all its evaluations use the original `e`, with no full-space extension. -/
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

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The zero-slice range is exactly the actual embedded sphere. -/
theorem range_boundedRadialZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    range (boundedRadialZeroSlice (zero_lt_one.trans hR) e) = imageUnitSphere e := by
  -- Expose the three composing maps before computing their ranges.
  change range (e ∘ univBallToOpenBall 0 (zero_lt_one.trans hR) ∘
    fun u : sphere (0 : 𝔼) 1 => unitBallParameter R • (u : 𝔼)) =
      e '' (Subtype.val ⁻¹' sphere 0 1)
  rw [range_comp, range_comp, range_smul_coe_sphere (unitBallParameter_pos hR),
    univBallToOpenBall_image_sphere hR]

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The bounded radial map is a bicollar of its zero slice when `1 ≤ k`. -/
theorem isBicollar_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    IsBicollar (boundedRadialZeroSlice (zero_lt_one.trans hR) e)
      (boundedRadialBicollar (zero_lt_one.trans hR) e) :=
  (Topology.IsOpenEmbedding.id.isBicollar_sphereBicollar
    (unitBallParameter_pos hR)).isOpenEmbedding_comp
      ((isOpenEmbedding_bounded e hk).comp
        (isOpenEmbedding_univBallToOpenBall 0 (zero_lt_one.trans hR)))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Evaluation exposes the original bounded-source coercions. -/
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

/-- The bounded-source radius has the stated explicit formula. -/
theorem norm_boundedRadialBicollar_source (hR : 1 < R) (q : sphere (0 : 𝔼) 1 × ℝ) :
    ‖(univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
      ((unitBallParameter R * Real.exp q.2) • (q.1 : 𝔼)) : 𝔼)‖ =
      R * (unitBallParameter R * Real.exp q.2) /
        √(1 + (unitBallParameter R * Real.exp q.2) ^ 2) := by
  have hr : 0 ≤ unitBallParameter R * Real.exp q.2 :=
    (mul_pos (unitBallParameter_pos hR) (Real.exp_pos q.2)).le
  rw [norm_coe_univBallToOpenBall, norm_smul, Real.norm_of_nonneg hr,
    norm_eq_of_mem_sphere, mul_one]

/-- The nonnegative radial time gives exactly bounded-source radii at least one. -/
theorem radial_time_iff_one_le_radius (hR : 1 < R) (t : ℝ) :
    0 ≤ t ↔ 1 ≤ R * (unitBallParameter R * Real.exp t) /
      √(1 + (unitBallParameter R * Real.exp t) ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hprofile : ∀ s : ℝ, 0 ≤ s →
      (1 ≤ R * s / √(1 + s ^ 2) ↔ TauCeti.unitBallParameter R ≤ s) := by
    intro s hs
    have hnorm := TauCeti.norm_coe_univBallToOpenBall (E := ℝ) hR0 s
    have hlt := TauCeti.norm_univBallToOpenBall_lt_one_iff (E := ℝ) hR s
    simp only [Real.norm_eq_abs, abs_of_nonneg hs] at hnorm hlt
    rw [← hnorm]
    simpa only [not_lt] using not_congr hlt
  have ha : 0 < TauCeti.unitBallParameter R := TauCeti.unitBallParameter_pos hR
  have htime : TauCeti.unitBallParameter R ≤
      TauCeti.unitBallParameter R * Real.exp t ↔ 0 ≤ t :=
    (le_mul_iff_one_le_right ha).trans Real.one_le_exp_iff
  have hp := hprofile (TauCeti.unitBallParameter R * Real.exp t)
    (mul_nonneg ha.le (Real.exp_pos t).le)
  exact htime.symm.trans hp.symm

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The nonnegative radial half is exactly the part lying in the literal bounded exterior. -/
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
        norm_boundedRadialBicollar_source hR]
    _ ↔ 1 ≤ R * (unitBallParameter R * Real.exp t) /
        √(1 + (unitBallParameter R * Real.exp t) ^ 2) := not_lt
    _ ↔ 0 ≤ t := (radial_time_iff_one_le_radius hR t).symm

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The embedded closed unit ball is the range of `e` restricted to the closed unit ball. -/
theorem imageClosedUnitBall_eq_range (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    imageClosedUnitBall e = range (e ∘ Set.inclusion
      ((closedBall_subset_ball hR).trans_eq (coe_openBall (0 : 𝔼) R).symm)) := by
  rw [range_comp, range_inclusion]
  rfl

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The actual embedded closed unit ball is compact. -/
theorem isCompact_imageClosedUnitBall (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    IsCompact (imageClosedUnitBall e) := by
  rw [imageClosedUnitBall_eq_range hR e]
  exact isCompact_range (e.contMDiff.continuous.comp (continuous_inclusion _))

omit [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Away from the actual embedded sphere, the bounded exterior is open. -/
theorem isOpen_boundedBallExterior_sdiff (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    IsOpen (boundedBallExterior e \ range (boundedRadialZeroSlice (zero_lt_one.trans hR) e)) := by
  rw [range_boundedRadialZeroSlice hR e, boundedBallExterior_sdiff_imageUnitSphere]
  exact (isCompact_imageClosedUnitBall hR e).isClosed.isOpen_compl

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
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
  -- Keep the actual root-identity radial composition visible during composition.
  change IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) k
    (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  intro q
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph (by simp) hk₁ _)
    (hf := IsLocalDiffeomorphAt.comp
      (hg := (isLocalDiffeomorph_univBallToOpenBall 0 (zero_lt_one.trans hR)).of_le hk _)
      (hf := (TauCeti.isLocalDiffeomorph_sphereBicollar hid hk
        (unitBallParameter_pos hR).ne') q))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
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

/-- The radial atlas on the literal bounded exterior subtype, constructed when `1 ≤ k`. -/
@[instance_reducible]
def boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (boundedBallExterior e) :=
  (isBicollar_boundedRadialBicollar hR e hk).sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- For `1 ≤ k`, the manifold boundary is the actual bounded `e`-image of the unit sphere. -/
theorem boundary_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) (hk : 1 ≤ k) :
    letI := boundedBallExteriorSuccChartedSpace hR e hk
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorSuccChartedSpace hR e hk
  rw [← range_boundedRadialZeroSlice hR e]
  exact (isBicollar_boundedRadialBicollar hR e hk).boundary_sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- For `1 ≤ k`, the manifold interior is the complement of the actual embedded closed unit
ball. -/
theorem interior_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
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

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- For `1 ≤ k` and `k ≤ ∞`, the bounded radial atlas makes the literal exterior a `C^k`
manifold with boundary. -/
theorem isManifold_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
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

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- For `1 ≤ k` and `k ≤ ∞`, inclusion of the literal bounded exterior into the ambient
manifold is `C^k`. -/
theorem contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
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

/-- The actual bounded annulus with radial coordinate at least one. -/
abbrev imageRadialAnnulus
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  e '' {z | 1 ≤ ‖(z : 𝔼)‖}

/-- The part covered by the nonnegative radial chart. -/
abbrev boundedRadialAnnulus (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) : Set M :=
  boundedRadialBicollar hR e '' (univ ×ˢ Ici 0)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) k M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The radial-chart domain is both the actual annulus `1 ≤ r < R` and the radial part of the
literal bounded exterior. -/
theorem boundedRadialAnnulus_eq (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) k (openBall (0 : 𝔼) R) M) :
    boundedRadialAnnulus (zero_lt_one.trans hR) e = imageRadialAnnulus e ∧
      boundedRadialAnnulus (zero_lt_one.trans hR) e =
        boundedBallExterior e ∩ range (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  constructor
  · unfold boundedRadialAnnulus imageRadialAnnulus
    ext y
    constructor
    · rintro ⟨⟨u, t⟩, hq, rfl⟩
      simp only [mem_prod, mem_univ, true_and, mem_Ici] at hq
      refine ⟨univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
        ((unitBallParameter R * Real.exp t) • (u : 𝔼)), ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, norm_boundedRadialBicollar_source hR (u, t)]
        exact (radial_time_iff_one_le_radius hR t).1 hq
      · exact (boundedRadialBicollar_apply (zero_lt_one.trans hR) e (u, t)).symm
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hxz⟩ := surjective_univBallToOpenBall (0 : 𝔼)
        (zero_lt_one.trans hR) z
      have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
      have hax : unitBallParameter R ≤ ‖x‖ := by
        rw [← not_lt]
        intro hxa
        have hzlt : ‖(z : 𝔼)‖ < 1 := by
          rw [← hxz]
          exact (norm_univBallToOpenBall_lt_one_iff hR x).2 hxa
        exact (not_lt_of_ge hz) hzlt
      have hxpos : 0 < ‖x‖ := ha.trans_le hax
      let u : sphere (0 : 𝔼) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, hxpos.ne']⟩
      let t : ℝ := Real.log (‖x‖ / unitBallParameter R)
      have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hax))
      have hrepr : (unitBallParameter R * Real.exp t) • (u : 𝔼) = x := by
        dsimp [t, u]
        rw [Real.exp_log (div_pos hxpos ha), smul_smul]
        have hscalar :
            unitBallParameter R * (‖x‖ / unitBallParameter R) * ‖x‖⁻¹ = 1 := by
          field_simp [ha.ne', hxpos.ne']
        rw [hscalar, one_smul]
      refine ⟨(u, t), ⟨mem_univ _, ht⟩, ?_⟩
      rw [boundedRadialBicollar_apply, hrepr, hxz]
  · rw [boundedRadialAnnulus, ← preimage_boundedRadialBicollar hR e]
    exact Set.image_preimage_eq_inter_range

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

/-- The Euclidean witness contains a point: twice any unit vector lies in its exterior. -/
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

variable {n : ℕ} {k : WithTop ℕ∞} {δ : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) k M] [BoundarylessManifold (𝓡 n) M]

/-- For dimension `n ≥ 1`, source radius `1+δ` and `1 ≤ k`, the bounded radial atlas on exactly
the complement of the embedded open unit ball. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) (hk : 1 ≤ k) :
    letI : NeZero n := NeZero.of_pos hn
    ChartedSpace (EuclideanHalfSpace n)
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    exact boundedBallExteriorSuccChartedSpace (m := m) (R := 1 + δ) (by linarith) e hk

/-- For `1 ≤ k` and `k ≤ ∞`, the literal bounded radial atlas is a `C^k` manifold with boundary
for every `n ≥ 1`. -/
theorem isManifold_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e hk₁
    IsManifold (𝓡∂ n) k
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e hk₁
    simpa [boundedBallExteriorChartedSpace] using
      isManifold_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e hk₁ hk

/-- For `1 ≤ k`, the manifold boundary is the embedded unit sphere. -/
theorem boundary_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e hk
    (𝓡∂ n).boundary
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹' (e '' (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e hk
    simpa [boundedBallExteriorChartedSpace] using
      boundary_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e hk

/-- For `1 ≤ k`, the manifold interior avoids the embedded closed ball. -/
theorem interior_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ) (hk : 1 ≤ k)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e hk
    (𝓡∂ n).interior
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹'
        (e '' (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e hk
    simpa [boundedBallExteriorChartedSpace] using
      interior_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e hk

/-- For `1 ≤ k` and `k ≤ ∞`, inclusion of the exact exterior into the ambient manifold is
`C^k`. -/
theorem contMDiff_subtypeVal_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) k
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e hk₁
    ContMDiff (𝓡∂ n) (𝓡 n) k
      (Subtype.val :
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) →
          M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e hk₁
    simpa [boundedBallExteriorChartedSpace] using
      contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e hk₁ hk

end TauCeti.SmoothEmbedding
