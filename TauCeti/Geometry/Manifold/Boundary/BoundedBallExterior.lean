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
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exterior of a bounded smoothly embedded ball

Let `e` be a smooth embedding of the open ball of radius `R` in a Euclidean space into a
boundaryless manifold of the same dimension, where `1 < R`. This file constructs a smooth
manifold-with-boundary structure on the literal complement of `e` applied to the open unit ball.
It does not extend `e` beyond its bounded source.

The bounded radial parametrization is the composition of `e`, Mathlib's homeomorphism
`OpenPartialHomeomorph.univBall` from Euclidean space onto that bounded ball, and exponential
polar coordinates `TauCeti.sphereBicollar (_root_.id)`. At parameter radius
`unitBallParameter R = (sqrt (R^2 - 1))⁻¹`, the zero slice is exactly the embedded unit sphere.
The nonnegative time side has radial coordinates `1 ≤ r < R`. Applying
`TauCeti.IsBicollar.sideChartedSpace` gives radial boundary charts and retains the ambient
manifold's interior charts, including their compatibility with the radial atlas.

The final declarations use the roadmap binders `n ≥ 1`, `R = 1 + δ`, and `δ > 0` directly. In
particular, they include one-dimensional manifolds and their two-point zero-dimensional sphere.
No connectedness or compactness assumption on the ambient manifold and no global collar theorem
is needed. A concrete Euclidean inclusion and a nonempty exterior witness are also supplied.
-/

public section
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

/-- The open metric ball as an open subtype; this is the actual bounded source. -/
def openBall {E : Type*} [PseudoMetricSpace E] (c : E) (r : ℝ) : Opens E :=
  ⟨ball c r, isOpen_ball⟩

@[simp] theorem coe_openBall {E : Type*} [PseudoMetricSpace E] (c : E) (r : ℝ) :
    (openBall c r : Set E) = ball c r := by
  rw [openBall, Opens.coe_mk]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mathlib's radial parametrization with its literal bounded open-ball codomain. -/
def univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) : openBall c r :=
  ⟨OpenPartialHomeomorph.univBall c r x, by
    rw [← SetLike.mem_coe, coe_openBall, ← OpenPartialHomeomorph.univBall_target c hr]
    exact (OpenPartialHomeomorph.univBall c r).map_source (by
      rw [OpenPartialHomeomorph.univBall_source c r]; exact mem_univ x)⟩

@[simp] theorem coe_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) (x : E) :
    (univBallToOpenBall c hr x : E) = OpenPartialHomeomorph.univBall c r x := by
  rw [univBallToOpenBall]

/-- The radial parametrization covers its literal open-ball codomain. -/
theorem surjective_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    Function.Surjective (univBallToOpenBall c hr) := by
  intro z
  have hz : (z : E) ∈ (openBall c r : Set E) := z.property
  refine ⟨(OpenPartialHomeomorph.univBall c r).symm z, Subtype.ext ?_⟩
  rw [coe_univBallToOpenBall]
  exact (OpenPartialHomeomorph.univBall c r).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target c hr, ← coe_openBall]
    exact hz)

/-- The radial parametrization is a topological embedding. -/
theorem isEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsEmbedding (univBallToOpenBall c hr) := by
  have hΘ : IsOpenEmbedding (OpenPartialHomeomorph.univBall c r) :=
    (OpenPartialHomeomorph.univBall c r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source c r)
  exact hΘ.isEmbedding.codRestrict (openBall c r) (fun x => (univBallToOpenBall c hr x).property)

/-- The radial parametrization is a local diffeomorphism into its open-ball codomain. -/
theorem isLocalDiffeomorph_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (univBallToOpenBall c hr) := by
  have hΘ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (OpenPartialHomeomorph.univBall c r) := by
    intro x
    exact OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn
      (OpenPartialHomeomorph.univBall c r)
      (contMDiffOn_iff_contDiffOn.2 OpenPartialHomeomorph.contDiff_univBall.contDiffOn)
      (by rw [OpenPartialHomeomorph.univBall_target c hr]
          exact contMDiffOn_iff_contDiffOn.2
            OpenPartialHomeomorph.contDiffOn_univBall_symm)
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ x)
  intro x
  apply IsLocalDiffeomorphAt.of_comp_left (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    (K := 𝓘(ℝ, E)) (f := (Subtype.val : openBall c r → E))
    (e := univBallToOpenBall c hr)
  · simpa only [Function.comp_def, coe_univBallToOpenBall] using hΘ x
  · exact TauCeti.isLocalDiffeomorph_subtype_val _
  · exact (isEmbedding_univBallToOpenBall c hr).continuous.continuousAt

/-- The radial parametrization is an open embedding onto its bounded codomain. -/
theorem isOpenEmbedding_univBallToOpenBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (univBallToOpenBall c hr) :=
  (isEmbedding_univBallToOpenBall c hr).isOpenEmbedding_of_surjective
    (surjective_univBallToOpenBall c hr)

/-- The parameter sphere mapped to the unit sphere by `univBall 0 R`. -/
def unitBallParameter (R : ℝ) : ℝ := (√(R ^ 2 - 1))⁻¹

/-- The parameter radius is positive when the bounded source has nonzero radial room. -/
theorem unitBallParameter_pos {R : ℝ} (hR : 1 < R) : 0 < unitBallParameter R := by
  rw [unitBallParameter]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))

private theorem unitBallParameter_mul_sqrt_aux {R : ℝ} (hR : 1 < R) :
    unitBallParameter R * √(R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hD : 0 < √(R ^ 2 - 1) := Real.sqrt_pos.mpr hk
  simpa only [unitBallParameter] using inv_mul_cancel₀ hD.ne'

private theorem unitBallParameter_sq_mul_aux {R : ℝ} (hR : 1 < R) :
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) = 1 := by
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  calc
    (unitBallParameter R) ^ 2 * (R ^ 2 - 1) =
        (unitBallParameter R) ^ 2 * (√(R ^ 2 - 1)) ^ 2 := by
      rw [Real.sq_sqrt hk.le]
    _ = (unitBallParameter R * √(R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow]
    _ = 1 := by rw [unitBallParameter_mul_sqrt_aux hR, one_pow]

/-- `univBall 0 R` rescales norms by `s ↦ R * s / √(1+s²)`. -/
theorem norm_coe_univBallToOpenBall {R : ℝ} (hR : 0 < R) (x : E) :
    ‖(univBallToOpenBall 0 hR x : E)‖ = R * ‖x‖ / √(1 + ‖x‖ ^ 2) := by
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have hRdiv : 0 ≤ R / √(1 + ‖x‖ ^ 2) := div_nonneg hR.le hs.le
  rw [coe_univBallToOpenBall, OpenPartialHomeomorph.univBall_apply hR]
  simp only [vadd_eq_add, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hRdiv]
  ring

/-- The parameter ball corresponds exactly to the actual open unit ball. -/
theorem norm_univBallToOpenBall_lt_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ < 1 ↔
      ‖x‖ < unitBallParameter R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
  have hscale := unitBallParameter_sq_mul_aux hR
  rw [norm_coe_univBallToOpenBall hR0, div_lt_one hs,
    Real.lt_sqrt (mul_nonneg hR0.le (norm_nonneg x)),
    ← sq_lt_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    by_contra hn
    have hle : (unitBallParameter R) ^ 2 ≤ ‖x‖ ^ 2 := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hle hk.le
    nlinarith only [h, hm, hscale]
  · intro h
    have hm := mul_lt_mul_of_pos_right h hk
    nlinarith only [h, hm, hscale]

/-- The parameter sphere corresponds exactly to the actual unit sphere. -/
theorem norm_univBallToOpenBall_eq_one_iff {R : ℝ} (hR : 1 < R) (x : E) :
    ‖(univBallToOpenBall 0 (zero_lt_one.trans hR) x : E)‖ = 1 ↔
      ‖x‖ = unitBallParameter R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hk : 0 < R ^ 2 - 1 := by
    have h₁ : 0 < R - 1 := sub_pos.mpr hR
    have h₂ : 0 < R + 1 := by linarith
    nlinarith [mul_pos h₁ h₂]
  have hsum : 0 < 1 + ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)
  have hs : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hsum
  have ha : 0 < unitBallParameter R := unitBallParameter_pos hR
  have hRs : 0 ≤ R * ‖x‖ := mul_nonneg hR0.le (norm_nonneg x)
  have hscale := unitBallParameter_sq_mul_aux hR
  rw [norm_coe_univBallToOpenBall hR0, div_eq_one_iff_eq hs.ne',
    ← sq_eq_sq₀ hRs (Real.sqrt_nonneg _), Real.sq_sqrt hsum.le,
    ← sq_eq_sq₀ (norm_nonneg x) ha.le]
  constructor
  · intro h
    apply mul_right_cancel₀ hk.ne'
    nlinarith only [h, hscale]
  · intro h
    have hm := congrArg (fun z : ℝ => z * (R ^ 2 - 1)) h
    nlinarith only [hm, hscale]

end TauCeti

namespace TauCeti.SmoothEmbedding

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M]
  {R : ℝ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (m + 1))

/-- The open unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageOpenUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' ball 0 1)

/-- The unit sphere inside the bounded source and its actual image under `e`. -/
abbrev imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' sphere 0 1)

/-- The closed unit ball inside the bounded source and its actual image under `e`. -/
abbrev imageClosedUnitBall
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' (Subtype.val ⁻¹' closedBall 0 1)

/-- The literal exterior of the embedded open unit ball. -/
abbrev boundedBallExterior
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  (imageOpenUnitBall e)ᶜ

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Membership in the embedded open unit ball is computed in the bounded source by injectivity. -/
theorem mem_imageOpenUnitBall_iff (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞
    (openBall (0 : 𝔼) R) M) (z : openBall (0 : 𝔼) R) :
    e z ∈ imageOpenUnitBall e ↔ ‖(z : 𝔼)‖ < 1 := by
  simpa only [imageOpenUnitBall, mem_preimage, mem_ball_zero_iff] using
    (e.isEmbedding.injective.mem_set_image (s := Subtype.val ⁻¹' ball (0 : 𝔼) 1) (a := z))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Removing the boundary sphere gives the complement of the actual embedded closed unit ball. -/
theorem boundedBallExterior_sdiff_imageUnitSphere
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    boundedBallExterior e \ imageUnitSphere e = (imageClosedUnitBall e)ᶜ := by
  unfold boundedBallExterior imageClosedUnitBall imageUnitSphere imageOpenUnitBall
  rw [← ball_union_sphere, preimage_union, image_union, compl_union, Set.sdiff_eq]

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- An equal-dimension smooth embedding from the bounded open ball is an open embedding. -/
theorem isOpenEmbedding_bounded (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞
    (openBall (0 : 𝔼) R) M) : IsOpenEmbedding e := by
  rw [isOpenEmbedding_iff_isEmbedding_isOpenMap]
  exact ⟨e.isEmbedding, (e.isLocalDiffeomorph (by simp) (by simp)).isOpenMap⟩

/-- The bounded exponential radial map. Its middle map has the given bounded open-ball codomain;
all its evaluations use the original `e`, with no full-space extension. -/
abbrev boundedRadialBicollar (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 × ℝ → M :=
  e ∘ (univBallToOpenBall 0 hR) ∘
    TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R)

/-- The zero slice of the bounded radial map. -/
abbrev boundedRadialZeroSlice (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    sphere (0 : 𝔼) 1 → M :=
  fun u => e (univBallToOpenBall 0 hR (unitBallParameter R • (u : 𝔼)))

/-- The radial parametrization maps the parameter sphere onto the actual bounded unit sphere. -/
theorem univBallToOpenBall_image_sphere (hR : 1 < R) :
    univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) '' sphere 0 (unitBallParameter R) =
      Subtype.val ⁻¹' sphere 0 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (TauCeti.univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) x : 𝔼) ∈
      sphere 0 1
    exact mem_sphere_zero_iff_norm.mpr
      ((TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mpr
        (mem_sphere_zero_iff_norm.mp hx))
  · intro hz
    obtain ⟨x, rfl⟩ := TauCeti.surjective_univBallToOpenBall
      (0 : 𝔼) (zero_lt_one.trans hR) z
    change (TauCeti.univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR) x : 𝔼) ∈
      sphere 0 1 at hz
    refine ⟨x, ?_, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr
      ((TauCeti.norm_univBallToOpenBall_eq_one_iff hR x).mp
        (mem_sphere_zero_iff_norm.mp hz))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The zero-slice range is exactly the actual embedded sphere. -/
theorem range_boundedRadialZeroSlice (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    range (boundedRadialZeroSlice (zero_lt_one.trans hR) e) = imageUnitSphere e := by
  -- Expose the three composing maps before computing their ranges.
  change range (e ∘ univBallToOpenBall 0 (zero_lt_one.trans hR) ∘
    fun u : sphere (0 : 𝔼) 1 => unitBallParameter R • (u : 𝔼)) =
      e '' (Subtype.val ⁻¹' sphere 0 1)
  rw [range_comp, range_comp, range_smul_coe_sphere (unitBallParameter_pos hR),
    univBallToOpenBall_image_sphere hR]

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The bounded radial map is a bicollar of its zero slice. -/
theorem isBicollar_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsBicollar (boundedRadialZeroSlice (zero_lt_one.trans hR) e)
      (boundedRadialBicollar (zero_lt_one.trans hR) e) where
  isOpenEmbedding := by
    -- The open embeddings compose in the same order as the bounded radial map.
    change IsOpenEmbedding (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
    exact (isOpenEmbedding_bounded e).comp
        ((isOpenEmbedding_univBallToOpenBall 0 (zero_lt_one.trans hR)).comp
          (Topology.IsOpenEmbedding.id.isBicollar_sphereBicollar
            (unitBallParameter_pos hR)).isOpenEmbedding)
  apply_zero u := by
    -- Rewrite only the public radial formula; its module does not expose the function body.
    change e (univBallToOpenBall 0 (zero_lt_one.trans hR)
      (TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R) (u, 0))) =
        e (univBallToOpenBall 0 (zero_lt_one.trans hR) (unitBallParameter R • (u : 𝔼)))
    rw [TauCeti.sphereBicollar_apply]
    simp

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Evaluation exposes the original bounded-source coercions. -/
theorem boundedRadialBicollar_apply (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M)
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

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The nonnegative radial half is exactly the part lying in the literal bounded exterior. -/
theorem preimage_boundedRadialBicollar (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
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

/-- The actual closed-unit-ball inclusion into the larger bounded open ball. -/
abbrev closedUnitBallToOpenBall (hR : 1 < R) (x : closedBall (0 : 𝔼) 1) :
    openBall (0 : 𝔼) R :=
  ⟨x, by
    rw [← SetLike.mem_coe, coe_openBall, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 x.property).trans_lt hR⟩

@[simp] theorem coe_closedUnitBallToOpenBall (hR : 1 < R) (x : closedBall (0 : 𝔼) 1) :
    (closedUnitBallToOpenBall (R := R) hR x : 𝔼) = x := by
  rw [closedUnitBallToOpenBall]

/-- The actual closed-unit-ball inclusion is continuous. -/
theorem continuous_closedUnitBallToOpenBall (hR : 1 < R) :
    Continuous (closedUnitBallToOpenBall (m := m) (R := R) hR) := by
  unfold closedUnitBallToOpenBall
  exact continuous_subtypeVal.subtype_mk (fun x : closedBall (0 : 𝔼) 1 => by
    rw [← SetLike.mem_coe, coe_openBall, mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 x.property).trans_lt hR)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The actual embedded closed unit ball is the range of the closed-ball composite. -/
theorem imageClosedUnitBall_eq_range (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    imageClosedUnitBall e = range (e ∘ closedUnitBallToOpenBall hR) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    let x : closedBall (0 : 𝔼) 1 := ⟨z, hz⟩
    refine ⟨x, ?_⟩
    change e (closedUnitBallToOpenBall hR x) = e z
    apply congrArg e
    apply Subtype.ext
    exact coe_closedUnitBallToOpenBall hR x
  · rintro ⟨x, rfl⟩
    refine ⟨closedUnitBallToOpenBall hR x, ?_, rfl⟩
    change (closedUnitBallToOpenBall hR x : 𝔼) ∈ closedBall 0 1
    rw [coe_closedUnitBallToOpenBall]
    exact x.property

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The actual embedded closed unit ball is compact. -/
theorem isCompact_imageClosedUnitBall (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsCompact (imageClosedUnitBall e) := by
  rw [imageClosedUnitBall_eq_range hR e]
  exact isCompact_range (e.contMDiff.continuous.comp (continuous_closedUnitBallToOpenBall hR))

omit [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Away from the actual embedded sphere, the bounded exterior is open. -/
theorem isOpen_boundedBallExterior_sdiff (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsOpen (boundedBallExterior e \ range (boundedRadialZeroSlice (zero_lt_one.trans hR) e)) := by
  rw [range_boundedRadialZeroSlice hR e, boundedBallExterior_sdiff_imageUnitSphere]
  exact (isCompact_imageClosedUnitBall hR e).isClosed.isOpen_compl

omit [T2Space M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The bounded radial map is a smooth local diffeomorphism of the cylinder. -/
theorem isLocalDiffeomorph_boundedRadialBicollar [Fact (Module.finrank ℝ 𝔼 = m + 1)]
    (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have hid : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (_root_.id : 𝔼 → 𝔼) := by
    rw [← Diffeomorph.coe_refl (𝓡 (m + 1)) 𝔼 ∞]
    exact (Diffeomorph.refl (𝓡 (m + 1)) 𝔼 ∞).isLocalDiffeomorph
  -- Keep the actual root-identity radial composition visible during composition.
  change IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞
    (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  intro q
  exact IsLocalDiffeomorphAt.comp (hg := e.isLocalDiffeomorph (by simp) (by simp) _)
    (hf := IsLocalDiffeomorphAt.comp
      (hg := isLocalDiffeomorph_univBallToOpenBall 0 (zero_lt_one.trans hR) _)
      (hf := (TauCeti.isLocalDiffeomorph_sphereBicollar hid (by simp)
        (unitBallParameter_pos hR).ne') q))

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The bounded radial map is smooth as a map from the cylinder to the ambient manifold. -/
theorem contMDiff_boundedRadialBicollar
    (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞
      (boundedRadialBicollar (zero_lt_one.trans hR) e) := by
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have hid : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (_root_.id : 𝔼 → 𝔼) :=
    contMDiff_id
  -- Smoothness is proved for precisely the three maps defining the bounded bicollar.
  change ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞
    (e ∘ (univBallToOpenBall 0 (zero_lt_one.trans hR)) ∘
      TauCeti.sphereBicollar (_root_.id : 𝔼 → 𝔼) (unitBallParameter R))
  exact e.contMDiff.comp ((isLocalDiffeomorph_univBallToOpenBall 0
    (zero_lt_one.trans hR)).contMDiff.comp (TauCeti.contMDiff_sphereBicollar hid))

/-- The radial atlas, constructed directly on the literal bounded exterior subtype. -/
@[instance_reducible]
def boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (boundedBallExterior e) :=
  (isBicollar_boundedRadialBicollar hR e).sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The manifold boundary is the actual bounded `e`-image of the unit sphere. -/
theorem boundary_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorSuccChartedSpace hR e
    (𝓡∂ (m + 1)).boundary (boundedBallExterior e) = Subtype.val ⁻¹' imageUnitSphere e := by
  let := boundedBallExteriorSuccChartedSpace hR e
  rw [← range_boundedRadialZeroSlice hR e]
  exact (isBicollar_boundedRadialBicollar hR e).boundary_sideChartedSpace
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The manifold interior is the complement of the actual embedded closed unit ball. -/
theorem interior_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorSuccChartedSpace hR e
    (𝓡∂ (m + 1)).interior (boundedBallExterior e) =
      Subtype.val ⁻¹' (imageClosedUnitBall e)ᶜ := by
  let := boundedBallExteriorSuccChartedSpace hR e
  rw [← ModelWithCorners.compl_boundary, boundary_boundedBallExteriorSuccChartedSpace hR e,
    ← preimage_compl, ← boundedBallExterior_sdiff_imageUnitSphere, Set.sdiff_eq,
    preimage_inter, preimage_compl]
  ext x
  simp

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The bounded radial atlas makes the literal exterior a smooth manifold with boundary. -/
theorem isManifold_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorSuccChartedSpace hR e
    IsManifold (𝓡∂ (m + 1)) ∞ (boundedBallExterior e) := by
  let := boundedBallExteriorSuccChartedSpace hR e
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have : IsManifold (𝓡 m) ∞ (sphere (0 : 𝔼) 1) := IsManifold.of_le le_top
  exact (isBicollar_boundedRadialBicollar hR e).isManifold_sideChartedSpace
    (isLocalDiffeomorph_boundedRadialBicollar hR e)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

omit [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- Inclusion of the literal bounded exterior into the ambient manifold is smooth. -/
theorem contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
    letI := boundedBallExteriorSuccChartedSpace hR e
    ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : boundedBallExterior e → M) := by
  let := boundedBallExteriorSuccChartedSpace hR e
  have : Fact (Module.finrank ℝ 𝔼 = m + 1) := ⟨by simp⟩
  have : IsManifold (𝓡 m) ∞ (sphere (0 : 𝔼) 1) := IsManifold.of_le le_top
  exact (isBicollar_boundedRadialBicollar hR e).contMDiff_subtypeVal_sideChartedSpace
    (contMDiff_boundedRadialBicollar hR e)
    (preimage_boundedRadialBicollar hR e) (isOpen_boundedBallExterior_sdiff hR e)

/-- The actual bounded annulus with radial coordinate at least one. -/
abbrev imageRadialAnnulus
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  e '' {z | 1 ≤ ‖(z : 𝔼)‖}

/-- The part covered by the nonnegative radial chart. -/
abbrev boundedRadialAnnulus (hR : 0 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) : Set M :=
  boundedRadialBicollar hR e '' (univ ×ˢ Ici 0)

omit [T2Space M] [IsManifold (𝓡 (m + 1)) ∞ M] [BoundarylessManifold (𝓡 (m + 1)) M] in
/-- The radial-chart domain is both the actual annulus `1 ≤ r < R` and the radial part of the
literal bounded exterior. -/
theorem boundedRadialAnnulus_eq (hR : 1 < R)
    (e : SmoothEmbedding 𝓘(ℝ, 𝔼) (𝓡 (m + 1)) ∞ (openBall (0 : 𝔼) R) M) :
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
      · change 1 ≤ ‖(univBallToOpenBall (0 : 𝔼) (zero_lt_one.trans hR)
          ((unitBallParameter R * Real.exp t) • (u : 𝔼)) : 𝔼)‖
        rw [norm_boundedRadialBicollar_source hR (u, t)]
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
      have hratio : 1 ≤ ‖x‖ / unitBallParameter R :=
        (le_div_iff₀ ha).2 (by simpa using hax)
      have ht : 0 ≤ t := Real.log_nonneg hratio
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

/-- The Euclidean bounded-ball inclusion, a concrete nonvacuous input to the wrapper. -/
def euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (_hR : 0 < R) :
    SmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R) (EuclideanSpace ℝ (Fin (m + 1))) :=
  SmoothEmbedding.ofOpens (openBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)

/-- For the Euclidean inclusion, the exterior is the complement of the open unit ball. -/
theorem boundedBallExterior_euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (hR : 1 < R) :
    SmoothEmbedding.boundedBallExterior
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR)) =
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)ᶜ := by
  have himage : SmoothEmbedding.imageOpenUnitBall
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR)) =
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (z : EuclideanSpace ℝ (Fin (m + 1))) ∈ ball 0 1 at hz
      simpa only [euclideanOpenBallEmbedding, SmoothEmbedding.ofOpens_apply] using hz
    · intro hx
      have hxR : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
        mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans hR)
      refine ⟨⟨x, ?_⟩, hx, ?_⟩
      · rw [← SetLike.mem_coe, coe_openBall]
        exact hxR
      · simp [euclideanOpenBallEmbedding]
  unfold SmoothEmbedding.boundedBallExterior
  rw [himage]

/-- The Euclidean witness contains a point: twice any unit vector lies in its exterior. -/
theorem nonempty_boundedBallExterior_euclideanOpenBallEmbedding (m : ℕ) {R : ℝ} (hR : 1 < R) :
    (SmoothEmbedding.boundedBallExterior
      (euclideanOpenBallEmbedding m (zero_lt_one.trans hR))).Nonempty := by
  rw [boundedBallExterior_euclideanOpenBallEmbedding m hR]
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

variable {n : ℕ} {δ : ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [BoundarylessManifold (𝓡 n) M]

/-- For the literal roadmap dimension `n ≥ 1` and radius `1+δ`, the bounded radial atlas on
exactly the complement of the embedded open unit ball. -/
@[instance_reducible]
def boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    ChartedSpace (EuclideanHalfSpace n)
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    exact boundedBallExteriorSuccChartedSpace (m := m) (R := 1 + δ) (by linarith) e

/-- The literal bounded radial atlas is a smooth manifold with boundary for every `n ≥ 1`. -/
theorem isManifold_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    IsManifold (𝓡∂ n) ∞
      ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      isManifold_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e

/-- In the literal roadmap binders, the manifold boundary is the embedded unit sphere. -/
theorem boundary_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    (𝓡∂ n).boundary
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹' (e '' (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      boundary_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e

/-- In the literal roadmap binders, the manifold interior avoids the embedded closed ball. -/
theorem interior_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    (𝓡∂ n).interior
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) =
      Subtype.val ⁻¹'
        (e '' (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      interior_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e

/-- Inclusion of the exact exterior into the ambient manifold is smooth in the roadmap binders. -/
theorem contMDiff_subtypeVal_boundedBallExteriorChartedSpace (hn : 1 ≤ n) (hδ : 0 < δ)
    (e : SmoothEmbedding (𝓡 n) (𝓡 n) ∞
      (openBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ)) M) :
    letI : NeZero n := NeZero.of_pos hn
    letI := boundedBallExteriorChartedSpace hn hδ e
    ContMDiff (𝓡∂ n) (𝓡 n) ∞
      (Subtype.val :
        ↥((e '' (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) 1))ᶜ : Set M) →
          M) := by
  let : NeZero n := NeZero.of_pos hn
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    let := boundedBallExteriorChartedSpace hn hδ e
    simpa [boundedBallExteriorChartedSpace] using
      contMDiff_subtypeVal_boundedBallExteriorSuccChartedSpace (m := m)
        (R := 1 + δ) (by linarith) e

end TauCeti.SmoothEmbedding
