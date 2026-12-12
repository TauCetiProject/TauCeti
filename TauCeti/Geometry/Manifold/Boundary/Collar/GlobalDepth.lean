/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.Global
import TauCeti.Geometry.Manifold.Instances.HalfLine

/-!
# The depth of a smooth collar and its global cut-off

Let `c : ∂M × [0, 1) → M` be a smooth collar (`TauCeti.SmoothCollar`). On its image the inverse
of `c` splits into two smooth maps: the depth `TauCeti.SmoothCollar.depth`, sending `c (y, t)` to
`t`, and the collar retraction `TauCeti.SmoothCollar.retraction`, sending `c (y, t)` to `y`.
For an arbitrary topological collar these are the components of
`TauCeti.IsCollar.collarCoord`, which are only continuous; here the inverse of `c` is the
diffeomorphism `TauCeti.SmoothCollar.diffeomorphOpensRange`, so both maps are smooth.

The depth is only defined on the image of the collar. Cutting it off gives a global smooth
function `TauCeti.SmoothCollar.globalDepth : M → ℝ`, the global depth: it equals the depth on the
part of the collar of depth at most `1 / 4`, it is the constant `1 / 2` outside the part of the
collar of depth less than `1 / 2`, and in between it is `TauCeti.SmoothCollar.depthProfile`
applied to the depth, a smooth function of the depth that is positive away from depth `0`.
Smoothness of the cut-off needs the part of the collar of depth at most `1 / 2` to be closed,
which holds when the boundary is compact and `M` is Hausdorff. The global depth vanishes
exactly on the boundary and is a global boundary defining function
(`TauCeti.SmoothCollar.isBoundaryDefiningFunctionOn_globalDepth`).

Neat embeddings of a compact collared manifold use the global depth as their last coordinate.

## Main definitions

* `TauCeti.SmoothCollar.depth`: the depth of a point of the image of a smooth collar.
* `TauCeti.SmoothCollar.retraction`: the smooth retraction of the image of a collar onto the
  boundary.
* `TauCeti.SmoothCollar.depthProfile`: the cut-off profile `[0, ∞) → [0, 1 / 2]`, the identity
  on `[0, 1 / 4]` and constant `1 / 2` on `[1 / 2, ∞)`.
* `TauCeti.SmoothCollar.globalDepth`: the global depth, a smooth function on `M`.

## Main results

* `TauCeti.SmoothCollar.contMDiff_depth`, `TauCeti.SmoothCollar.contMDiff_retraction`: the depth
  and the retraction are smooth.
* `TauCeti.SmoothCollar.globalDepth_apply_of_le`: the global depth of `c (y, t)` is `t` for
  `t ≤ 1 / 4`.
* `TauCeti.SmoothCollar.contMDiff_globalDepth`: the global depth is smooth.
* `TauCeti.SmoothCollar.isBoundaryDefiningFunctionOn_globalDepth`: the global depth is a global
  boundary defining function.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6.
-/

public section

noncomputable section

open Function Set Topology Filter

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) M

namespace SmoothCollar

/-! ### Depth and retraction on the image of a collar -/

section DepthRetraction

variable (c : SmoothCollar n k M)

/-- The depth `t` of a point `c (y, t)` of the image of a smooth collar. -/
def depth (x : c.opensRange) : ℝ :=
  ((c.diffeomorphOpensRange.symm x).2 : EuclideanHalfSpace 1).val 0

/-- The collar retraction `c (y, t) ↦ y` of the image of a smooth collar onto the boundary. -/
def retraction (x : c.opensRange) : ↥B :=
  (c.diffeomorphOpensRange.symm x).1

/-- The inverse of the diffeomorphism onto the image of a collar sends `c p` back to `p`. -/
theorem diffeomorphOpensRange_symm_apply (p : ↥B × normalIioOpens 1) :
    c.diffeomorphOpensRange.symm ⟨c p, c.apply_mem_opensRange p⟩ = p :=
  c.diffeomorphOpensRange.symm_apply_eq.2 (Subtype.ext (by simp))

/-- The depth of `c (y, t)` is `t`. -/
@[simp]
theorem depth_apply (p : ↥B × normalIioOpens 1) :
    c.depth ⟨c p, c.apply_mem_opensRange p⟩ = (p.2 : EuclideanHalfSpace 1).val 0 := by
  simp [depth, diffeomorphOpensRange_symm_apply]

/-- The collar retraction sends `c (y, t)` to `y`. -/
@[simp]
theorem retraction_apply (p : ↥B × normalIioOpens 1) :
    c.retraction ⟨c p, c.apply_mem_opensRange p⟩ = p.1 := by
  simp [retraction, diffeomorphOpensRange_symm_apply]

/-- A point of the image of a collar is the collar applied to its retraction and its depth
coordinates. -/
theorem apply_diffeomorphOpensRange_symm (x : c.opensRange) :
    c (c.diffeomorphOpensRange.symm x) = x := by
  have h := c.coe_diffeomorphOpensRange_apply (c.diffeomorphOpensRange.symm x)
  rw [Diffeomorph.apply_symm_apply] at h
  exact h.symm

/-- The depth is nonnegative. -/
theorem depth_nonneg (x : c.opensRange) : 0 ≤ c.depth x :=
  ((c.diffeomorphOpensRange.symm x).2 : EuclideanHalfSpace 1).property

/-- The depth is less than `1`. -/
theorem depth_lt_one (x : c.opensRange) : c.depth x < 1 :=
  mem_normalIioOpens.1 (c.diffeomorphOpensRange.symm x).2.property

/-- The depth vanishes exactly on the boundary. -/
theorem depth_eq_zero_iff (x : c.opensRange) : c.depth x = 0 ↔ (x : M) ∈ B := by
  have h := c.apply_mem_interior_iff (c.diffeomorphOpensRange.symm x)
  rw [c.apply_diffeomorphOpensRange_symm] at h
  simpa [depth, ← ModelWithCorners.compl_boundary, not_iff_not] using h.symm

/-- The collar retraction fixes the boundary. -/
@[simp]
theorem retraction_boundary (y : ↥B) :
    c.retraction ⟨y, c.mem_opensRange.2 ⟨_, c.apply_zero y⟩⟩ = y := by
  simpa using c.retraction_apply (y, normalIioOpensZero one_pos)

/-- The depth on the image of a collar is `C^k`. -/
theorem contMDiff_depth : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.depth :=
  (contMDiff_val_zero.comp (contMDiff_subtypeVal.comp
    (contMDiff_snd.comp c.diffeomorphOpensRange.symm.contMDiff)))

/-- The collar retraction is `C^k`. -/
theorem contMDiff_retraction : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) k c.retraction :=
  contMDiff_fst.comp c.diffeomorphOpensRange.symm.contMDiff

end DepthRetraction

/-! ### The global depth -/

/-- The cut-off profile of the global depth: `t ↦ t + σ(4 t - 1) (1 / 2 - t)` for the smooth
transition function `σ`. It is the identity on `(-∞, 1 / 4]`, constant `1 / 2` on `[1 / 2, ∞)`,
and a convex combination of `t` and `1 / 2` in between. -/
def depthProfile (t : ℝ) : ℝ :=
  t + Real.smoothTransition (4 * t - 1) * (1 / 2 - t)

/-- The cut-off profile is the identity on `(-∞, 1 / 4]`. -/
theorem depthProfile_eq_self_of_le {t : ℝ} (ht : t ≤ 1 / 4) : depthProfile t = t := by
  simp [depthProfile, Real.smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith)]

/-- The cut-off profile is constant `1 / 2` on `[1 / 2, ∞)`. -/
theorem depthProfile_eq_half_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : depthProfile t = 1 / 2 := by
  rw [depthProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The cut-off profile is positive on `(0, ∞)`. -/
theorem depthProfile_pos {t : ℝ} (ht : 0 < t) : 0 < depthProfile t := by
  have h0 := Real.smoothTransition.nonneg (4 * t - 1)
  have h1 := Real.smoothTransition.le_one (4 * t - 1)
  have : depthProfile t = (1 - Real.smoothTransition (4 * t - 1)) * t +
      Real.smoothTransition (4 * t - 1) * (1 / 2) := by
    rw [depthProfile]
    ring
  rw [this]
  rcases h1.lt_or_eq with h1 | h1
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ht) (by positivity)
  · rw [h1]
    norm_num

/-- The cut-off profile vanishes at `0`. -/
theorem depthProfile_zero : depthProfile 0 = 0 := depthProfile_eq_self_of_le (by norm_num)

/-- The cut-off profile is smooth. -/
theorem contDiff_depthProfile : ContDiff ℝ ∞ depthProfile := by
  unfold depthProfile
  fun_prop (disch := exact Real.smoothTransition.contDiff)

variable (c : SmoothCollar n ∞ M)

open Classical in
/-- The **global depth** of a smooth collar `c`: `depthProfile t` at the point `c (y, t)`
of the image of the collar and `1 / 2` outside it. -/
def globalDepth (x : M) : ℝ :=
  if h : x ∈ c.opensRange then depthProfile (c.depth ⟨x, h⟩) else 1 / 2

/-- On the image of the collar, the global depth is the cut-off depth. -/
theorem globalDepth_eq_depthProfile_of_mem {x : M} (h : x ∈ c.opensRange) :
    c.globalDepth x = depthProfile (c.depth ⟨x, h⟩) :=
  by simp [globalDepth, h]

/-- Outside the image of the collar, the global depth is `1 / 2`. -/
theorem globalDepth_eq_half_of_notMem {x : M} (h : x ∉ c.opensRange) : c.globalDepth x = 1 / 2 :=
  by simp [globalDepth, h]

/-- The global depth of `c (y, t)` is `depthProfile t`. -/
theorem globalDepth_apply (p : ↥B × normalIioOpens 1) :
    c.globalDepth (c p) = depthProfile ((p.2 : EuclideanHalfSpace 1).val 0) := by
  rw [c.globalDepth_eq_depthProfile_of_mem (c.apply_mem_opensRange p), depth_apply]

/-- **The global depth is the depth near the boundary**: the global depth of `c (y, t)`
is `t` for `t ≤ 1 / 4`. -/
theorem globalDepth_apply_of_le (p : ↥B × normalIioOpens 1)
    (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 4) :
    c.globalDepth (c p) = (p.2 : EuclideanHalfSpace 1).val 0 := by
  rw [globalDepth_apply, depthProfile_eq_self_of_le hp]

/-- Outside the part of the collar of depth less than `1 / 2`, the global depth is `1 / 2`. -/
theorem globalDepth_eq_half {x : M}
    (hx : x ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2}) : c.globalDepth x = 1 / 2 := by
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    rw [globalDepth_apply, depthProfile_eq_half_of_ge (not_lt.1 fun hp ↦ hx ⟨p, hp, rfl⟩)]
  · exact c.globalDepth_eq_half_of_notMem h

/-- The global depth vanishes exactly on the boundary. -/
theorem globalDepth_eq_zero_iff {x : M} : c.globalDepth x = 0 ↔ x ∈ B := by
  by_cases h : x ∈ c.opensRange
  · rw [c.globalDepth_eq_depthProfile_of_mem h, ← c.depth_eq_zero_iff ⟨x, h⟩]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, depthProfile_zero]⟩
    by_contra hne
    exact (depthProfile_pos ((c.depth_nonneg _).lt_of_ne' hne)).ne' h0
  · rw [c.globalDepth_eq_half_of_notMem h]
    exact ⟨fun h0 ↦ by norm_num at h0,
      fun hB ↦ absurd (c.mem_opensRange.2 ⟨_, c.apply_zero ⟨x, hB⟩⟩) h⟩

/-- The global depth is nonnegative. -/
theorem globalDepth_nonneg (x : M) : 0 ≤ c.globalDepth x := by
  by_cases h : x ∈ c.opensRange
  · rw [c.globalDepth_eq_depthProfile_of_mem h]
    rcases (c.depth_nonneg ⟨x, h⟩).lt_or_eq with hp | hp
    · exact (depthProfile_pos hp).le
    · rw [← hp, depthProfile_zero]
  · rw [c.globalDepth_eq_half_of_notMem h]
    norm_num

/-- The global depth is positive exactly off the boundary. -/
theorem globalDepth_pos_iff {x : M} : 0 < c.globalDepth x ↔ x ∉ B := by
  rw [← c.globalDepth_eq_zero_iff, (c.globalDepth_nonneg x).lt_iff_ne', ne_eq]

section Smooth

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- The part of the collar of depth at most `1 / 2` is closed, since the boundary is compact. -/
theorem isClosed_image_depth_le :
    IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2}) := by
  have h := c.isCollar.isCompact_image_le (t := 1 / 2) (by norm_num)
  -- The collar `c.isCollar` reads the depth in `Ico 0 1`; translate the depth condition.
  have heq : {p : ↥B × normalIioOpens 1 | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2} =
      Prod.map id (homeomorphNormalIioOpens 1).symm '' {p | (p.2 : ℝ) ≤ 1 / 2} := by
    ext p
    refine ⟨fun hp ↦ ⟨(p.1, homeomorphNormalIioOpens 1 p.2), by simpa using hp, by simp⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    simpa using hq
  rw [heq, ← image_comp]
  exact h.isClosed

/-- **The global depth is smooth.** -/
theorem contMDiff_globalDepth : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ c.globalDepth := by
  intro x
  by_cases hx : x ∈ c.opensRange
  · have h : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ fun y : c.opensRange ↦ depthProfile (c.depth y) :=
      contDiff_depthProfile.contMDiff.comp c.contMDiff_depth
    have h' : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun y : c.opensRange ↦ c.globalDepth y) ⟨x, hx⟩ :=
      (h _).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ c.globalDepth_eq_depthProfile_of_mem y.property)
    exact contMDiffAt_subtype_iff.1 h'
  · have hK := c.isClosed_image_depth_le
    have hxK : x ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2} :=
      fun ⟨p, _, hp⟩ ↦ hx (c.mem_opensRange.2 ⟨p, hp⟩)
    refine (contMDiffAt_const (c := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact c.globalDepth_eq_half fun ⟨p, hp, hpy⟩ ↦ hy ⟨p, (show _ < _ from hp).le, hpy⟩

/-- **The global depth is a global boundary defining function.** Along the collar line
`t ↦ c (y, t)` through a boundary point `y` the global depth is the normal coordinate `t`
of the half-line near `0`, so its differential at `y` does not vanish. -/
theorem isBoundaryDefiningFunctionOn_globalDepth :
    IsBoundaryDefiningFunctionOn n c.globalDepth univ where
  isOpen := isOpen_univ
  contMDiffOn := c.contMDiff_globalDepth.contMDiffOn
  pos _ _ hx := c.globalDepth_pos_iff.2 fun hB ↦
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1))).ne_of_mem hx hB rfl
  eq_zero _ _ hx := c.globalDepth_eq_zero_iff.2 hx
  mvfderiv_ne_zero x _ hx := by
    let y : ↥((𝓡∂ (n + 1)).boundary M) := ⟨x, hx⟩
    let t₀ : normalIioOpens 1 := normalIioOpensZero one_pos
    let γ : normalIioOpens 1 → M := fun t ↦ c (y, t)
    have hγ : ContMDiff (𝓡∂ 1) (𝓡∂ (n + 1)) ∞ γ :=
      c.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hγ₀ : γ t₀ = x := c.apply_zero y
    -- Along `γ`, the global depth is the normal coordinate of the half-line near `t₀`.
    let V : Set (normalIioOpens 1) := (chartAt (EuclideanHalfSpace 1) t₀).source ∩
      {t | (t : EuclideanHalfSpace 1).val 0 < 1 / 4}
    have hV : IsOpen V := (chartAt (EuclideanHalfSpace 1) t₀).open_source.inter
      (isOpen_lt ((contMDiff_val_zero (k := 0)).continuous.comp continuous_subtypeVal)
        continuous_const)
    have hnormal := (isBoundaryDefiningFunctionOn_normal (n := 0)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 1) (n := ∞) t₀)).mono hV inter_subset_left
    have hcomp : IsBoundaryDefiningFunctionOn 0 (c.globalDepth ∘ γ) V :=
      hnormal.congr fun t ht ↦ (c.globalDepth_apply_of_le (y, t) ht.2.le).symm
    have ht₀V : t₀ ∈ V := ⟨mem_chart_source _ t₀, by simp [t₀]⟩
    have ht₀ : t₀ ∈ (𝓡∂ 1).boundary (normalIioOpens 1) :=
      (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ t₀)).2
        (by simp [t₀, TopologicalSpace.Opens.chartAt_eq])
    have h := hcomp.mvfderiv_ne_zero_of_comp (q := ⟨t₀, ht₀⟩) ht₀V
      ((hγ t₀).mdifferentiableAt (by simp))
      ((c.contMDiff_globalDepth _).mdifferentiableAt (by simp))
    rwa [hγ₀] at h

end Smooth

end SmoothCollar

end TauCeti
