/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The depth of a smooth collar and its global cut-off

Let `c : ∂M × [0, 1) → M` be a smooth collar (`TauCeti.SmoothCollar`), with depth
`TauCeti.SmoothCollar.depth` on its image, sending `c (y, t)` to `t`.

The depth is only defined on the image of the collar. Cutting it off gives a global
function `TauCeti.SmoothCollar.globalDepth : M → ℝ`, the global depth: it equals the depth on the
part of the collar of depth at most `1 / 4`, it is the constant `1 / 2` outside the part of the
collar of depth less than `1 / 2`, and in between it is `TauCeti.SmoothCollar.depthProfile`
applied to the depth, a smooth function of the depth that is positive away from depth `0`.
A sufficient condition for the global depth of a `C^k` collar to be `C^k`, for `k ≤ ∞`, is that the
part of the collar of depth at most `1 / 2` be closed; for the depth cut-off it suffices that the
part of depth at most `3 / 8` be closed. Both conditions hold when the boundary is compact and `M`
is Hausdorff (`TauCeti.SmoothCollar.isClosed_image_depth_le`). On a Hausdorff σ-compact manifold
every collar can be shrunk to one for which they hold
(`TauCeti.SmoothCollar.exists_shrinkBy_isClosed_image_depth_le`). The global depth vanishes
exactly on the boundary, and for a smooth collar whose part of depth at most `1 / 2` is closed it
is a global boundary defining function
(`TauCeti.SmoothCollar.isBoundaryDefiningFunctionOn_globalDepth_of_isClosed`).

Neat embeddings of a compact collared manifold use the global depth as their last coordinate.

## Main definitions

* `TauCeti.SmoothCollar.depthProfile`: the smooth cut-off profile `ℝ → ℝ`, the identity on
  `(-∞, 1 / 4]` and constant `1 / 2` on `[1 / 2, ∞)`; it maps `[0, ∞)` into `[0, 1 / 2]`.
* `TauCeti.SmoothCollar.globalDepth`: the global depth, a function on `M`.
* `TauCeti.SmoothCollar.depthCutoff`: a cut-off `M → [0, 1]` built from the global depth. It is
  `1` on the part of the collar of depth at most `1 / 8` and `0` outside the part of depth less
  than `3 / 8`.

## Main results

* `TauCeti.SmoothCollar.globalDepth_apply_of_le`: the global depth of `c (y, t)` is `t` for
  `t ≤ 1 / 4`.
* `TauCeti.SmoothCollar.contMDiff_globalDepth_of_isClosed`: for `k ≤ ∞`, the global depth of a
  `C^k` collar is `C^k` if the part of the collar of depth at most `1 / 2` is closed.
* `TauCeti.SmoothCollar.contMDiff_depthCutoff_of_isClosed`: for `k ≤ ∞`, the cut-off of a `C^k`
  collar is `C^k` if the part of the collar of depth at most `3 / 8` is closed.
  `TauCeti.SmoothCollar.contMDiff_globalDepth` and `TauCeti.SmoothCollar.contMDiff_depthCutoff`
  are the versions for a compact boundary of a Hausdorff manifold.
* `TauCeti.SmoothCollar.isBoundaryDefiningFunctionOn_globalDepth_of_isClosed`: if the part of the
  collar of depth at most `1 / 2` is closed, the global depth of a smooth collar is a global
  boundary defining function; `TauCeti.SmoothCollar.isBoundaryDefiningFunctionOn_globalDepth` is
  the compact version.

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

/-! ### The global depth -/

/-- The cut-off profile of the global depth: `t ↦ t + σ(4 t - 1) (1 / 2 - t)` for the smooth
transition function `σ`. It is the identity on `(-∞, 1 / 4]`, constant `1 / 2` on `[1 / 2, ∞)`,
and a convex combination of `t` and `1 / 2` in between. -/
def depthProfile (t : ℝ) : ℝ :=
  t + Real.smoothTransition (4 * t - 1) * (1 / 2 - t)

/-- The defining formula of the cut-off profile. -/
theorem depthProfile_def (t : ℝ) :
    depthProfile t = t + Real.smoothTransition (4 * t - 1) * (1 / 2 - t) :=
  (rfl)

/-- The cut-off profile is the identity on `(-∞, 1 / 4]`. -/
theorem depthProfile_eq_self_of_le {t : ℝ} (ht : t ≤ 1 / 4) : depthProfile t = t := by
  have h : 4 * t - 1 ≤ 0 := by linarith
  simp [depthProfile, Real.smoothTransition.zero_of_nonpos h]

/-- The cut-off profile is constant `1 / 2` on `[1 / 2, ∞)`. -/
theorem depthProfile_eq_half_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : depthProfile t = 1 / 2 := by
  rw [depthProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The cut-off profile is positive on `(0, ∞)`: there it is a convex combination of `t` and
`1 / 2`. -/
theorem depthProfile_pos {t : ℝ} (ht : 0 < t) : 0 < depthProfile t := by
  simpa only [depthProfile, mem_Ioi, smul_eq_mul] using (convex_Ioi (0 : ℝ)).add_smul_sub_mem ht
    (show (0 : ℝ) < 1 / 2 by norm_num)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off profile is at most `1 / 2`. -/
theorem depthProfile_le_half (t : ℝ) : depthProfile t ≤ 1 / 2 := by
  rcases le_or_gt (1 / 2) t with ht | ht
  · exact (depthProfile_eq_half_of_ge ht).le
  · simpa only [depthProfile, mem_Iic, smul_eq_mul] using (convex_Iic (1 / 2 : ℝ)).add_smul_sub_mem
      (mem_Iic.2 ht.le) (mem_Iic.2 le_rfl)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off profile stays above any `a ≤ 1 / 2` from `a` on. -/
theorem le_depthProfile {a t : ℝ} (ha : a ≤ 1 / 2) (ht : a ≤ t) : a ≤ depthProfile t := by
  simpa only [depthProfile, mem_Ici, smul_eq_mul] using (convex_Ici a).add_smul_sub_mem
    (mem_Ici.2 ht) (mem_Ici.2 ha) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off profile vanishes at `0`. -/
@[simp]
theorem depthProfile_zero : depthProfile 0 = 0 := depthProfile_eq_self_of_le (by norm_num)

/-- The cut-off profile is smooth. -/
theorem contDiff_depthProfile : ContDiff ℝ ∞ depthProfile := by
  unfold depthProfile
  fun_prop (disch := exact Real.smoothTransition.contDiff)

variable (c : SmoothCollar n k M)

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
@[simp]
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
@[simp]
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

/-- The global depth is at most `1 / 2`. -/
theorem globalDepth_le_half (x : M) : c.globalDepth x ≤ 1 / 2 := by
  by_cases h : x ∈ c.opensRange
  · exact c.globalDepth_eq_depthProfile_of_mem h ▸ depthProfile_le_half _
  · exact (c.globalDepth_eq_half_of_notMem h).le

/-- The global depth is positive exactly off the boundary. -/
@[simp]
theorem globalDepth_pos_iff {x : M} : 0 < c.globalDepth x ↔ x ∉ B := by
  rw [← c.globalDepth_eq_zero_iff, (c.globalDepth_nonneg x).lt_iff_ne', ne_eq]

/-- The **depth cut-off** of a smooth collar `c`, a function `M → [0, 1]`. It is `1` at the points
`c (y, t)` with `t ≤ 1 / 8` (`TauCeti.SmoothCollar.depthCutoff_apply_eq_one`) and `0` outside the
part of the collar of depth less than `3 / 8` (`TauCeti.SmoothCollar.depthCutoff_eq_zero`). -/
def depthCutoff (x : M) : unitInterval :=
  collaredSmoothTransitionUnit (1 - 2 * c.globalDepth x)

theorem depthCutoff_def (x : M) :
    c.depthCutoff x = collaredSmoothTransitionUnit (1 - 2 * c.globalDepth x) :=
  (rfl)

/-- The depth cut-off is `1` on the part of the collar of depth at most `1 / 8`. -/
theorem depthCutoff_apply_eq_one {p : ↥B × normalIioOpens 1}
    (hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 8) : c.depthCutoff (c p) = 1 := by
  rw [depthCutoff_def, c.globalDepth_apply_of_le p (by linarith)]
  exact collaredSmoothTransitionUnit_eq_one_of_ge (by linarith)

/-- The depth cut-off vanishes outside the part of the collar of depth less than `3 / 8`. -/
@[simp]
theorem depthCutoff_eq_zero {x : M}
    (hx : x ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < 3 / 8}) : c.depthCutoff x = 0 := by
  rw [depthCutoff_def]
  refine collaredSmoothTransitionUnit_eq_zero_of_le ?_
  suffices 3 / 8 ≤ c.globalDepth x by linarith
  by_cases h : x ∈ c.opensRange
  · obtain ⟨p, rfl⟩ := c.mem_opensRange.1 h
    rw [globalDepth_apply]
    exact le_depthProfile (by norm_num) (not_lt.1 fun hp ↦ hx ⟨p, hp, rfl⟩)
  · rw [c.globalDepth_eq_half_of_notMem h]
    norm_num

section Smooth

/-- **The global depth of a `C^k` collar is `C^k`**, for `k ≤ ∞`, if the part of the collar of
depth at most `1 / 2` is closed in `M`. -/
theorem contMDiff_globalDepth_of_isClosed
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2})) (hk : k ≤ ∞) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.globalDepth :=
  ContMDiff.of_comp_subtypeVal_of_eqOn_compl (U := c.opensRange) hc
    (image_subset_iff.2 fun p _ ↦ c.apply_mem_opensRange p)
    (fun y ↦ ((contDiff_depthProfile.of_le hk).contMDiff.comp c.contMDiff_depth y)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ c.globalDepth_eq_depthProfile_of_mem y.property))
    fun _ hx ↦ c.globalDepth_eq_half fun ⟨p, hp, hpx⟩ ↦ hx ⟨p, le_of_lt (α := ℝ) hp, hpx⟩

/-- **The global depth of a smooth collar is a global boundary defining function**, if the part of
the collar of depth at most `1 / 2` is closed in `M`: it is smooth, vanishes exactly on the
boundary, and its differential does not vanish at any boundary point. -/
theorem isBoundaryDefiningFunctionOn_globalDepth_of_isClosed (c : SmoothCollar n ∞ M)
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2})) :
    IsBoundaryDefiningFunctionOn n c.globalDepth univ where
  isOpen := isOpen_univ
  contMDiffOn := (c.contMDiff_globalDepth_of_isClosed hc le_rfl).contMDiffOn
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
      hnormal.congr fun t ht ↦ by
        simpa [γ, TopologicalSpace.Opens.chartAt_eq] using
          (c.globalDepth_apply_of_le (y, t) ht.2.le).symm
    have ht₀V : t₀ ∈ V := ⟨mem_chart_source _ t₀, by simp [t₀]⟩
    have ht₀ : t₀ ∈ (𝓡∂ 1).boundary (normalIioOpens 1) :=
      (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ t₀)).2
        (by simp [t₀, TopologicalSpace.Opens.chartAt_eq])
    have h := hcomp.mvfderiv_ne_zero_of_comp (q := ⟨t₀, ht₀⟩) ht₀V
      ((hγ t₀).mdifferentiableAt (by simp))
      ((c.contMDiff_globalDepth_of_isClosed hc le_rfl _).mdifferentiableAt (by simp))
    rwa [hγ₀] at h

/-- **The depth cut-off of a `C^k` collar is `C^k`**, for `k ≤ ∞`, if the part of the collar of
depth at most `3 / 8` is closed in `M`. -/
theorem contMDiff_depthCutoff_of_isClosed
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 8})) (hk : k ≤ ∞) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ 1) k c.depthCutoff :=
  ContMDiff.of_comp_subtypeVal_of_eqOn_compl (U := c.opensRange) hc
    (image_subset_iff.2 fun p _ ↦ c.apply_mem_opensRange p)
    (fun y ↦ ((contMDiff_collaredSmoothTransitionUnit hk).comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_depthProfile) :
        ContDiff ℝ ∞ fun t : ℝ ↦ 1 - 2 * depthProfile t).of_le hk).contMDiff
      |>.comp c.contMDiff_depth) y
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [Function.comp_apply, depthCutoff_def,
          c.globalDepth_eq_depthProfile_of_mem y.property]))
    fun _ hx ↦ c.depthCutoff_eq_zero fun ⟨p, hp, hpx⟩ ↦ hx ⟨p, le_of_lt (α := ℝ) hp, hpx⟩

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- **The global depth of a `C^k` collar is `C^k`**, for `k ≤ ∞`, when the boundary is compact
and `M` is Hausdorff. -/
theorem contMDiff_globalDepth (hk : k ≤ ∞) : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) k c.globalDepth :=
  c.contMDiff_globalDepth_of_isClosed (c.isClosed_image_depth_le (by norm_num)) hk

/-- **The global depth of a smooth collar is a global boundary defining function**, when the
boundary is compact and `M` is Hausdorff: it is smooth, vanishes exactly on the boundary, and its
differential does not vanish at any boundary point. -/
theorem isBoundaryDefiningFunctionOn_globalDepth (c : SmoothCollar n ∞ M) :
    IsBoundaryDefiningFunctionOn n c.globalDepth univ :=
  c.isBoundaryDefiningFunctionOn_globalDepth_of_isClosed (c.isClosed_image_depth_le (by norm_num))

/-- **The depth cut-off of a `C^k` collar is `C^k`**, for `k ≤ ∞`, when the boundary is compact
and `M` is Hausdorff. -/
theorem contMDiff_depthCutoff (hk : k ≤ ∞) : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ 1) k c.depthCutoff :=
  c.contMDiff_depthCutoff_of_isClosed (c.isClosed_image_depth_le (by norm_num)) hk

end Smooth

end SmoothCollar

end TauCeti
