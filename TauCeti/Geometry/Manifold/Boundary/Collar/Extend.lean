/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Boundary.Collar.GlobalDepth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.Homeomorph.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps prescribed on a collar

Let `c : N × [0, 1) → M` be a collar of a compact space `N` in a Hausdorff space `M`. A map which
is prescribed on the collar, and given by a global map at depth at least `1 / 2`, is defined on `M`.

* For self-maps, or homotopies, of the collar which are the identity from some depth on this is
  `TauCeti.IsCollar.exists_continuousMap_extend_id`. As an application, `M` has a homotopy which
  fixes `N` and pushes the collar of depth at most `1 / 4` into `N`
  (`TauCeti.IsCollar.exists_homotopy_push`).
* For smooth maps on a manifold with boundary it is `TauCeti.SmoothCollar.contMDiff_extend`. As an
  application, there is a smooth function `α ≥ 0` with regular value `1` which vanishes near the
  boundary and is greater than `1` at depth more than `1 / 4`
  (`TauCeti.SmoothCollar.exists_contMDiff_isRegularValue_one`).

`TauCeti.SmoothCollar.isRegularPoint_of_comp_line` is a criterion for regular points: it is enough
to look at the function along one collar line.
-/

public section

open Function Set Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace IsCollar

variable {M N Z : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z]
  {f : N → M} {c : N × Ico (0 : ℝ) 1 → M}

/-- **Extend a family of self-maps of a collar by the identity.** The family `G` of self-maps of
`N × [0, 1)` has to be the identity at depth more than `r`, for some `r < 1`. -/
theorem exists_continuousMap_extend_id [CompactSpace N] [T2Space M] (hc : IsCollar f c) {r : ℝ}
    (hr : r < 1) (G : C(Z × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1))
    (hG : ∀ z p, r < (p.2 : ℝ) → G (z, p) = p) :
    ∃ Φ : C(Z × M, M), (∀ z p, Φ (z, c p) = c (G (z, p))) ∧ ∀ z, ∀ x ∉ range c, Φ (z, x) = x := by
  have hK := (hc.isCompact_image_le hr).isClosed
  have hV : (range c)ᶜ ⊆ (c '' {p | (p.2 : ℝ) ≤ r})ᶜ :=
    compl_subset_compl.2 (image_subset_range _ _)
  obtain ⟨Φ, h₁, h₂⟩ := hc.isOpenEmbedding.exists_continuousMap_extend_id hK.isOpen_compl hV G
    fun z p hp ↦ hG z p (not_le.1 fun h ↦ hp ⟨p, h, rfl⟩)
  exact ⟨Φ, h₁, fun z x hx ↦ h₂ z x (hV hx)⟩

/-- **Push a collar into the boundary.** There is a homotopy of maps `M → M`, constant on `N`,
which starts at the identity and ends at a map sending the collar of depth at most `1 / 4` to `N`,
along the collar lines. -/
theorem exists_homotopy_push [CompactSpace N] [T2Space M] (hc : IsCollar f c) :
    ∃ R : C(unitInterval × M, M), (∀ x, R (0, x) = x) ∧ (∀ u y, R (u, f y) = f y) ∧
      ∀ y (t : Ico (0 : ℝ) 1), (t : ℝ) ≤ 1 / 4 → R (1, c (y, t)) = f y := by
  -- the depth `t` is moved at time `u` to `t - u * min t (max 0 (1 / 2 - t))`
  let m (t : ℝ) : ℝ := min t (max 0 (1 / 2 - t))
  have hm (u : unitInterval) (t : Ico (0 : ℝ) 1) : (t : ℝ) - u * m t ∈ Ico (0 : ℝ) 1 := by
    have h₀ : 0 ≤ m t := le_min t.property.1 (le_max_left _ _)
    have h₁ : m t ≤ t := min_le_left _ _
    exact ⟨by nlinarith [u.property.2], by nlinarith [u.property.1, t.property.2]⟩
  have hmc : Continuous fun p : unitInterval × (N × Ico (0 : ℝ) 1) ↦
      (p.2.2 : ℝ) - p.1 * m p.2.2 := by fun_prop
  obtain ⟨R, hR, hR'⟩ := hc.exists_continuousMap_extend_id (r := 1 / 2) (by norm_num)
    ⟨fun p : unitInterval × (N × Ico (0 : ℝ) 1) ↦ (p.2.1, ⟨_, hm p.1 p.2.2⟩),
      (by fun_prop : Continuous fun p : unitInterval × (N × Ico (0 : ℝ) 1) ↦ p.2.1).prodMk
        (hmc.subtype_mk _)⟩ fun u p hp ↦ Prod.ext rfl <| Subtype.ext <| by
      have : m p.2 = 0 := by
        simp only [m]
        rw [max_eq_left (by linarith), min_eq_right p.2.property.1]
      simp [this]
  refine ⟨R, fun x ↦ ?_, fun u y ↦ ?_, fun y t ht ↦ ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      exact (hR 0 p).trans (congrArg c (Prod.ext rfl (Subtype.ext (by simp))))
    · exact hR' 0 x hx
  · rw [← hc.apply_zero, hR]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [m])))
  · rw [hR, ← hc.apply_zero]
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    have : m t = t := min_eq_left ((by linarith : (t : ℝ) ≤ 1 / 2 - t).trans (le_max_right _ _))
    simp [this]

end IsCollar

namespace SmoothCollar

open _root_.TauCeti.EuclideanHalfSpace

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

/-- The depth function of the parameter space of a collar is continuous. -/
theorem continuous_val_zero_normalIioOpens {ε : ℝ} :
    Continuous fun t : normalIioOpens ε ↦ (t : EuclideanHalfSpace 1).val 0 :=
  (contMDiff_val_zero (k := 0)).continuous.comp continuous_subtypeVal

/-- **Prescribe a map on a collar.** The map which is `ψ` on the collar `C`, and `g` elsewhere, is
smooth if `ψ` agrees with `g` at depth at least `1 / 2`. -/
theorem contMDiff_extend [T2Space W] [CompactSpace ↥((𝓡∂ (n + 1)).boundary W)] {k : WithTop ℕ∞}
    (C : SmoothCollar n k W)
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {ψ : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1 → Y}
    (hψ : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) J k ψ) {g : W → Y} (hg : ContMDiff (𝓡∂ (n + 1)) J k g)
    (h : ∀ p, 1 / 2 ≤ (p.2 : EuclideanHalfSpace 1).val 0 → ψ p = g (C p)) :
    ContMDiff (𝓡∂ (n + 1)) J k (extend C ψ g) := by
  intro w
  by_cases hw : w ∈ range C
  · obtain ⟨p, rfl⟩ := hw
    rw [← (C.isLocalDiffeomorph p).contMDiffAt_comp_iff le_rfl, extend_comp C.injective]
    exact hψ p
  · refine (hg w).congr_of_eventuallyEq ?_
    have hK := C.isClosed_image_depth_le (t := 1 / 2) (by norm_num)
    filter_upwards [hK.isOpen_compl.mem_nhds fun h ↦ hw (image_subset_range _ _ h)] with x hx
    by_cases hx' : x ∈ range C
    · obtain ⟨p, rfl⟩ := hx'
      rw [C.injective.extend_apply, h p (not_le.1 fun h ↦ hx ⟨p, h, rfl⟩).le]
    · rw [extend_apply' _ _ _ hx']

/-- **Regular points on a collar line.** A function which on a collar line, near a depth, is a
function `φ` of the depth with nonzero derivative, is regular at the point of that depth. -/
theorem isRegularPoint_of_comp_line {k : WithTop ℕ∞} (hk : k ≠ 0) (C : SmoothCollar n k W)
    {f : W → ℝ} {p : ↥((𝓡∂ (n + 1)).boundary W) × normalIioOpens 1}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) f (C p)) {φ : ℝ → ℝ} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' ((p.2 : EuclideanHalfSpace 1).val 0)) (hφ' : φ' ≠ 0)
    (h : ∀ᶠ q in 𝓝 p.2, f (C (p.1, q)) = φ ((q : EuclideanHalfSpace 1).val 0)) :
    IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) f (C p) := by
  obtain ⟨z, q⟩ := p
  have hγ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (n + 1)) (fun q ↦ C (z, q)) q :=
    ((C.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) q).mdifferentiableAt hk
  refine IsRegularPoint.of_comp (K := 𝓡∂ 1) (g := fun q ↦ C (z, q)) ?_ hf hγ
  have hv : IsRegularPoint (𝓡∂ 1) 𝓘(ℝ)
      (fun q : normalIioOpens 1 ↦ (q : EuclideanHalfSpace 1).val 0) q := by
    rw [isRegularPoint_iff_surjective_mvfderiv]
    -- the tangent space of the half-line is the model space `ℝ¹` by definition
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).trans (Module.finrank_self ℝ).symm)).1
      (mvfderiv_val_zero_normalIioOpens_injective q)
  have hr : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) φ ((q : EuclideanHalfSpace 1).val 0) := by
    rw [isRegularPoint_iff_surjective_fderiv, hφ.hasFDerivAt.fderiv]
    exact fun y ↦ ⟨y / φ', by simp [hφ']⟩
  exact (IsRegularPoint.comp (g := fun q : normalIioOpens 1 ↦ (q : EuclideanHalfSpace 1).val 0)
    hr hv).congr_of_eventuallyEq h

/-- The function of the depth used in `exists_contMDiff_isRegularValue_one`: it is `0` up to depth
`1 / 16`, and `8 s` from depth `3 / 32` on. -/
private noncomputable def detector (s : ℝ) : ℝ := 8 * s * Real.smoothTransition (32 * s - 2)

private theorem contDiff_detector : ContDiff ℝ ∞ detector := by
  unfold detector
  fun_prop (disch := exact Real.smoothTransition.contDiff)

private theorem detector_of_ge {s : ℝ} (hs : 3 / 32 ≤ s) : detector s = 8 * s := by
  rw [detector, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem detector_of_le {s : ℝ} (hs : s ≤ 1 / 16) : detector s = 0 := by
  rw [detector, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem detector_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ detector s :=
  mul_nonneg (mul_nonneg (by norm_num) hs) (Real.smoothTransition.nonneg _)

private theorem detector_le {s : ℝ} (hs : 0 ≤ s) : detector s ≤ 8 * s :=
  mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)

/-- **A function which detects a collar.** On a manifold with a smooth collar `C` there is a smooth
function `α ≥ 0` which vanishes near the boundary, has the regular value `1`, and is at most `1`
only at points of the collar of depth at most `1 / 4`. For `1 ≤ c < 2` its level `c` consists of the
points of the collar of depth `c / 8`. -/
theorem exists_contMDiff_isRegularValue_one [T2Space W]
    [CompactSpace ↥((𝓡∂ (n + 1)).boundary W)] (C : SmoothCollar n ∞ W) :
    ∃ α : W → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ α ∧ (∀ x, 0 ≤ α x) ∧
      IsRegularValue (𝓡∂ (n + 1)) 𝓘(ℝ) α 1 ∧ (∀ x ∈ (𝓡∂ (n + 1)).boundary W, α =ᶠ[𝓝 x] 0) ∧
      (∀ x, α x ≤ 1 → ∃ p, C p = x ∧ (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 4) ∧
      ∀ c ∈ Ico (1 : ℝ) 2, ∀ x, α x = c ↔
        ∃ p, C p = x ∧ (p.2 : EuclideanHalfSpace 1).val 0 = c / 8 := by
  have hα := contDiff_detector.contMDiff.comp (C.contMDiff_globalDepth le_rfl)
  have hle {c : ℝ} (hc : c ∈ Ico (1 : ℝ) 2) (x : W) (hx : detector (C.globalDepth x) ≤ c) :
      ∃ p, C p = x ∧ (p.2 : EuclideanHalfSpace 1).val 0 = C.globalDepth x ∧
        C.globalDepth x ≤ c / 8 := by
    have hc2 := hc.2
    have hd : C.globalDepth x ≤ c / 8 := by
      by_contra! h
      rw [detector_of_ge (by linarith [hc.1])] at hx
      linarith
    by_cases hxC : x ∈ range C
    · obtain ⟨p, rfl⟩ := hxC
      have hp : (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 4 := by
        by_contra! h
        have := le_depthProfile (a := 1 / 4) (by norm_num) h.le
        rw [C.globalDepth_apply] at hd
        linarith
      exact ⟨p, rfl, (C.globalDepth_apply_of_le p hp).symm, hd⟩
    · rw [C.globalDepth_eq_half_of_notMem (mt C.mem_opensRange.1 hxC)] at hd
      linarith
  have hlt (x : W) (hx : 1 ≤ detector (C.globalDepth x)) : 3 / 32 < C.globalDepth x := by
    by_contra! h
    linarith [detector_le (C.globalDepth_nonneg x)]
  refine ⟨_, hα, fun x ↦ detector_nonneg (C.globalDepth_nonneg x),
    isRegularValue_iff.2 fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun c hc x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨p, rfl, hp, hd⟩ := hle ⟨le_rfl, one_lt_two⟩ x (le_of_eq hx)
    have hd' := hlt _ (ge_of_eq hx)
    refine C.isRegularPoint_of_comp_line (by simp) ((hα _).mdifferentiableAt (by simp))
      (φ := fun t ↦ 8 * t) (φ' := 8)
      (by simpa using (hasDerivAt_id ((p.2 : EuclideanHalfSpace 1).val 0)).const_mul (8 : ℝ))
      (by norm_num) ?_
    filter_upwards [continuous_val_zero_normalIioOpens.continuousAt.eventually
      (Ioo_mem_nhds (hp ▸ hd') (by linarith : (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 4))]
      with q hq
    rw [comp_apply, C.globalDepth_apply_of_le _ hq.2.le]
    exact detector_of_ge hq.1.le
  · have h := (C.contMDiff_globalDepth le_rfl).continuous.continuousAt (x := x)
    rw [ContinuousAt, C.globalDepth_eq_zero_iff.2 hx] at h
    filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with y hy
    exact detector_of_le (le_of_lt hy)
  · obtain ⟨p, hpx, hp, hd⟩ := hle ⟨le_rfl, one_lt_two⟩ x hx
    exact ⟨p, hpx, by linarith⟩
  · obtain ⟨p, hpx, hp, -⟩ := hle hc _ (le_of_eq hx)
    have h := detector_of_ge (hlt _ (hc.1.trans_eq hx.symm)).le
    exact ⟨p, hpx, by linarith [h.symm.trans hx]⟩
  · rintro ⟨p, rfl, hp⟩
    rw [comp_apply, C.globalDepth_apply_of_le _ (by linarith [hc.2]), hp,
      detector_of_ge (by linarith [hc.1])]
    ring

/-- The boundary pushed to a fixed depth in a collar, followed by a map which is a local
diffeomorphism there, is smooth with injective differential. -/
theorem contMDiff_comp_slice (C : SmoothCollar n ∞ W)
    (q : normalIioOpens 1) {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    {j : W → Q} (hj : ∀ z, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) J ∞ j (C (z, q))) :
    ContMDiff (𝓡 n) J ∞ (fun z ↦ j (C (z, q))) ∧
      ∀ z, Injective (mfderiv (𝓡 n) J (fun z ↦ j (C (z, q))) z) := by
  have hC (z) : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) J ∞ (j ∘ C) (z, q) :=
    (C.isLocalDiffeomorph _).comp (hg := hj z)
  have hσ : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞
      fun z : ↥((𝓡∂ (n + 1)).boundary W) ↦ (z, q) := contMDiff_id.prodMk contMDiff_const
  refine ⟨fun z ↦ ContMDiffAt.comp (g := j ∘ C) z (hC z).contMDiffAt (hσ z), fun z ↦ ?_⟩
  rw [show (fun z ↦ j (C (z, q))) = (j ∘ C) ∘ fun z ↦ (z, q) from rfl,
    mfderiv_comp z ((hC z).contMDiffAt.mdifferentiableAt (by simp))
      (hσ.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
  refine ((hC z).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
  refine .of_comp (f := mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) Prod.fst (z, q)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp z
    (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp)) (hσ.mdifferentiableAt (by simp))]
  exact (mfderiv_id (I := 𝓡 n) (x := z)) ▸ injective_id

/-- The boundary pushed to a fixed depth in a collar, lifted along a local diffeomorphism `e`, is
smooth with injective differential. For instance `e` is the inclusion of the interior. -/
theorem contMDiff_lift_slice (C : SmoothCollar n ∞ W)
    (q : normalIioOpens 1) {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    {e : Q → W} (he : IsLocalDiffeomorph J (𝓡∂ (n + 1)) ∞ e)
    {κ : ↥((𝓡∂ (n + 1)).boundary W) → Q} (hκ : Continuous κ) (h : ∀ z, e (κ z) = C (z, q)) :
    ContMDiff (𝓡 n) J ∞ κ ∧ ∀ z, Injective (mfderiv (𝓡 n) J κ z) := by
  have h' : e ∘ κ = fun z ↦ C (z, q) := funext h
  have hC := C.contMDiff_comp_slice q (J := 𝓡∂ (n + 1)) (j := id) fun z ↦
    (Diffeomorph.refl (𝓡∂ (n + 1)) W ∞).isLocalDiffeomorph _
  have hs : ContMDiff (𝓡 n) J ∞ κ := fun z ↦
    ((he (κ z)).comp_contMDiffAt_iff hκ.continuousAt).1 (h' ▸ hC.1 z)
  refine ⟨hs, fun z ↦ .of_comp (f := mfderiv J (𝓡∂ (n + 1)) e (κ z)) ?_⟩
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp z
    ((he _).contMDiffAt.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), h']
  exact hC.2 z

end SmoothCollar

end TauCeti
