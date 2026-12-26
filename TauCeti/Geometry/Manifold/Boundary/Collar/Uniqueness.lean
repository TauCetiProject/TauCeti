/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Shrink
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.Geometry.Manifold.Boundary.Collar.DepthMotion
import TauCeti.Geometry.Manifold.Boundary.Collar.Transport
import TauCeti.Geometry.Manifold.ContMDiff.HalfSpaceExtension.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.HalfLine
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Uniqueness of smooth collars

Two smooth collars `c, c' : ∂M × [0, 1) → M` of a compact boundary differ by an ambient motion:
there is a diffeotopy of `M`, fixing the boundary pointwise, whose final diffeomorphism carries `c`
to `c'` near the boundary. Since a collar can be thinned by a diffeotopy
(`TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_shrink`), the two collars can be made to
agree on all of `∂M × [0, 1 / 2)`. This is the input for comparing constructions which use a collar,
such as gluing along the boundary, for different collars.

The motion is a composite of three.

* First `c` is shrunk, until its image lies in that of `c'` and the `c'`-depth `r (x, t)` of the
  point `c (x, t)` is at most `t / 2`. It is also at least a multiple of `t` near the boundary,
  because `c` and `c'` can be exchanged.
* Then `c (x, t)` is moved along the segments of `c`, so that its `c'`-depth becomes `t`. The motion
  interpolates between `t` and `r (x, t)`. This is increasing in `t`, because the derivative of `r`
  in `t` lies between `0` and `1` at the boundary.
* Finally, collars `d` and `c'` with the same depth are related by the motion which at time `s`
  slides `c' (x, t)` to the point of depth `t` of `c'` over the `c'`-retraction of `d (x, s t)`. Its
  inverse is the same motion with `d` and `c'` exchanged.

The functions on `∂M × [0, 1)` are extended to `∂M × ℝ` to differentiate them at the boundary.

## Main results

* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq`: a diffeotopy fixing the boundary carries
  one collar of a compact boundary to another on `∂M × [0, 1 / 2)`.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_comp_shrink_eq`: a diffeotopy fixing the boundary
  carries one collar, shrunk by `ε ≤ 1 / 2`, to the other, shrunk by `ε`.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet`: a diffeotopy supported in
  a prescribed neighbourhood of the boundary carries one collar to another near the boundary.
* `TauCeti.SmoothCollar.exists_diffeomorph_eventually_eq`: the same with a diffeomorphism, stated
  for germs of collars along the boundary.
* `TauCeti.SmoothCollar.exists_diffeomorph_trans_eventually_eq`: a diffeomorphism `M ≃ M'` can be
  corrected near the boundary of `M` so that it carries a given collar of `M` to a given collar of
  `M'` near the boundary.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6.
-/

public section

noncomputable section

open Function Set Topology Filter

open scoped Manifold ContDiff

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

/-! ### Reparametrizing the depth of a cylinder -/

section Cylinder

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {k : ℕ∞}

/-- The point of depth `t` of the depth parameter `[0, 1)`, for `0 ≤ t < 1`. -/
private def depthPoint (t : ℝ) : normalIioOpens 1 :=
  if h : t < 1 then ⟨normalRay t, by
    rw [mem_normalIioOpens, normalRay_coe_apply]; exact max_lt h one_pos⟩
  else normalIioOpensZero one_pos

private theorem coe_depthPoint {t : ℝ} (ht : t < 1) :
    (depthPoint t : EuclideanHalfSpace 1) = normalRay t := by
  rw [depthPoint, dite_eq_left ht]

private theorem depth_depthPoint {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    (depthPoint t : EuclideanHalfSpace 1).val 0 = t := by
  rw [coe_depthPoint ht, normalRay_coe_apply_of_nonneg ht0]

private theorem depthPoint_depth (t : normalIioOpens 1) :
    depthPoint ((t : EuclideanHalfSpace 1).val 0) = t :=
  normalIioOpens_ext (depth_depthPoint (t : EuclideanHalfSpace 1).property
    (mem_normalIioOpens.1 t.property))

private theorem depthPoint_zero : depthPoint 0 = normalIioOpensZero one_pos :=
  normalIioOpens_ext <| by
    rw [depth_depthPoint le_rfl one_pos, coe_normalIioOpensZero, val_zero_apply]

private theorem contMDiffOn_depthPoint : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) k depthPoint (Ico 0 1) :=
  (ContMDiffOn.subtypeVal_comp_iff _ _ _).1
    ((contMDiffOn_normalRay.mono Ico_subset_Ici_self).congr fun _ ht ↦ coe_depthPoint ht.2)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B] [CompactSpace B]
  {r : B × normalIioOpens 1 → ℝ}

/-- A `C^k` function on `B × [0, 1)` agrees up to depth `1 / 2` with a `C^k` function on
`B × ℝ`. -/
private theorem exists_extend_depth (hr : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) k r) :
    ∃ F : B × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) (1 / 2), F (x, t) = r (x, depthPoint t) := by
  have hf : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) k (fun z : B × ℝ ↦ r (z.1, depthPoint z.2))
      (univ ×ˢ Iio 1 ∩ univ ×ˢ Ici 0) :=
    hr.comp_contMDiffOn (contMDiffOn_fst.prodMk
      (contMDiffOn_depthPoint.comp contMDiffOn_snd fun z hz ↦ ⟨hz.2.2, hz.1.2⟩))
  obtain ⟨F, hF, hFr⟩ := hf.exists_contMDiff_eqOn_prod_Ici (isOpen_univ.prod isOpen_Iio)
    (isClosed_univ.prod (isClosed_Iic (a := 1 / 2)))
    (prod_mono_right (Iic_subset_Iio.2 (by norm_num)))
  exact ⟨F, hF, fun x t ht ↦ hFr ⟨⟨mem_univ x, ht.2⟩, mem_univ x, ht.1⟩⟩

/-- A `C^1` function on `B × [0, 1)`, `B` compact, which vanishes on the zero slice is bounded up to
depth `1 / 2` by a multiple of the depth. -/
private theorem exists_le_mul_depth (hr : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) k r) (hk : 1 ≤ k)
    (hr0 : ∀ x, r (x, normalIioOpensZero one_pos) = 0) :
    ∃ C, 0 < C ∧ ∀ p : B × normalIioOpens 1, (p.2 : EuclideanHalfSpace 1).val 0 ≤ 1 / 2 →
      r p ≤ C * (p.2 : EuclideanHalfSpace 1).val 0 := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  obtain ⟨F, hF, hFr⟩ := exists_extend_depth hr
  have hD := (hF.of_le (m := 1) (by exact_mod_cast hk)).continuous_deriv_prodMk
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_Icc : IsCompact
    ((univ : Set B) ×ˢ Icc (0 : ℝ) (1 / 2))).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨|C| + 1, by positivity, fun p hp ↦ ?_⟩
  have hp0 : 0 ≤ (p.2 : EuclideanHalfSpace 1).val 0 := (p.2 : EuclideanHalfSpace 1).property
  have h := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ ((hF (p.1, t)).hasDerivAt_deriv_slice_snd hk0).differentiableAt)
    (fun t ht ↦ hC (p.1, t) ⟨mem_univ _, ht⟩) (left_mem_Icc.2 (by norm_num)) ⟨hp0, hp⟩
  rw [hFr _ _ ⟨hp0, hp⟩, hFr _ _ (left_mem_Icc.2 (by norm_num)), depthPoint_depth, depthPoint_zero,
    hr0, sub_zero, sub_zero, Real.norm_of_nonneg hp0] at h
  nlinarith [le_abs_self (r p), le_abs_self C, Real.norm_eq_abs (r p)]

/-- The derivative in the depth of the interpolation `t + w (F t - t)` between the identity and `F`
is positive if `F' > 0`, for a weight `w ∈ [0, 1]` whose derivative has the sign of `F t - t`. -/
private theorem deriv_interpolation_pos {F w : ℝ → ℝ} {F' w' t : ℝ} (hF : HasDerivAt F F' t)
    (hw : HasDerivAt w w' t) (hF' : 0 < F') (hw0 : 0 ≤ w t) (hw1 : w t ≤ 1)
    (hsign : 0 ≤ w' * (F t - t)) : 0 < deriv (fun t ↦ t + w t * (F t - t)) t := by
  have h := (hasDerivAt_id' t).add (hw.mul (hF.sub (hasDerivAt_id' t)))
  have hd : deriv (fun t ↦ t + w t * (F t - t)) t = 1 + (w' * (F t - t) + w t * (F' - 1)) :=
    h.deriv
  rw [hd]
  rcases hw0.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · nlinarith [mul_pos h0 hF']

/-- The cutoff `t ↦ σ (2 - (t / a)²)`, for the smooth transition `σ`: it is `1` where `|t| ≤ a` and
`0` where `2 a ≤ |t|`, and its derivative has the sign of `-t`. -/
private def depthCutoff (a t : ℝ) : ℝ := Real.smoothTransition (2 - (t / a) ^ 2)

private theorem contDiff_depthCutoff (a : ℝ) {n : ℕ∞} : ContDiff ℝ n (depthCutoff a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem depthCutoff_of_le {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) : depthCutoff a t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : (t / a) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos ha]
    exact (div_le_one ha).2 ht
  linarith

private theorem depthCutoff_eventuallyEq_zero {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ |t|) :
    depthCutoff a =ᶠ[𝓝 t] 0 := by
  have hcont : Continuous fun t : ℝ ↦ (t / a) ^ 2 := by fun_prop
  have h : 2 < (t / a) ^ 2 := by
    have : 2 ≤ |t / a| := by rwa [abs_div, abs_of_pos ha, le_div_iff₀ ha]
    nlinarith [sq_abs (t / a)]
  filter_upwards [hcont.continuousAt.eventually_const_lt h] with t' ht'
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht'.le)

private theorem depthCutoff_of_ge {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ |t|) :
    depthCutoff a t = 0 :=
  (depthCutoff_eventuallyEq_zero ha ht).eq_of_nhds

private theorem exists_hasDerivAt_depthCutoff {a : ℝ} (t : ℝ) :
    ∃ c, 0 ≤ c ∧ HasDerivAt (depthCutoff a) (c * -t) t := by
  have h : HasDerivAt (fun t : ℝ ↦ 2 - (t / a) ^ 2) (-(2 * (t / a) * (1 / a))) t := by
    simpa using (((hasDerivAt_id' t).div_const a).pow 2).const_sub 2
  refine ⟨deriv Real.smoothTransition (2 - (t / a) ^ 2) * (2 * (1 / a) ^ 2),
    mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity), ?_⟩
  have hσ := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - (t / a) ^ 2) |>.hasDerivAt
  exact (hσ.comp t h).congr_deriv (by ring)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B] [CompactSpace B] in
/-- If `m t ≤ F (x, t) ≤ t / 2` for small `t > 0`, with `0 < m`, and `F (x, 0) = 0`, then the slice
of `F` at `x` has derivative between `0` and `1` at `0`. -/
private theorem deriv_slice_zero_mem {F : B × ℝ → ℝ} (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hk : (k : WithTop ℕ∞) ≠ 0) {x : B} (hF0 : F (x, 0) = 0) {m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hval : ∀ t ∈ Ioo 0 η, m * t ≤ F (x, t) ∧ F (x, t) ≤ t / 2) :
    deriv (fun t ↦ F (x, t)) 0 ∈ Ioo (0 : ℝ) 1 := by
  have hlim := ((hF (x, 0)).hasDerivAt_deriv_slice_snd hk).tendsto_slope_zero_right
  simp only [zero_add, hF0, sub_zero, smul_eq_mul] at hlim
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 η := Ioo_mem_nhdsGT hη
  refine ⟨hm.trans_le (ge_of_tendsto hlim (hev.mono fun t ht ↦ ?_)),
    (le_of_tendsto hlim (hev.mono fun t ht ↦ ?_)).trans_lt (b := 1 / 2) (by norm_num)⟩
  · rw [inv_mul_eq_div, le_div_iff₀ ht.1]
    exact (hval t ht).1
  · rw [inv_mul_eq_div, div_le_iff₀ ht.1]
    linarith [(hval t ht).2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ B] [T2Space B] in
/-- If `B` is compact and the slices of `F` have derivative in `(0, 1)` at `0`, they have derivative
in `(0, 1)` at all depths of absolute value less than some positive number. -/
private theorem exists_forall_deriv_slice_mem {F : B × ℝ → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F) (hk : 1 ≤ k)
    (h0 : ∀ x, deriv (fun t ↦ F (x, t)) 0 ∈ Ioo (0 : ℝ) 1) :
    ∃ a, 0 < a ∧ a ≤ 1 / 4 ∧ ∀ x t, |t| < 2 * a → deriv (fun t ↦ F (x, t)) t ∈ Ioo (0 : ℝ) 1 := by
  let D (z : B × ℝ) : ℝ := deriv (fun t ↦ F (z.1, t)) z.2
  have hD : Continuous D := (hF.of_le (m := 1) (by exact_mod_cast hk)).continuous_deriv_prodMk
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff_ball.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t x ↦ D (x, t) ∈ Ioo (0 : ℝ) 1)
      fun x _ ↦ ((hD.comp continuous_swap).tendsto (0, x)).eventually_mem
        (isOpen_Ioo.mem_nhds (h0 x)))
  refine ⟨min (η / 2) (1 / 4), by positivity, min_le_right _ _, fun x t ht ↦ ?_⟩
  have htη : t ∈ Metric.ball 0 η := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [min_le_left (η / 2) (1 / 4)]
  exact h t htη x (mem_univ x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B] [CompactSpace B] in
/-- If the slice of `F` at `x` vanishes at `0` and has derivative less than `1` on `(-b, b)`, then
`F (x, t) - t` has the sign of `-t` there. -/
private theorem neg_mul_slice_sub_nonneg {F : B × ℝ → ℝ} (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hk : (k : WithTop ℕ∞) ≠ 0) {x : B} (hF0 : F (x, 0) = 0) {b : ℝ}
    (hD : ∀ t, |t| < b → deriv (fun t ↦ F (x, t)) t < 1) {t : ℝ} (ht : |t| < b) :
    0 ≤ -t * (F (x, t) - t) := by
  have hanti : AntitoneOn (fun t ↦ F (x, t) - t) (Ioo (-b) b) := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ F (x, t) - t) (deriv (fun t ↦ F (x, t)) t - 1) t :=
      ((hF (x, t)).hasDerivAt_deriv_slice_snd hk).sub (hasDerivAt_id' t)
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hd t).deriv, sub_nonpos]
    exact (hD t (abs_lt.2 (interior_subset ht))).le
  have hb := (abs_nonneg t).trans_lt ht
  have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.2 hb, hb⟩
  rcases le_total 0 t with h | h
  · have := hanti h0 (abs_lt.1 ht) h
    simp only [hF0, sub_zero] at this
    nlinarith
  · have := hanti (abs_lt.1 ht) h0 h
    simp only [hF0, sub_zero] at this
    nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B] [CompactSpace B] in
/-- If the slice of `F` at `x` vanishes at `0` and has derivative in `(0, 1)` at the depths
`|t| < 2 a`, then the interpolation `t + σ(s) χ(t) (F (x, t) - t)` between the identity and `F`, for
the cutoff `χ` at `a`, has positive derivative in `t`. -/
private theorem deriv_interpolation_depthCutoff_pos {F : B × ℝ → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F) (hk : (k : WithTop ℕ∞) ≠ 0) {x : B}
    (hF0 : F (x, 0) = 0) {a : ℝ} (ha : 0 < a)
    (hD : ∀ t, |t| < 2 * a → deriv (fun t ↦ F (x, t)) t ∈ Ioo (0 : ℝ) 1) (s t : ℝ) :
    0 < deriv (fun t ↦ t + Real.smoothTransition s * depthCutoff a t * (F (x, t) - t)) t := by
  rcases lt_or_ge |t| (2 * a) with ht | ht
  · obtain ⟨c, hc, hχ⟩ := exists_hasDerivAt_depthCutoff (a := a) t
    have hs0 := Real.smoothTransition.nonneg s
    refine deriv_interpolation_pos ((hF (x, t)).hasDerivAt_deriv_slice_snd hk)
      (hχ.const_mul (Real.smoothTransition s)) (hD t ht).1
      (mul_nonneg hs0 (Real.smoothTransition.nonneg _))
      ((mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one s)).trans (Real.smoothTransition.le_one _)) ?_
    have := mul_nonneg (mul_nonneg hs0 hc)
      (neg_mul_slice_sub_nonneg hF hk hF0 (fun t ht ↦ (hD t ht).2) ht)
    linarith
  · -- Near `t` the cutoff vanishes, so the interpolation is the identity.
    have hev : (fun t ↦ t + Real.smoothTransition s * depthCutoff a t * (F (x, t) - t)) =ᶠ[𝓝 t]
        fun t ↦ t := by
      filter_upwards [depthCutoff_eventuallyEq_zero ha ht] with t' ht'
      rw [ht', Pi.zero_apply, mul_zero, zero_mul, add_zero]
    rw [hev.deriv_eq, deriv_id'']
    exact one_pos

/-- **Changing the depth of a cylinder near the zero slice.** Let `r` be a `C^k` function on
`B × [0, 1)`, `B` compact and `1 ≤ k ≤ ∞`, with `r (x, t) ≤ t / 2`, vanishing on the zero slice and
bounded below near it by a positive multiple of `t`. Then there is a diffeotopy of `B × [0, 1)`
along the depth segments, fixing the zero slice and the points of depth at least `3 / 4`, whose
final map sends `(x, t)` to `(x, r (x, t))` near the zero slice. -/
private theorem exists_diffeotopy_final_depth_eq (hk : 1 ≤ k)
    (hr : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ) k r)
    (hr0 : ∀ x, r (x, normalIioOpensZero one_pos) = 0) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hlow : ∀ p : B × normalIioOpens 1, (p.2 : EuclideanHalfSpace 1).val 0 < δ →
      m * (p.2 : EuclideanHalfSpace 1).val 0 ≤ r p)
    (hup : ∀ p : B × normalIioOpens 1, r p ≤ (p.2 : EuclideanHalfSpace 1).val 0 / 2) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1),
      (∀ τ p, (Λ (τ, p)).1 = p.1) ∧
      (∀ τ x, Λ (τ, (x, normalIioOpensZero one_pos)) = (x, normalIioOpensZero one_pos)) ∧
      (∀ τ p, 3 / 4 ≤ (p.2 : EuclideanHalfSpace 1).val 0 → Λ (τ, p) = p) ∧
      ∃ δ', 0 < δ' ∧ ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 < δ' →
        ((Λ.final p).2 : EuclideanHalfSpace 1).val 0 = r p := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  -- Extend `r` to a function `F` on `B × ℝ`.
  obtain ⟨F, hF, hFr⟩ := exists_extend_depth hr
  have hF0 (x : B) : F (x, 0) = 0 := by
    rw [hFr x 0 (left_mem_Icc.2 (by norm_num)), depthPoint_zero, hr0]
  have hval (x : B) (t : ℝ) (ht : t ∈ Ioo 0 (min δ (1 / 2))) :
      m * t ≤ F (x, t) ∧ F (x, t) ≤ t / 2 := by
    have ht2 : t < 1 / 2 := ht.2.trans_le (min_le_right _ _)
    have htd := depth_depthPoint ht.1.le (ht2.trans (by norm_num))
    have h₁ := hlow (x, depthPoint t) (htd.trans_lt (ht.2.trans_le (min_le_left _ _)))
    have h₂ := hup (x, depthPoint t)
    rw [htd] at h₁ h₂
    rw [hFr x t ⟨ht.1.le, ht2.le⟩]
    exact ⟨h₁, h₂⟩
  -- The derivative of `F` in the depth lies in `(0, 1)` on the zero slice, hence near it.
  obtain ⟨a, ha, ha4, hDa⟩ := exists_forall_deriv_slice_mem hF hk fun x ↦
    deriv_slice_zero_mem hF hk0 (hF0 x) hm (by positivity) (hval x)
  -- Interpolate between the identity and `F` with the weight `σ(τ) χ(t)`.
  let f (q : (ℝ × B) × ℝ) : ℝ :=
    q.2 + Real.smoothTransition q.1.1 * depthCutoff a q.2 * (F (q.1.2, q.2) - q.2)
  have hf : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k f := by
    have hs : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k
        fun q : (ℝ × B) × ℝ ↦ Real.smoothTransition q.1.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
    have hc : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k
        fun q : (ℝ × B) × ℝ ↦ depthCutoff a q.2 :=
      (contDiff_depthCutoff a).contMDiff.comp contMDiff_snd
    exact contMDiff_snd.add ((hs.mul hc).mul
      ((hF.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).sub contMDiff_snd))
  have hfa (z : ℝ × B) (t : ℝ) (ht : 2 * a ≤ |t|) : f (z, t) = t := by
    simp only [f, depthCutoff_of_ge ha ht, mul_zero, zero_mul, add_zero]
  -- The interpolation is increasing in the depth, so it is the depth function of a diffeotopy.
  obtain ⟨Λ, hΛ⟩ := exists_diffeotopy_depth_of_deriv_pos (I := I) (a := 3 / 4)
    (by exact_mod_cast hk) hf
    (fun z t ↦ deriv_interpolation_depthCutoff_pos hF hk0 (hF0 z.2) ha (hDa z.2) z.1 t)
    (fun z ↦ by simp [f, hF0]) (by norm_num)
    (fun z t ht ↦ hfa z t (by linarith)) fun x t _ ↦ by
      simp [f, Real.smoothTransition.zero_of_nonpos le_rfl]
  refine ⟨Λ, fun τ p ↦ (hΛ τ p).1, fun τ x ↦ Prod.ext (hΛ τ _).1 (normalIioOpens_ext ?_),
    fun τ p hp ↦ Prod.ext (hΛ τ p).1 (normalIioOpens_ext ?_), a, ha, fun p hp ↦ ?_⟩
  · rw [(hΛ τ _).2, ← depthPoint_zero, depth_depthPoint le_rfl one_pos]
    simp [f, hF0]
  · rw [(hΛ τ p).2, hfa _ _ (by linarith [le_abs_self ((p.2 : EuclideanHalfSpace 1).val 0)])]
  · have hp0 : 0 ≤ (p.2 : EuclideanHalfSpace 1).val 0 := (p.2 : EuclideanHalfSpace 1).property
    rw [Diffeotopy.final_apply, (hΛ 1 p).2]
    simp only [f, Set.Icc.coe_one, Real.smoothTransition.one_of_one_le le_rfl,
      depthCutoff_of_le ha ((abs_of_nonneg hp0).trans_le hp.le), one_mul, add_sub_cancel]
    rw [hFr p.1 _ ⟨hp0, by linarith⟩, depthPoint_depth]

end Cylinder

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-! ### Comparing the depths of two collars -/

/-- A smooth collar of a compact boundary maps the points of small depth into a prescribed
neighbourhood of the boundary. -/
private theorem exists_forall_depth_lt_apply_mem (c : SmoothCollar n k M)
    [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      (p.2 : EuclideanHalfSpace 1).val 0 < δ → c p ∈ U := by
  obtain ⟨δ, hδ, hδ1, h⟩ := c.isCollar.exists_collarPart_subset isOpen_interior
    (by rw [Subtype.range_coe]; exact subset_interior_iff_mem_nhdsSet.2 hU)
  exact ⟨δ, hδ, hδ1, fun p hp ↦
    interior_subset (h (mem_collarPart_iff.2
      ⟨(p.1, homeomorphNormalIioOpens 1 p.2), by simpa using hp, by simp⟩))⟩

/-- The point of `∂M × [0, 1)` of depth less than `ε` is the image under the rescaling by `ε` of a
point whose depth is `ε⁻¹` times as large. -/
private theorem exists_scale_eq {B : Type*} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : B × normalIioOpens 1) (hp : (p.2 : EuclideanHalfSpace 1).val 0 < ε) :
    ∃ s : normalIioOpens 1, normalIioOpensScale hε hε1 s = p.2 ∧
      (p.2 : EuclideanHalfSpace 1).val 0 = ε * (s : EuclideanHalfSpace 1).val 0 := by
  obtain ⟨s, hs⟩ : p.2 ∈ range (normalIioOpensScale hε hε1) := by
    rw [range_normalIioOpensScale]; exact hp
  exact ⟨s, hs, by rw [← hs, normalCoord_normalIioOpensScale]⟩

/-- If the image of `c` lies in that of `c'`, the `c'`-depth of `c p` is a `C^k` function of `p`. -/
private theorem contMDiff_depth_apply (c c' : SmoothCollar n k M)
    (h : ∀ p, c p ∈ c'.opensRange) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) k fun p ↦ c'.depth ⟨c p, h p⟩ :=
  c'.contMDiff_depth.comp ((ContMDiff.subtypeVal_comp_iff c'.opensRange _).1 c.contMDiff)

/-- Near a compact boundary, the image of a collar `c` lies in that of a collar `c'`, and the
`c'`-depth is bounded by a multiple of the `c`-depth. -/
private theorem exists_depth_le_mul {k : ℕ∞} [T2Space M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] (c c' : SmoothCollar n k M) (hk : 1 ≤ k) :
    ∃ ε C, 0 < ε ∧ ε < 1 ∧ 0 < C ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      (p.2 : EuclideanHalfSpace 1).val 0 < ε → ∃ q, c' q = c p ∧
        (q.2 : EuclideanHalfSpace 1).val 0 ≤ C * (p.2 : EuclideanHalfSpace 1).val 0 := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨ε, hε, hε1, h⟩ := c.exists_forall_depth_lt_apply_mem c'.opensRange_mem_nhdsSet
  have hmem (p) : c.shrink hε hε1 p ∈ c'.opensRange := by
    rw [shrink_apply]
    exact h _ (normalCoord_normalIioOpensScale_lt hε hε1 p.2)
  obtain ⟨C, hC, hCr⟩ := exists_le_mul_depth (contMDiff_depth_apply _ c' hmem) hk
    fun x ↦ by simp
  refine ⟨ε / 2, C / ε, by positivity, by linarith, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨s, hs, hd⟩ := exists_scale_eq hε hε1 p (by linarith)
  have hcp : c.shrink hε hε1 (p.1, s) = c p := by rw [shrink_apply, hs]
  obtain ⟨q, hq⟩ := c'.mem_opensRange.1 (hmem (p.1, s))
  refine ⟨q, hq.trans hcp, ?_⟩
  rw [← c'.depth_eq_of_apply_eq (hx := hmem (p.1, s)) hq]
  refine (hCr (p.1, s) (by dsimp only; nlinarith)).trans_eq ?_
  rw [hd]
  field_simp

/-! ### Collars with the same depth function -/

/-- The depth to which the point of depth `t` is slid at time `s`: it is `s t` up to depth `a` and
`0` from depth `2 a` on. -/
private def slideDepth (a : ℝ) (s : unitInterval) (t : normalIioOpens 1) : ℝ :=
  s * depthCutoff a ((t : EuclideanHalfSpace 1).val 0) * (t : EuclideanHalfSpace 1).val 0

private theorem slideDepth_nonneg (a : ℝ) (s : unitInterval) (t : normalIioOpens 1) :
    0 ≤ slideDepth a s t :=
  mul_nonneg (mul_nonneg (unitInterval.nonneg s) (Real.smoothTransition.nonneg _))
    (t : EuclideanHalfSpace 1).property

private theorem slideDepth_of_ge {a : ℝ} (ha : 0 < a) (s : unitInterval) {t : normalIioOpens 1}
    (ht : 2 * a ≤ (t : EuclideanHalfSpace 1).val 0) : slideDepth a s t = 0 := by
  rw [slideDepth, depthCutoff_of_ge ha (ht.trans (le_abs_self _)), mul_zero, zero_mul]

private theorem slideDepth_lt {a : ℝ} (ha : 0 < a) (s : unitInterval) (t : normalIioOpens 1) :
    slideDepth a s t < 2 * a := by
  rcases le_or_gt (2 * a) ((t : EuclideanHalfSpace 1).val 0) with h | h
  · rw [slideDepth_of_ge ha s h]
    linarith
  · refine (mul_le_of_le_one_left (t : EuclideanHalfSpace 1).property ?_).trans_lt h
    exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (unitInterval.le_one s)).trans
      (Real.smoothTransition.le_one _)

private theorem contMDiff_depthPoint_slideDepth {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] {k : ℕ∞} {a : ℝ} (ha : 0 < a) (ha1 : 2 * a ≤ 1) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1))) (𝓡∂ 1) k
      fun q : unitInterval × (B × normalIioOpens 1) ↦ depthPoint (slideDepth a q.1 q.2.2) := by
  have hdepth : ContMDiff ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1))) 𝓘(ℝ) k
      fun q : unitInterval × (B × normalIioOpens 1) ↦ (q.2.2 : EuclideanHalfSpace 1).val 0 :=
    contMDiff_val_zero.comp (contMDiff_subtypeVal.comp contMDiff_snd.snd)
  exact contMDiffOn_depthPoint.comp_contMDiff
    (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      ((contDiff_depthCutoff a).contMDiff.comp hdepth)).mul hdepth)
    fun q ↦ ⟨slideDepth_nonneg a _ _, (slideDepth_lt ha _ _).trans_le ha1⟩

section Slide

variable {k : ℕ∞} (c c' : SmoothCollar n k M) {a : ℝ}

/-- The level-preserving motion sliding `(x, t)` at time `s` to `(y, t)`, where `y` is the
`c'`-retraction of the point of `c` over `x` at depth `slideDepth a s t`. -/
private def slide
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    (q : unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)) :
    unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :=
  (q.1, c'.retraction ⟨c (q.2.1, depthPoint (slideDepth a q.1 q.2.2)),
    c'.mem_opensRange.2 ⟨_, (h q.1 q.2.2 q.2.1).choose_spec⟩⟩, q.2.2)

private theorem slide_of_eq
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    {q : unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)}
    {y : ↥((𝓡∂ (n + 1)).boundary M)}
    (hy : c' (y, depthPoint (slideDepth a q.1 q.2.2)) =
      c (q.2.1, depthPoint (slideDepth a q.1 q.2.2))) :
    slide c c' h q = (q.1, y, q.2.2) :=
  Prod.ext rfl (Prod.ext
    (c'.retraction_eq_of_apply_eq (q := (y, depthPoint (slideDepth a q.1 q.2.2))) hy) rfl)

private theorem slide_slide
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    (h' : ∀ s t x, ∃ y, c (y, depthPoint (slideDepth a s t)) =
      c' (x, depthPoint (slideDepth a s t)))
    (q : unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)) :
    slide c' c h' (slide c c' h q) = q := by
  obtain ⟨y, hy⟩ := h q.1 q.2.2 q.2.1
  rw [slide_of_eq c c' h hy, slide_of_eq c' c h' (q := (q.1, y, q.2.2)) hy.symm]

private theorem contMDiff_slide
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    (ha : 0 < a) (ha1 : 2 * a ≤ 1) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1))) ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1))) k
      (slide c c' h) := by
  have hc := c.contMDiff.comp
    (contMDiff_snd.fst.prodMk (contMDiff_depthPoint_slideDepth (k := k) ha ha1))
  exact contMDiff_fst.prodMk ((c'.contMDiff_retraction.comp
    ((ContMDiff.subtypeVal_comp_iff c'.opensRange _).1 hc)).prodMk contMDiff_snd.snd)

private theorem slide_of_slideDepth_eq_zero
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    {t : unitInterval}
    {p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1} (hp : slideDepth a t p.2 = 0) :
    slide c c' h (t, p) = (t, p) :=
  slide_of_eq c c' h (q := (t, p)) (y := p.1)
    (by rw [hp, depthPoint_zero, apply_zero, apply_zero])

/-- The sliding motion is a diffeotopy: its inverse slides with the two collars exchanged. -/
private theorem exists_diffeotopy_slide
    (h : ∀ s t x, ∃ y, c' (y, depthPoint (slideDepth a s t)) =
      c (x, depthPoint (slideDepth a s t)))
    (h' : ∀ s t x, ∃ y, c (y, depthPoint (slideDepth a s t)) =
      c' (x, depthPoint (slideDepth a s t))) (ha : 0 < a) (ha1 : 2 * a ≤ 1) :
    ∃ Λ : Diffeotopy ((𝓡 n).prod (𝓡∂ 1)) k (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1),
      ∀ t p, Λ (t, p) = (slide c c' h (t, p)).2 :=
  let Ψ : (unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1))
      ≃ₘ^k⟮(𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1)), (𝓡∂ 1).prod ((𝓡 n).prod (𝓡∂ 1))⟯
        unitInterval × (↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :=
    { toFun := slide c c' h
      invFun := slide c' c h'
      left_inv := slide_slide c c' h h'
      right_inv := slide_slide c' c h' h
      contMDiff_toFun := contMDiff_slide c c' h ha ha1
      contMDiff_invFun := contMDiff_slide c' c h' ha ha1 }
  ⟨⟨Ψ, fun _ ↦ rfl, fun _ ↦ congrArg Prod.snd
    (slide_of_slideDepth_eq_zero c c' h (by simp [slideDepth]))⟩, fun _ _ ↦ rfl⟩

end Slide

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- Two collars whose points of equal small depth sweep out the same subsets of `M` are carried to
each other, near the boundary, by a diffeotopy fixing the boundary. -/
private theorem exists_diffeotopy_final_apply_eq_of_depth_eq {k : ℕ∞} (c c' : SmoothCollar n k M)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      (p.2 : EuclideanHalfSpace 1).val 0 < δ → ∃ y, c' (y, p.2) = c p)
    (h' : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      (p.2 : EuclideanHalfSpace 1).val 0 < δ → ∃ y, c (y, p.2) = c' p) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∃ δ', 0 < δ' ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ' → Φ.final (c' p) = c p := by
  obtain ⟨a, ha, haδ, ha1⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a ≤ δ ∧ 2 * a ≤ 3 / 4 :=
    ⟨min δ (3 / 4) / 2, by positivity, by linarith [min_le_left δ (3 / 4)],
      by linarith [min_le_right δ (3 / 4)]⟩
  have hlt (s t) : (depthPoint (slideDepth a s t) : EuclideanHalfSpace 1).val 0 < δ := by
    have hs := slideDepth_lt ha s t
    rw [depth_depthPoint (slideDepth_nonneg a s t) (by linarith)]
    linarith
  have hs (s t x) := h (x, depthPoint (slideDepth a s t)) (hlt s t)
  have hs' (s t x) := h' (x, depthPoint (slideDepth a s t)) (hlt s t)
  obtain ⟨Λ, hΛ⟩ := exists_diffeotopy_slide c c' hs hs' ha (by linarith)
  obtain ⟨Φ, hΦ, hΦb, hΦK⟩ := c'.exists_diffeotopy_extend Λ
    (fun t x ↦ by rw [hΛ, slide_of_slideDepth_eq_zero c c' hs (by simp [slideDepth])])
    (a := 3 / 4) (by norm_num) (fun t p hp ↦ by
      rw [hΛ, slide_of_slideDepth_eq_zero c c' hs (slideDepth_of_ge ha t (ha1.trans hp))])
  refine ⟨Φ, hΦb, hΦK, a, ha, fun p hp ↦ ?_⟩
  have hp0 : 0 ≤ (p.2 : EuclideanHalfSpace 1).val 0 := (p.2 : EuclideanHalfSpace 1).property
  have hd : depthPoint (slideDepth a 1 p.2) = p.2 := by
    rw [slideDepth, depthCutoff_of_le ha ((abs_of_nonneg hp0).trans_le hp.le), Set.Icc.coe_one,
      one_mul, one_mul, depthPoint_depth]
  obtain ⟨y, hy⟩ := h p (by linarith)
  rw [Diffeotopy.final_apply, hΦ, hΛ,
    slide_of_eq c c' hs (q := (1, p)) (y := y) (by rw [hd]; exact hy), hy]

/-! ### Uniqueness of collars -/

variable {k : ℕ∞} [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- Shrinking `c` by a small factor puts its image in that of `c'` and makes the `c'`-depth of its
points at most half their depth, and at least a fixed multiple of it near the boundary. -/
private theorem exists_shrink_depth_le (c c' : SmoothCollar n k M) (hk : 1 ≤ k) :
    ∃ (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (h : ∀ p, c.shrink he he1 p ∈ c'.opensRange) (m δ : ℝ),
      0 < m ∧ 0 < δ ∧
      (∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ →
          m * (p.2 : EuclideanHalfSpace 1).val 0 ≤ c'.depth ⟨_, h p⟩) ∧
      ∀ p, c'.depth ⟨_, h p⟩ ≤ (p.2 : EuclideanHalfSpace 1).val 0 / 2 := by
  obtain ⟨ε, C, hε, hε1, hC, hεC⟩ := c.exists_depth_le_mul c' hk
  obtain ⟨ε', C', hε', -, hC', hεC'⟩ := c'.exists_depth_le_mul c hk
  obtain ⟨e, he, heε, heC⟩ : ∃ e, 0 < e ∧ e ≤ ε ∧ C * e ≤ 1 / 2 := by
    refine ⟨min ε (1 / (2 * C)), by positivity, min_le_left _ _, ?_⟩
    calc C * min ε (1 / (2 * C)) ≤ C * (1 / (2 * C)) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have he1 : e ≤ 1 := heε.trans hε1.le
  have hq (p) : ∃ q, c' q = c.shrink he he1 p ∧
      (q.2 : EuclideanHalfSpace 1).val 0 ≤ (p.2 : EuclideanHalfSpace 1).val 0 / 2 := by
    obtain ⟨q, hq, hqd⟩ := hεC (p.1, normalIioOpensScale he he1 p.2)
      ((normalCoord_normalIioOpensScale_lt he he1 p.2).trans_le heε)
    refine ⟨q, by rw [hq, shrink_apply], hqd.trans ?_⟩
    rw [normalCoord_normalIioOpensScale]
    nlinarith [(p.2 : EuclideanHalfSpace 1).property]
  have hmem (p) : c.shrink he he1 p ∈ c'.opensRange :=
    c'.mem_opensRange.2 ((hq p).imp fun _ h ↦ h.1)
  refine ⟨e, he, he1, hmem, e / C', ε', by positivity, hε', fun p hp ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨q, hq, hqd⟩ := hq p
    obtain ⟨p', hp', hpd⟩ := hεC' q (by linarith)
    rw [hq, shrink_apply] at hp'
    rw [c.injective hp', normalCoord_normalIioOpensScale] at hpd
    rw [c'.depth_eq_of_apply_eq hq, div_mul_eq_mul_div, div_le_iff₀ hC']
    linarith
  · obtain ⟨q, hq, hqd⟩ := hq p
    rwa [c'.depth_eq_of_apply_eq hq]

/-- **Making the depths of two collars agree.** Suppose that the image of `c` lies in that of `c'`
and that the `c'`-depth of a point of `c` is at most half its depth, and at least a fixed multiple
of it near the boundary. Then moving points along the segments of `c` gives a collar `d` whose
points of small depth `t` sweep out the same subset of `M` as those of `c'`. -/
private theorem exists_diffeotopy_depth_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (h : ∀ p, c p ∈ c'.opensRange) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hlow : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      (p.2 : EuclideanHalfSpace 1).val 0 < δ →
        m * (p.2 : EuclideanHalfSpace 1).val 0 ≤ c'.depth ⟨_, h p⟩)
    (hup : ∀ p, c'.depth ⟨_, h p⟩ ≤ (p.2 : EuclideanHalfSpace 1).val 0 / 2) :
    ∃ (d : SmoothCollar n k M) (Φ : Diffeotopy (𝓡∂ (n + 1)) k M),
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      (∀ p, Φ.final (d p) = c p) ∧
      ∃ δ', 0 < δ' ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ' →
          (∃ y, c' (y, p.2) = d p) ∧ ∃ y, d (y, p.2) = c' p := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨Λ, -, hΛ₀, hΛfix, δ₁, hδ₁, hΛr⟩ := exists_diffeotopy_final_depth_eq hk
    (contMDiff_depth_apply c c' h) (fun x ↦ by simp) hm hδ hlow hup
  obtain ⟨Φ, hΦ, hΦb, hΦK⟩ := c.exists_diffeotopy_extend Λ hΛ₀ (by norm_num) hΛfix
  have hΛs (x) : Λ.final.symm (x, normalIioOpensZero one_pos) = (x, normalIioOpensZero one_pos) :=
    Λ.final.symm_apply_eq.2 ((Λ.final_apply _).trans (hΛ₀ _ _)).symm
  let d : SmoothCollar n k M := c.precomp Λ.final.symm Λ.final.symm.isLocalDiffeomorph
    Λ.final.symm.injective hΛs
  have hdp (p) : d p = c (Λ.final.symm p) := c.precomp_apply _ _ hΛs p
  have hdepth : Continuous fun p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 ↦
      (p.2 : EuclideanHalfSpace 1).val 0 :=
    (contMDiff_val_zero (k := 0)).continuous.comp (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨δ₂, hδ₂, -, hd⟩ := exists_forall_prod_mem_of_normalIioOpensZero_mem one_pos
    ((isOpen_Iio (a := δ₁)).preimage (hdepth.comp Λ.final.symm.continuous)) fun x ↦ by
      simpa [hΛs] using hδ₁
  -- Up to depth `δ₂`, the depth of `p` is the `c'`-depth of `d p`.
  have hdc' (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1)
      (hp : (p.2 : EuclideanHalfSpace 1).val 0 < δ₂) : ∃ y, c' (y, p.2) = d p := by
    obtain ⟨q, hq⟩ := c'.mem_opensRange.1 (h (Λ.final.symm p))
    have hpq := hΛr _ (hd p hp)
    rw [Λ.final.apply_symm_apply, c'.depth_eq_of_apply_eq hq] at hpq
    exact ⟨q.1, by rw [normalIioOpens_ext hpq, hdp]; exact hq⟩
  obtain ⟨δ₃, hδ₃, -, hd'⟩ := c'.exists_forall_depth_lt_apply_mem
    (U := d '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < δ₂})
    ((d.isOpenEmbedding.isOpenMap _ (isOpen_Iio.preimage hdepth)).mem_nhdsSet.2 fun x hx ↦
      ⟨(⟨x, hx⟩, normalIioOpensZero one_pos), by simpa using hδ₂, d.apply_zero _⟩)
  refine ⟨d, Φ, hΦb, hΦK, fun p ↦ ?_, min δ₂ δ₃, by positivity, fun p hp ↦
    ⟨hdc' p (hp.trans_le (min_le_left _ _)), ?_⟩⟩
  · rw [hdp, Diffeotopy.final_apply, hΦ, ← Diffeotopy.final_apply, Λ.final.apply_symm_apply]
  · obtain ⟨q, hq, hqp⟩ := hd' p (hp.trans_le (min_le_right _ _))
    obtain ⟨y, hy⟩ := hdc' q hq
    exact ⟨q.1, by rw [← congrArg Prod.snd (c'.injective (hy.trans hqp)), hqp]⟩

/-- Two collars of a compact boundary are carried to each other near the boundary by a diffeotopy
fixing the boundary and every point outside the parts of depth at most `3 / 4` of the collars. -/
private theorem exists_diffeotopy_final_apply_eq_near (c c' : SmoothCollar n k M) (hk : 1 ≤ k) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∃ δ, 0 < δ ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ → Φ.final (c p) = c' p := by
  -- Shrink `c`, then change its depth to that of `c'`, then slide it to `c'` at constant depth.
  obtain ⟨e, he, he1, hmem, m, δ, hm, hδ, hlow, hup⟩ := c.exists_shrink_depth_le c' hk
  obtain ⟨S, -, hSb, hSK, hS⟩ := c.exists_diffeotopy_final_apply_eq_shrink he he1
    (by exact_mod_cast le_top)
  obtain ⟨d, Φ₁, hb₁, hK₁, hΦ₁, δ₁, hδ₁, hd⟩ :=
    (c.shrink he he1).exists_diffeotopy_depth_eq c' hk hmem hm hδ hlow hup
  obtain ⟨Φ₂, hb₂, hK₂, δ₂, hδ₂, hΦ₂⟩ := d.exists_diffeotopy_final_apply_eq_of_depth_eq c' hδ₁
    (fun p hp ↦ (hd p hp).1) fun p hp ↦ (hd p hp).2
  have hfix {t : unitInterval} {x : M} (h : S (t, x) = x) (h₁ : Φ₁ (t, x) = x)
      (h₂ : Φ₂ (t, x) = x) : (S.trans (Φ₁.symm.trans Φ₂.symm)) (t, x) = x := by
    rw [← Diffeotopy.symm_apply_eq_self_iff] at h₁ h₂
    simp only [Diffeotopy.trans_apply, h, h₁, h₂]
  refine ⟨S.trans (Φ₁.symm.trans Φ₂.symm),
    fun t x hx ↦ hfix (hSb t x hx) (hb₁ t x hx) (hb₂ t x hx), fun t y hy ↦ ?_,
    min (1 / 2) δ₂, by positivity, fun p hp ↦ ?_⟩
  · rw [mem_union, not_or] at hy
    refine hfix (hSK t y hy.1) (hK₁ t y fun ⟨p, hp, hpy⟩ ↦ hy.1 ?_) (hK₂ t y hy.2)
    refine ⟨(p.1, normalIioOpensScale he he1 p.2), ?_, by rw [← hpy, shrink_apply]⟩
    simp only [mem_ofPred_eq, normalCoord_normalIioOpensScale] at hp ⊢
    exact (mul_le_of_le_one_left (p.2 : EuclideanHalfSpace 1).property he1).trans hp
  · simp only [Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans, comp_apply]
    rw [hS p (hp.trans_le (min_le_left _ _)), ← hΦ₁ p, Diffeomorph.symm_apply_apply,
      ← hΦ₂ p (hp.trans_le (min_le_right _ _)), Diffeomorph.symm_apply_apply]

/-- **Uniqueness of smooth collars.** Let `c` and `c'` be `C^k` collars, `1 ≤ k ≤ ∞`, of a Hausdorff
smooth manifold with compact boundary. There is a `C^k` diffeotopy of `M` whose final diffeomorphism
carries `c` to `c'` on `∂M × [0, 1 / 2)`, and which at all times fixes the boundary pointwise and
every point outside the parts of depth at most `3 / 4` of the two collars. -/
theorem exists_diffeotopy_final_apply_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 → Φ.final (c p) = c' p := by
  obtain ⟨Ψ, hb, hK, δ, hδ, hΨ⟩ := c.exists_diffeotopy_final_apply_eq_near c' hk
  -- Conjugate by the diffeotopies which shrink the two collars to depth `e`.
  obtain ⟨e, he, he1, heδ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ δ :=
    ⟨min 1 δ, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨S, -, hSb, hSK, hS⟩ := c.exists_diffeotopy_final_apply_eq_shrink he he1 hk'
  obtain ⟨S', -, hSb', hSK', hS'⟩ := c'.exists_diffeotopy_final_apply_eq_shrink he he1 hk'
  have hfix {t : unitInterval} {x : M} (h : S (t, x) = x) (h₁ : Ψ (t, x) = x)
      (h' : S' (t, x) = x) : (S.trans (Ψ.trans S'.symm)) (t, x) = x := by
    rw [← Diffeotopy.symm_apply_eq_self_iff] at h'
    simp only [Diffeotopy.trans_apply, h, h₁, h']
  refine ⟨S.trans (Ψ.trans S'.symm),
    fun t x hx ↦ hfix (hSb t x hx) (hb t x hx) (hSb' t x hx), fun t y hy ↦ ?_, fun p hp ↦ ?_⟩
  · have hy' := hy
    rw [mem_union, not_or] at hy'
    exact hfix (hSK t y hy'.1) (hK t y hy) (hSK' t y hy'.2)
  · simp only [Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans, comp_apply]
    rw [hS p hp, shrink_apply,
      hΨ _ ((normalCoord_normalIioOpensScale_lt he he1 p.2).trans_le heδ),
      ← c'.shrink_apply he he1 p, ← hS' p hp, Diffeomorph.symm_apply_apply]

/-- **Shrunk collars are diffeotopic.** For `0 < ε ≤ 1 / 2`, two `C^k` collars, `1 ≤ k ≤ ∞`, of a
Hausdorff smooth manifold `M` with compact boundary, shrunk by `ε`, are carried to each other by the
final map of a `C^k` diffeotopy of `M` which fixes the boundary pointwise at all times. -/
theorem exists_diffeotopy_final_comp_shrink_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      Φ.final ∘ c.shrink hε (hε2.trans (by norm_num)) =
        c'.shrink hε (hε2.trans (by norm_num)) := by
  obtain ⟨Φ, hb, -, hΦ⟩ := c.exists_diffeotopy_final_apply_eq c' hk
  refine ⟨Φ, hb, funext fun p ↦ ?_⟩
  rw [comp_apply, shrink_apply, shrink_apply,
    hΦ _ ((normalCoord_normalIioOpensScale_lt hε (hε2.trans (by norm_num)) p.2).trans_le hε2)]

/-- **Uniqueness of smooth collars, near the boundary.** Two `C^k` collars, `1 ≤ k ≤ ∞`, of a
Hausdorff smooth manifold `M` with compact boundary are carried to each other near the boundary by
a `C^k` diffeotopy of `M` which at all times fixes the boundary pointwise and every point outside a
prescribed neighbourhood of the boundary. -/
theorem exists_diffeotopy_final_apply_eq_of_mem_nhdsSet (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧ (∀ t, ∀ y ∉ U, Φ (t, y) = y) ∧
      ∃ δ, 0 < δ ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ → Φ.final (c p) = c' p := by
  obtain ⟨δ₁, hδ₁, hδ₁1, h₁⟩ := c.exists_forall_depth_lt_apply_mem hU
  obtain ⟨δ₂, hδ₂, -, h₂⟩ := c'.exists_forall_depth_lt_apply_mem hU
  have hε : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hε1 : min δ₁ δ₂ ≤ 1 := (min_le_left _ _).trans hδ₁1
  obtain ⟨Φ, hb, hK, hΦ⟩ := (c.shrink hε hε1).exists_diffeotopy_final_apply_eq (c'.shrink hε hε1) hk
  have hlt (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :=
    normalCoord_normalIioOpensScale_lt hε hε1 p.2
  refine ⟨Φ, hb, fun t y hy ↦ hK t y ?_, min δ₁ δ₂ / 2, by positivity, fun p hp ↦ ?_⟩
  · rintro (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) <;> rw [shrink_apply] at hy
    · exact hy (h₁ _ ((hlt p).trans_le (min_le_left _ _)))
    · exact hy (h₂ _ ((hlt p).trans_le (min_le_right _ _)))
  · obtain ⟨s, hs, hd⟩ := exists_scale_eq hε hε1 p (by linarith)
    simpa only [shrink_apply, hs] using hΦ (p.1, s) (by dsimp only; nlinarith)

/-- Two collars of a compact boundary are carried to each other near the boundary by a
diffeomorphism which fixes the boundary and every point outside a prescribed neighbourhood of it. -/
theorem exists_diffeomorph_eventually_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) ∧ (∀ x ∉ U, φ x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos), φ (c p) = c' p := by
  obtain ⟨Φ, hb, hΦU, δ, hδ, hΦ⟩ :=
    c.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet c' hk hU
  exact ⟨Φ.final, fun x hx ↦ (Φ.final_apply x).trans (hb 1 x hx),
    fun x hx ↦ (Φ.final_apply x).trans (hΦU 1 x hx),
    fun x ↦ mem_of_superset (setOf_normalCoord_lt_mem_nhds one_pos hδ x) hΦ⟩

/-- A diffeomorphism `φ : M ≃ M'` can be corrected near the compact boundary of `M`, by a
diffeomorphism `α` of `M` fixing the boundary, so that it carries a given collar of `M` to a given
collar of `M'` near the boundary. -/
theorem exists_diffeomorph_trans_eventually_eq {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] (c : SmoothCollar n k M)
    (c' : SmoothCollar n k M') (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (hk : 1 ≤ k)
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ α : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, α x = x) ∧ (∀ x ∉ U, α x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
        (α.trans φ) (c p) = c' ((α.trans φ).restrictBoundary p.1, p.2) := by
  obtain ⟨α, hα, hαU, hαc⟩ := c.exists_diffeomorph_eventually_eq (c'.map φ.symm) hk hU
  refine ⟨α, hα, hαU, fun x ↦ ?_⟩
  filter_upwards [hαc x] with p hp
  simp only [Diffeomorph.coe_trans, comp_apply, hp, map_apply, Diffeomorph.apply_symm_apply,
    Diffeomorph.restrictBoundary_trans, Diffeomorph.restrictBoundary_apply_eq_self hα,
    Diffeomorph.symm_symm]

end SmoothCollar

end TauCeti
