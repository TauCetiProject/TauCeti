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
import TauCeti.Analysis.Calculus.ContDiff.ProperMinorant
import TauCeti.Geometry.Manifold.Boundary.Collar.Calibration
import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.Geometry.Manifold.Boundary.Collar.DepthMotion
import TauCeti.Geometry.Manifold.Boundary.Collar.Transport
import TauCeti.Geometry.Manifold.ContMDiff.HalfSpaceExtension
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Instances.HalfLine
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Uniqueness of smooth collars

Two smooth collars `c, c' : ∂M × [0, 1) → M` of the boundary of a Hausdorff σ-compact manifold
differ by an ambient motion near the boundary: after both are shrunk by a positive smooth function
on the boundary, there is a diffeotopy of `M`, fixing the boundary pointwise, whose final
diffeomorphism carries `c` to `c'`
(`TauCeti.SmoothCollar.exists_diffeotopy_final_comp_shrinkBy_eq`). This is the input for comparing
constructions which use a collar, such as gluing along the boundary, for different collars.

If the parts of depth at most `3 / 4` of both collars are closed in `M`, no shrinking is needed: the
diffeotopy carries `c` to `c'` on all of `∂M × [0, 1 / 2)`
(`TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_of_isClosed`). This holds for every collar
of a compact boundary. For a noncompact boundary some such condition is necessary: a homeomorphism
of `M` which carries `c` to `c'` on `∂M × [0, 1 / 2)` maps `c (∂M × [0, 1 / 4])` onto
`c' (∂M × [0, 1 / 4])`, so if one of these sets is closed in `M`, so is the other. If `M` is
σ-compact, every collar can be shrunk by a function so that the condition holds
(`TauCeti.SmoothCollar.isClosed_image_shrinkBy_depth_le`).

The motion is a composite of three.

* First the points of `c'` are moved along the segments of `c'`, so that `c'` becomes a collar `d'`
  with `d' (x, t) = c' (x, θ x t)` for small `t`, where `θ` is a positive smooth function on the
  boundary.
* Then the points of `c` are moved along the segments of `c`, so that `c` becomes a collar `d` whose
  points of small depth `t` are the points of depth `t` in `d'`.
* Finally, collars `d` and `d'` with the same depth are related by the motion which at time `s`
  slides `d' (x, t)` to the point of depth `t` of `d'` over the `d'`-retraction of `d (x, s t)`. Its
  inverse is the same motion with `d` and `d'` exchanged.

The last motion is defined by an explicit formula only if the depths of `d` and `d'` agree up to a
depth which does not depend on the boundary point. For a noncompact boundary this is a condition on
`θ`: along the segments of `c`, it has to be small and to vary slowly. It is met by a function of a
proper function on the boundary (`TauCeti.exists_contDiff_forall_le_of_isCompact`), and the depth on
the segments of `c` is then found by solving an equation
(`TauCeti.exists_contMDiff_depth_solution`).

The functions on `∂M × [0, 1)` are extended to `∂M × ℝ` to differentiate them at the boundary.

## Main results

* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_of_isClosed`: a diffeotopy fixing the
  boundary carries one collar to another on `∂M × [0, 1 / 2)`, if the parts of depth at most `3 / 4`
  of both are closed in `M`.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_comp_shrinkBy_eq`: a diffeotopy supported in a
  prescribed neighbourhood of the boundary, and fixing the boundary, carries one collar, shrunk by a
  suitable smooth function on the boundary, to the other, shrunk by the same function.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq`: a diffeotopy fixing the boundary carries
  one collar of a compact boundary to another on `∂M × [0, 1 / 2)`.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_comp_shrink_eq`: a diffeotopy fixing the boundary
  carries one collar of a compact boundary, shrunk by `ε ≤ 1 / 2`, to another, shrunk by `ε`.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_of_mem_nhdsSet`: a diffeotopy supported in
  a prescribed neighbourhood of a compact boundary carries one collar to another near the boundary.
* `TauCeti.SmoothCollar.exists_diffeomorph_eventually_eq`: the same with a diffeomorphism, stated
  for germs of collars along the boundary.
  `TauCeti.SmoothCollar.exists_diffeomorph_eventually_eq_of_sigmaCompactSpace` is the version for
  the possibly noncompact boundary of a σ-compact manifold.
* `TauCeti.SmoothCollar.exists_diffeomorph_trans_eventually_eq`: a diffeomorphism `M ≃ M'` can be
  corrected near the compact boundary of `M` so that it carries a given collar of `M` to a given
  collar of `M'` near the boundary.
  `TauCeti.SmoothCollar.exists_diffeomorph_trans_eventually_eq_of_sigmaCompactSpace` is the version
  for σ-compact `M`.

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

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B]
  [SigmaCompactSpace B]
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] [T2Space B]
  [SigmaCompactSpace B] in
/-- If the slice of `F` at `x` has positive derivative and satisfies `|F (x, t)| ≤ |t|` at the
depths `|t| < 2 a`, then the interpolation `t + σ(s) χ(t) (F (x, t) - t)` between the identity and
`F`, for the cutoff `χ` at `a`, has positive derivative in `t`. -/
private theorem deriv_interpolation_depthCutoff_pos {F : B × ℝ → ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F) (hk : (k : WithTop ℕ∞) ≠ 0) {x : B} {a : ℝ}
    (ha : 0 < a) (hFt : ∀ t, |t| < 2 * a → |F (x, t)| ≤ |t|)
    (hD : ∀ t, |t| < 2 * a → 0 < deriv (fun t ↦ F (x, t)) t) (s t : ℝ) :
    0 < deriv (fun t ↦ t + Real.smoothTransition s * depthCutoff a t * (F (x, t) - t)) t := by
  rcases lt_or_ge |t| (2 * a) with ht | ht
  · obtain ⟨c, hc, hχ⟩ := exists_hasDerivAt_depthCutoff (a := a) t
    have hs0 := Real.smoothTransition.nonneg s
    refine deriv_interpolation_pos ((hF (x, t)).hasDerivAt_deriv_slice_snd hk)
      (hχ.const_mul (Real.smoothTransition s)) (hD t ht)
      (mul_nonneg hs0 (Real.smoothTransition.nonneg _))
      ((mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one s)).trans (Real.smoothTransition.le_one _)) ?_
    have hsign : 0 ≤ -t * (F (x, t) - t) := by
      have h₁ := (le_abs_self (t * F (x, t))).trans_eq (abs_mul _ _)
      have h₂ := mul_le_mul_of_nonneg_left (hFt t ht) (abs_nonneg t)
      rw [abs_mul_abs_self] at h₂
      linarith
    have := mul_nonneg (mul_nonneg hs0 hc) hsign
    linarith
  · -- Near `t` the cutoff vanishes, so the interpolation is the identity.
    have hev : (fun t ↦ t + Real.smoothTransition s * depthCutoff a t * (F (x, t) - t)) =ᶠ[𝓝 t]
        fun t ↦ t := by
      filter_upwards [depthCutoff_eventuallyEq_zero ha ht] with t' ht'
      rw [ht', Pi.zero_apply, mul_zero, zero_mul, add_zero]
    rw [hev.deriv_eq, deriv_id'']
    exact one_pos

omit [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B] in
/-- **Changing the depth of a cylinder near the zero slice.** Let `F` be a `C^k` function on
`B × ℝ`, `1 ≤ k ≤ ∞`, whose slices have positive derivative and satisfy `|F (x, t)| ≤ |t|` for
`|t| < 3 / 4`. Then there is a diffeotopy of `B × [0, 1)` along the depth segments, fixing the zero
slice and the points of depth at least `3 / 4`, whose final map sends `(x, t)` to `(x, F (x, t))`
for `t < 3 / 8`. -/
private theorem exists_diffeotopy_final_depth_eq [IsManifold I k B] {F : B × ℝ → ℝ}
    (hk : 1 ≤ k) (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hFt : ∀ x t, |t| < 3 / 4 → |F (x, t)| ≤ |t|)
    (hFd : ∀ x t, |t| < 3 / 4 → 0 < deriv (fun t ↦ F (x, t)) t) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1),
      (∀ τ p, (Λ (τ, p)).1 = p.1) ∧
      (∀ τ x, Λ (τ, (x, normalIioOpensZero one_pos)) = (x, normalIioOpensZero one_pos)) ∧
      (∀ τ p, 3 / 4 ≤ (p.2 : EuclideanHalfSpace 1).val 0 → Λ (τ, p) = p) ∧
      ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 < 3 / 8 →
        ((Λ.final p).2 : EuclideanHalfSpace 1).val 0 =
          F (p.1, (p.2 : EuclideanHalfSpace 1).val 0) := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  have ha : (0 : ℝ) < 3 / 8 := by norm_num
  have ha2 : 2 * (3 / 8 : ℝ) = 3 / 4 := by norm_num
  have hF0 (x : B) : F (x, 0) = 0 := by simpa using hFt x 0 (by norm_num)
  -- Interpolate between the identity and `F` with the weight `σ(τ) χ(t)`.
  let f (q : (ℝ × B) × ℝ) : ℝ :=
    q.2 + Real.smoothTransition q.1.1 * depthCutoff (3 / 8) q.2 * (F (q.1.2, q.2) - q.2)
  have hf : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k f := by
    have hs : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k
        fun q : (ℝ × B) × ℝ ↦ Real.smoothTransition q.1.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)
    have hc : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) k
        fun q : (ℝ × B) × ℝ ↦ depthCutoff (3 / 8) q.2 :=
      (contDiff_depthCutoff _).contMDiff.comp contMDiff_snd
    exact contMDiff_snd.add ((hs.mul hc).mul
      ((hF.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).sub contMDiff_snd))
  have hfa (z : ℝ × B) (t : ℝ) (ht : 3 / 4 ≤ |t|) : f (z, t) = t := by
    simp only [f, depthCutoff_of_ge ha (ha2.trans_le ht), mul_zero, zero_mul, add_zero]
  -- The interpolation is increasing in the depth, so it is the depth function of a diffeotopy.
  obtain ⟨Λ, hΛ⟩ := exists_diffeotopy_depth_of_deriv_pos (I := I) (a := 3 / 4)
    (by exact_mod_cast hk) hf
    (fun z t ↦ deriv_interpolation_depthCutoff_pos hF hk0 ha (by rw [ha2]; exact hFt z.2)
      (by rw [ha2]; exact hFd z.2) z.1 t)
    (fun z ↦ by simp [f, hF0]) (by norm_num) hfa fun x t _ ↦ by
      simp [f, Real.smoothTransition.zero_of_nonpos le_rfl]
  refine ⟨Λ, fun τ p ↦ (hΛ τ p).1, fun τ x ↦ Prod.ext (hΛ τ _).1 (normalIioOpens_ext ?_),
    fun τ p hp ↦ Prod.ext (hΛ τ p).1 (normalIioOpens_ext ?_), fun p hp ↦ ?_⟩
  · rw [(hΛ τ _).2]
    simp [f, hF0]
  · rw [(hΛ τ p).2, hfa _ _ (hp.trans (le_abs_self _))]
  · have hp0 : 0 ≤ (p.2 : EuclideanHalfSpace 1).val 0 := (p.2 : EuclideanHalfSpace 1).property
    rw [Diffeotopy.final_apply, (hΛ 1 p).2]
    simp only [f, Set.Icc.coe_one, Real.smoothTransition.one_of_one_le le_rfl,
      depthCutoff_of_le ha ((abs_of_nonneg hp0).trans_le hp.le), one_mul, add_sub_cancel]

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

/-- If the image of `c` lies in that of `c'`, the `c'`-depth of `c p` is a `C^k` function of `p`. -/
private theorem contMDiff_depth_apply (c c' : SmoothCollar n k M)
    (h : ∀ p, c p ∈ c'.opensRange) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ) k fun p ↦ c'.depth ⟨c p, h p⟩ :=
  c'.contMDiff_depth.comp ((ContMDiff.subtypeVal_comp_iff c'.opensRange _).1 c.contMDiff)

section Transversality

variable {k : ℕ∞} [T2Space M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [SigmaCompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- If the image of `c` lies in that of `c'`, then near each boundary point the `c`-depth is bounded
by a multiple of the `c'`-depth. -/
private theorem exists_eventually_depth_le_mul (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (h : ∀ p, c p ∈ c'.opensRange) (x : ↥((𝓡∂ (n + 1)).boundary M)) :
    ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
      (p.2 : EuclideanHalfSpace 1).val 0 ≤ C * c'.depth ⟨c p, h p⟩ := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  -- Shrink `c'` into the image of `c`, to read the `c`-depth in the coordinates of `c'`.
  obtain ⟨ε, hεs, hε, hε1, hεc⟩ := c'.exists_range_shrinkBy_subset (by exact_mod_cast le_top)
    (c.isOpen_range.mem_nhdsSet.2 c.boundary_subset_range)
  let e := c'.shrinkBy hεs hε hε1
  have he (q) : e q = c' (q.1, normalIioOpensScale (hε q.1) (hε1 q.1) q.2) :=
    c'.shrinkBy_apply _ _ _ q
  have hmem (q) : e q ∈ c.opensRange := c.mem_opensRange.2 (hεc ⟨q, rfl⟩)
  obtain ⟨F, hF, hFr⟩ := exists_extend_depth (contMDiff_depth_apply e c hmem)
  have hF0 (y) : F (y, 0) = 0 := by
    rw [hFr y 0 (left_mem_Icc.2 (by norm_num)), depthPoint_zero]
    simp
  let D (z : ↥((𝓡∂ (n + 1)).boundary M) × ℝ) : ℝ := deriv (fun t ↦ F (z.1, t)) z.2
  have hD : Continuous D := (hF.of_le hk1).continuous_deriv_prodMk
  obtain ⟨A, hA, ρ, hρ, hAρ⟩ : ∃ A ∈ 𝓝 x, ∃ ρ > 0, ∀ y ∈ A, ∀ t, |t| < ρ →
      |D (y, t)| < |D (x, 0)| + 1 := by
    obtain ⟨A, hA, R, hR, hAR⟩ := mem_nhds_prod_iff.1
      (hD.abs.continuousAt.eventually_lt_const (lt_add_one |D (x, 0)|))
    obtain ⟨ρ, hρ, hρR⟩ := Metric.mem_nhds_iff.1 hR
    exact ⟨A, hA, ρ, hρ, fun y hy t ht ↦ hAR ⟨hy, hρR (by simpa using ht)⟩⟩
  have hO : {q : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 | (q.1 ∈ A ∧ ε x / 2 < ε q.1) ∧
      (q.2 : EuclideanHalfSpace 1).val 0 < min ρ (1 / 2)} ∈ 𝓝 (x, normalIioOpensZero one_pos) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hA,
      (hεs.continuous.comp continuous_fst).continuousAt.eventually_const_lt
        (half_lt_self (hε x)), setOf_normalCoord_lt_mem_nhds one_pos
        (show 0 < min ρ (1 / 2) by positivity) x] with q h₁ h₂ h₃ using ⟨⟨h₁, h₂⟩, h₃⟩
  have himage := e.isOpenEmbedding.isOpenMap.image_mem_nhds hO
  rw [e.apply_zero, ← c.apply_zero] at himage
  refine ⟨(|D (x, 0)| + 1) * (2 / ε x), by have := hε x; positivity, ?_⟩
  filter_upwards [c.continuous.continuousAt.preimage_mem_nhds himage] with p ⟨q, hq, hqp⟩
  have hq0 : 0 ≤ (q.2 : EuclideanHalfSpace 1).val 0 := (q.2 : EuclideanHalfSpace 1).property
  -- The depth of `p` is bounded by a multiple of the depth of `q`, by the mean value inequality.
  have hbound := (convex_Icc (0 : ℝ) ((q.2 : EuclideanHalfSpace 1).val 0))
    |>.norm_image_sub_le_of_norm_deriv_le (f := fun t ↦ F (q.1, t))
      (fun t _ ↦ ((hF (q.1, t)).hasDerivAt_deriv_slice_snd hk0).differentiableAt)
      (fun t ht ↦ (hAρ q.1 hq.1.1 t <| by
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans_lt (hq.2.trans_le (min_le_left _ _))).le)
      (left_mem_Icc.2 hq0) (right_mem_Icc.2 hq0)
  rw [hF0, sub_zero, sub_zero, hFr _ _ ⟨hq0, hq.2.le.trans (min_le_right _ _)⟩, depthPoint_depth,
    c.depth_eq_of_apply_eq hqp.symm, Real.norm_of_nonneg (p.2 : EuclideanHalfSpace 1).property,
    Real.norm_of_nonneg hq0] at hbound
  have hdepth : c'.depth ⟨c p, h p⟩ = ε q.1 * (q.2 : EuclideanHalfSpace 1).val 0 := by
    rw [c'.depth_eq_of_apply_eq ((he q).symm.trans hqp), normalCoord_normalIioOpensScale]
  rw [hdepth, mul_assoc, ← mul_assoc (2 / ε x)]
  refine hbound.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq0 ?_) (by positivity))
  rw [div_mul_eq_mul_div, one_le_div (hε x)]
  linarith [hq.1.2]

/-- The `c'`-depth increases at a positive rate along the segments of a collar `c`: if `F` is a
differentiable extension of the `c'`-depth of `c (x, t)` to `t ∈ ℝ`, its derivative at `0` is
positive. -/
private theorem deriv_depth_pos (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (h : ∀ p, c p ∈ c'.opensRange) {F : ↥((𝓡∂ (n + 1)).boundary M) × ℝ → ℝ}
    (hF : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hFr : ∀ x, ∀ t ∈ Icc (0 : ℝ) (1 / 2), F (x, t) = c'.depth ⟨c (x, depthPoint t), h _⟩)
    (x : ↥((𝓡∂ (n + 1)).boundary M)) : 0 < deriv (fun t ↦ F (x, t)) 0 := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  obtain ⟨C, hC, hev⟩ := c.exists_eventually_depth_le_mul c' hk h x
  have hF0 : F (x, 0) = 0 := by
    rw [hFr x 0 (left_mem_Icc.2 (by norm_num)), depthPoint_zero]
    simp
  have hlim := ((hF (x, 0)).hasDerivAt_deriv_slice_snd hk0).tendsto_slope_zero_right
  simp only [zero_add, hF0, sub_zero, smul_eq_mul] at hlim
  have hpt : Tendsto (fun t ↦ (x, depthPoint t)) (𝓝[>] (0 : ℝ))
      (𝓝 (x, normalIioOpensZero one_pos)) := by
    have h₁ := (contMDiffOn_depthPoint (k := 0)).continuousOn 0 (left_mem_Ico.2 one_pos)
    rw [ContinuousWithinAt, depthPoint_zero] at h₁
    exact tendsto_const_nhds.prodMk_nhds (h₁.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ico_self)))
  refine (inv_pos.2 hC).trans_le (ge_of_tendsto hlim ?_)
  filter_upwards [hpt.eventually hev, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with t ht ht'
  rw [hFr x t ⟨ht'.1.le, ht'.2.le⟩, inv_mul_eq_div, le_div_iff₀ ht'.1, inv_mul_le_iff₀ hC]
  rwa [depth_depthPoint ht'.1.le (ht'.2.trans (by norm_num))] at ht

end Transversality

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

/-- Two collars whose points of equal small depth sweep out the same subsets of `M` are carried to
each other, near the boundary, by a diffeotopy fixing the boundary, if the part of depth at most
`3 / 4` of the second collar is closed in `M`. -/
private theorem exists_diffeotopy_final_apply_eq_of_depth_eq {k : ℕ∞} (c c' : SmoothCollar n k M)
    (hc' : IsClosed (c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) {δ : ℝ} (hδ : 0 < δ)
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
    hc' (fun t p hp ↦ by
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

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Changing the depth of a collar by a diffeotopy.** Let the part of depth at most `3 / 4` of the
collar `c` be closed in `M`, and let `F` be a `C^k` function on `∂M × ℝ` whose slices have positive
derivative and satisfy `|F (x, t)| ≤ |t|` for `|t| < 3 / 4`. Then a diffeotopy moving points along
the segments of `c` carries `c` to a collar `d` with `d (x, t) = c (x, F (x, t))` for `t < 3 / 8`.
-/
private theorem exists_diffeotopy_final_apply_eq_reparam [IsManifold (𝓡∂ (n + 1)) k M]
    (c : SmoothCollar n k M)
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) (hk : 1 ≤ k)
    {F : ↥((𝓡∂ (n + 1)).boundary M) × ℝ → ℝ} (hF : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hFt : ∀ x t, |t| < 3 / 4 → |F (x, t)| ≤ |t|)
    (hFd : ∀ x t, |t| < 3 / 4 → 0 < deriv (fun t ↦ F (x, t)) t) :
    ∃ (d : SmoothCollar n k M) (Φ : Diffeotopy (𝓡∂ (n + 1)) k M),
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      (∀ p, Φ.final (c p) = d p) ∧
      IsClosed (d '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}) ∧
      d '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ⊆
        c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 3 / 8 → ∃ s : normalIioOpens 1,
          (s : EuclideanHalfSpace 1).val 0 = F (p.1, (p.2 : EuclideanHalfSpace 1).val 0) ∧
            d p = c (p.1, s) := by
  let _ : IsManifold (𝓡 n) k ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨Λ, hΛ₁, hΛ₀, hΛfix, hΛF⟩ := exists_diffeotopy_final_depth_eq hk hF hFt hFd
  obtain ⟨Φ, hΦ, hΦb, hΦK⟩ := c.exists_diffeotopy_extend Λ hΛ₀ hc hΛfix
  let d : SmoothCollar n k M := c.precomp Λ.final Λ.final.isLocalDiffeomorph Λ.final.injective
    fun x ↦ (Λ.final_apply _).trans (hΛ₀ 1 x)
  have hd (p) : d p = c (Λ.final p) := c.precomp_apply _ _ _ p
  have hΦd (p) : Φ.final (c p) = d p := by
    rw [Diffeotopy.final_apply, hΦ, hd, Diffeotopy.final_apply]
  have himage : d '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} =
      Φ.final '' (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}) := by
    rw [image_image]
    exact image_congr fun p _ ↦ (hΦd p).symm
  refine ⟨d, Φ, hΦb, hΦK, hΦd, ?_, ?_, fun p hp ↦ ⟨(Λ.final p).2, hΛF p hp, ?_⟩⟩
  · rw [himage]
    exact Φ.final.toHomeomorph.isClosedMap _ hc
  · rw [himage]
    exact (Φ.mapsTo_final_of_eqOn_compl Subset.rfl hΦK).image_subset
  · rw [hd]
    exact congrArg c (Prod.ext ((congrArg Prod.fst (Λ.final_apply p)).trans (hΛ₁ 1 p)) rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- If a diffeomorphism `α` of `M` fixes the boundary and carries `c p` to the value at `p` of the
image of `c'` under `φ⁻¹`, then `φ ∘ α` carries `c p` to the value of `c'` at the point with the
same depth over the image of the base point of `p`. -/
private theorem trans_apply_eq_of_apply_eq_map {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] {c : SmoothCollar n k M}
    {c' : SmoothCollar n k M'} {φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'}
    {α : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M} (hα : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, α x = x)
    {p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1} (hp : α (c p) = c'.map φ.symm p) :
    (α.trans φ) (c p) = c' ((α.trans φ).restrictBoundary p.1, p.2) := by
  simp only [Diffeomorph.coe_trans, comp_apply, hp, map_apply, Diffeomorph.apply_symm_apply,
    Diffeomorph.restrictBoundary_trans, Diffeomorph.restrictBoundary_apply_eq_self hα,
    Diffeomorph.symm_symm]

section Closed

variable [T2Space M] [SigmaCompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- Let the image of `e` lie in that of `c'`, and let `w` be a function on the boundary. For a small
positive smooth function `δ`, the `c'`-depth of the point `e (x, δ x t)` and the value of `w` at its
`c'`-retraction are, for `0 ≤ t ≤ 1 / 4`, functions `r` and `q` with the bounds needed to solve for
the depth. -/
private theorem exists_normalized_depth (e c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (hmem : ∀ p, e p ∈ c'.opensRange) {w : ↥((𝓡∂ (n + 1)).boundary M) → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ) k w) :
    ∃ (δ : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary M); 𝓘(ℝ), ℝ⟯)
      (r q : ↥((𝓡∂ (n + 1)).boundary M) × ℝ → ℝ), (∀ x, 0 < δ x) ∧ (∀ x, δ x < 1 / 2) ∧
      ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k r ∧ ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k q ∧
      (∀ x, r (x, 0) = 0) ∧ (∀ x t, δ x ^ 2 ≤ deriv (fun t ↦ r (x, t)) t) ∧
      (∀ x t, |deriv (fun t ↦ q (x, t)) t| ≤ 1) ∧ (∀ x t, |q (x, t) - w x| < 1) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ z, c' z = e (x, depthPoint (δ x * t)) →
        r (x, t) = (z.2 : EuclideanHalfSpace 1).val 0 ∧ q (x, t) = w z.1 := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨F, hF, hFe⟩ := exists_extend_depth (contMDiff_depth_apply e c' hmem)
  obtain ⟨Q, hQ, hQe⟩ := exists_extend_depth (I := 𝓡 n) (k := k)
    (r := fun p ↦ w (c'.retraction ⟨e p, hmem p⟩)) (hw.comp
      (c'.contMDiff_retraction.comp ((ContMDiff.subtypeVal_comp_iff c'.opensRange _).1
        e.contMDiff)))
  have hFQ (x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) {z} (hz : c' z = e (x, depthPoint t)) :
      F (x, t) = (z.2 : EuclideanHalfSpace 1).val 0 ∧ Q (x, t) = w z.1 := by
    rw [hFe x t ht, hQe x t ht, c'.depth_eq_of_apply_eq hz, c'.retraction_eq_of_apply_eq hz]
    exact ⟨rfl, rfl⟩
  have hFQ0 (x) : F (x, 0) = 0 ∧ Q (x, 0) = w x := by
    simpa using hFQ x (left_mem_Icc.2 (by norm_num)) (z := (x, normalIioOpensZero one_pos))
      (by rw [depthPoint_zero, c'.apply_zero, e.apply_zero])
  obtain ⟨δ, r, q, hδ, hδ2, hr, hq, hrq, hrd, hqd, hqw⟩ :=
    exists_contMDiff_depth_normalization (η := fun _ ↦ 1 / 2) hk hF hQ
      (e.deriv_depth_pos c' hk hmem hF hFe) continuous_const fun _ ↦ by norm_num
  refine ⟨δ, r, q, hδ, hδ2, hr, hq, fun x ↦ ?_, hrd, hqd, fun x t ↦ (hFQ0 x).2 ▸ hqw x t,
    fun x t ht z hz ↦ ?_⟩
  · rw [(hrq x 0 (by simp)).1, mul_zero, (hFQ0 x).1]
  · rw [(hrq x t ((abs_of_nonneg ht.1).trans_le ht.2)).1,
      (hrq x t ((abs_of_nonneg ht.1).trans_le ht.2)).2]
    exact hFQ x ⟨mul_nonneg (hδ x).le ht.1, by nlinarith [hδ x, hδ2 x, ht.1, ht.2]⟩ hz

/-- For a positive smooth function `δ` on the boundary, the points of `c'` of depth at most a
positive smooth function `κ` are points `e (y, δ y t)` with `0 ≤ t ≤ 1 / 4`. -/
private theorem exists_forall_depth_le_exists_apply_eq (e c' : SmoothCollar n k M)
    (δ : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary M); 𝓘(ℝ), ℝ⟯) (hδ : ∀ x, 0 < δ x) :
    ∃ κ : C^∞⟮𝓡 n, ↥((𝓡∂ (n + 1)).boundary M); 𝓘(ℝ), ℝ⟯, (∀ x, 0 < κ x) ∧ (∀ x, κ x < 1) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 ≤ κ p.1 →
          ∃ y, ∃ t ∈ Icc (0 : ℝ) (1 / 4), e (y, depthPoint (δ y * t)) = c' p := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  obtain ⟨κ, hκ, hκ1, hκe⟩ := exists_contMDiffMap_forall_depth_le_mem (I := 𝓡 n)
    (O := c' ⁻¹' (e '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < δ p.1 / 4})) fun x ↦
      c'.continuous.continuousAt.preimage_mem_nhds <| by
        rw [c'.apply_zero]
        refine (e.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_normalCoord_snd
          ((δ.contMDiff.continuous.comp continuous_fst).div_const 4))).mem_nhds
            ⟨(x, normalIioOpensZero one_pos), ?_, e.apply_zero x⟩
        simpa using hδ x
  refine ⟨κ, hκ, hκ1, fun p hp ↦ ?_⟩
  obtain ⟨⟨y, u⟩, hu, huz⟩ := hκe p hp
  refine ⟨y, (u : EuclideanHalfSpace 1).val 0 / δ y,
    ⟨div_nonneg (u : EuclideanHalfSpace 1).property (hδ y).le, (div_le_iff₀ (hδ y)).2 ?_⟩, ?_⟩
  · linarith [show (u : EuclideanHalfSpace 1).val 0 < δ y / 4 from hu]
  · rw [mul_div_cancel₀ _ (hδ y).ne', depthPoint_depth, huz]

/-- If `q` changes at a rate of at most `1` at `t`, then `h ∘ q` changes at `t` at most as fast as
`h` does at `q t`. -/
private theorem abs_deriv_comp_le {h q : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h (q t))
    (hq : DifferentiableAt ℝ q t) (hqd : |deriv q t| ≤ 1) :
    |deriv (fun t ↦ h (q t)) t| ≤ |deriv h (q t)| := by
  change |deriv (h ∘ q) t| ≤ _
  rw [deriv_comp t hh hq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hqd

/-- **Matching the depths of two collars.** Let the image of `e` lie in that of `c'`. There are
positive functions `δ` and `θ` on the boundary and an increasing change of depth `T` such that, for
every `0 ≤ t < 1`, the points `e (x, δ x T (x, t))` and the points `c' (y, θ y t)` sweep out the
same subset of `M`. -/
private theorem exists_depth_matching (e c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (hmem : ∀ p, e p ∈ c'.opensRange) :
    ∃ (δ θ : ↥((𝓡∂ (n + 1)).boundary M) → ℝ) (T : ↥((𝓡∂ (n + 1)).boundary M) × ℝ → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) k δ ∧ ContMDiff (𝓡 n) 𝓘(ℝ) k θ ∧
      ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k T ∧ (∀ x, 0 < δ x) ∧ (∀ x, δ x < 1 / 2) ∧
      (∀ x, 0 < θ x) ∧ (∀ x, θ x ≤ 1) ∧
      (∀ x t, |t| < 1 → |T (x, t)| ≤ |t| / 4 ∧ (0 ≤ t → 0 ≤ T (x, t)) ∧
        0 < deriv (fun t ↦ T (x, t)) t) ∧
      ∀ x, ∀ t ∈ Ico (0 : ℝ) 1,
        (∃ y, c' (y, depthPoint (θ y * t)) = e (x, depthPoint (δ x * T (x, t)))) ∧
        ∃ y, e (y, depthPoint (δ y * T (y, t))) = c' (x, depthPoint (θ x * t)) := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  have hkt : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- A proper function `w` on the boundary; `θ` will be a function of `w`.
  obtain ⟨w, hw, hw0⟩ :=
    exists_contMDiffMap_isProperMap_nonneg (M := ↥((𝓡∂ (n + 1)).boundary M)) (𝓡 n)
  have hwc (u : ℝ) : IsCompact {x | w x ≤ u} :=
    hw.isCompact_preimage_Iic ⟨0, forall_mem_range.2 hw0⟩ u
  have hws : ContMDiff (𝓡 n) 𝓘(ℝ) k w := w.contMDiff.of_le hkt
  obtain ⟨δ, r, q, hδ, hδ2, hr, hq, hr0, hrd, hqd, hqw, hrq⟩ :=
    e.exists_normalized_depth c' hk hmem hws
  obtain ⟨κ, hκ, hκ1, hκe⟩ := e.exists_forall_depth_le_exists_apply_eq c' δ hδ
  obtain ⟨h, hh, hh0, hhm⟩ := exists_contDiff_forall_le_of_isCompact hwc
    (m := fun x ↦ min (δ x ^ 2 / 4) (κ x)) (by
      have := δ.contMDiff.continuous
      have := κ.contMDiff.continuous
      fun_prop) fun x ↦ lt_min (by have := hδ x; positivity) (hκ x)
  have hhq (x t) := hhm x (q (x, t)) (by linarith [(abs_lt.1 (hqw x t)).1])
  let _ : IsManifold (𝓡 n) k ↥((𝓡∂ (n + 1)).boundary M) := .of_le hkt
  obtain ⟨T, hT, hTiff, hTd⟩ := exists_contMDiff_depth_solution (m := fun x ↦ δ x ^ 2)
    (h := fun z ↦ h (q z)) hk hr ((hh.of_le hkt).contMDiff.comp hq) (fun z ↦ hh0 (q z))
    (fun x ↦ by have := hδ x; positivity) hr0 hrd (fun x t ↦ (hhq x t).1.trans (min_le_left _ _))
    fun x t ↦ (abs_deriv_comp_le (hh.differentiable (by simp) _)
      ((hq (x, t)).hasDerivAt_deriv_slice_snd hk0).differentiableAt (hqd x t)).trans
        ((hhq x t).2.trans (min_le_left _ _))
  have hθκ (x) : h (w x) ≤ κ x := (hhm x (w x) (by linarith)).1.trans (min_le_right _ _)
  refine ⟨δ, fun x ↦ h (w x), T, δ.contMDiff.of_le hkt, (hh.of_le hkt).contMDiff.comp hws, hT, hδ,
    hδ2, fun x ↦ hh0 _, fun x ↦ (hθκ x).trans (hκ1 x).le, hTd, fun x t ht ↦ ?_⟩
  have ht1 : |t| < 1 := (abs_of_nonneg ht.1).trans_lt ht.2
  constructor
  · -- The `c'`-depth of `e (x, δ x T)` is `t θ` at its `c'`-retraction.
    have hT4 : T (x, t) ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨(hTd x _ ht1).2.1 ht.1, (le_abs_self _).trans ((hTd x _ ht1).1.trans (by linarith))⟩
    obtain ⟨z, hz⟩ := c'.mem_opensRange.1 (hmem (x, depthPoint (δ x * T (x, t))))
    have hTr := (hTiff x _ ht1.le _).2 rfl
    rw [(hrq x _ hT4 z hz).1, (hrq x _ hT4 z hz).2, mul_comm] at hTr
    exact ⟨z.1, by rw [← hTr, depthPoint_depth, ← hz]⟩
  · -- `c' (x, θ x t)` is a point `e (y, δ y s)` with `s ≤ 1 / 4`, and `s = T (y, t)`.
    have hθt := mul_nonneg (hh0 (w x)).le ht.1
    have hle := mul_le_of_le_one_right (hh0 (w x)).le ht.2.le
    have hd := depth_depthPoint hθt (hle.trans_lt ((hθκ x).trans_lt (hκ1 x)))
    obtain ⟨y, s, hs, hes⟩ := hκe (x, depthPoint (h (w x) * t)) (hd.trans_le (hle.trans (hθκ x)))
    have hrs := hrq y s hs _ hes.symm
    rw [hd] at hrs
    refine ⟨y, ?_⟩
    rw [(hTiff y t ht1.le s).1 (by rw [hrs.1, hrs.2, mul_comm]), hes]

/-- **Making the depths of two collars agree.** Let the parts of depth at most `3 / 4` of the
collars `c` and `c'` be closed in `M`. Diffeotopies which move points along the segments of `c` and
`c'` carry `c` and `c'` to collars `d` and `d'` whose points of depth `t` sweep out the same subset
of `M`, for every `t < 3 / 8`. -/
private theorem exists_diffeotopy_depth_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}))
    (hc' : IsClosed (c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) :
    ∃ (d d' : SmoothCollar n k M) (Φ Φ' : Diffeotopy (𝓡∂ (n + 1)) k M),
      ((∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
        (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
        ∀ p, Φ.final (c p) = d p) ∧
      ((∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ' (t, x) = x) ∧
        (∀ t, ∀ y ∉ c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ' (t, y) = y) ∧
        ∀ p, Φ'.final (c' p) = d' p) ∧
      IsClosed (d' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}) ∧
      d' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ⊆
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 3 / 8 →
          (∃ y, d' (y, p.2) = d p) ∧ ∃ y, d (y, p.2) = d' p := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  -- Shrink `c` to a collar `e` with image in that of `c'`, and match the depths of `e` and `c'`.
  obtain ⟨ε, hεs, hε, hε1, hεc⟩ := c.exists_range_shrinkBy_subset (by exact_mod_cast le_top)
    (c'.isOpen_range.mem_nhdsSet.2 c'.boundary_subset_range)
  obtain ⟨δ, θ, T, hδs, hθs, hT, hδ, hδ2, hθ0, hθ1, hTd, hsweep⟩ :=
    (c.shrinkBy hεs hε hε1).exists_depth_matching c' hk fun p ↦
      c'.mem_opensRange.2 (hεc ⟨p, rfl⟩)
  have hlt {t : ℝ} (ht : |t| < 3 / 4) : |t| < 1 := ht.trans (by norm_num)
  have hεδ (x) : 0 < ε x * δ x := mul_pos (hε x) (hδ x)
  obtain ⟨d, Φ, hΦb, hΦK, hΦd, -, -, hd⟩ := c.exists_diffeotopy_final_apply_eq_reparam hc hk
    (F := fun z ↦ ε z.1 * δ z.1 * T z)
    (((hεs.comp contMDiff_fst).mul (hδs.comp contMDiff_fst)).mul hT)
    (fun x t ht ↦ by
      dsimp only
      rw [abs_mul, abs_of_pos (hεδ x)]
      have h1 : ε x * δ x ≤ 1 :=
        (mul_le_of_le_one_left (hδ x).le (hε1 x)).trans ((hδ2 x).le.trans (by norm_num))
      refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((hTd x t (hlt ht)).1.trans ?_)
      linarith [abs_nonneg t])
    fun x t ht ↦ (mul_pos (hεδ x) (hTd x t (hlt ht)).2.2).trans_eq
      (((hT (x, t)).hasDerivAt_deriv_slice_snd hk0).const_mul (ε x * δ x)).deriv.symm
  obtain ⟨d', Φ', hΦb', hΦK', hΦd', hcl, hsub, hd'⟩ := c'.exists_diffeotopy_final_apply_eq_reparam
    hc' hk (F := fun z ↦ θ z.1 * z.2) ((hθs.comp contMDiff_fst).mul contMDiff_snd)
    (fun x t _ ↦ by
      dsimp only
      rw [abs_mul, abs_of_pos (hθ0 x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hθ1 x))
    fun x t _ ↦ (hθ0 x).trans_eq (by simp)
  refine ⟨d, d', Φ, Φ', ⟨hΦb, hΦK, hΦd⟩, ⟨hΦb', hΦK', hΦd'⟩, hcl, hsub, fun ⟨x, t⟩ hp ↦ ?_⟩
  have ht : (t : EuclideanHalfSpace 1).val 0 ∈ Ico (0 : ℝ) 1 :=
    ⟨(t : EuclideanHalfSpace 1).property, hp.trans (by norm_num)⟩
  have hde (y) : d (y, t) = c.shrinkBy hεs hε hε1
      (y, depthPoint (δ y * T (y, (t : EuclideanHalfSpace 1).val 0))) := by
    obtain ⟨s, hs, hds⟩ := hd (y, t) hp
    obtain ⟨hT4, hT0, -⟩ := hTd y _ ((abs_of_nonneg ht.1).trans_lt ht.2)
    rw [abs_of_nonneg ht.1, abs_of_nonneg (hT0 ht.1)] at hT4
    rw [hds, shrinkBy_apply]
    refine congrArg c (Prod.ext rfl (normalIioOpens_ext ?_))
    rw [normalCoord_normalIioOpensScale, depth_depthPoint (mul_nonneg (hδ y).le (hT0 ht.1))
      (by nlinarith [hδ y, hδ2 y, hT0 ht.1, ht.2]), hs, mul_assoc]
  have hde' (y) : d' (y, t) = c' (y, depthPoint (θ y * (t : EuclideanHalfSpace 1).val 0)) := by
    obtain ⟨s, hs, hds⟩ := hd' (y, t) hp
    rw [hds, ← hs, depthPoint_depth]
  simpa only [hde, hde'] using hsweep x _ ht

/-- Two collars whose parts of depth at most `3 / 4` are closed are carried to each other near the
boundary by a diffeotopy fixing the boundary and every point outside these parts. -/
private theorem exists_diffeotopy_final_apply_eq_near (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}))
    (hc' : IsClosed (c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∃ δ, 0 < δ ∧ ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < δ → Φ.final (c p) = c' p := by
  -- Make the depths agree, slide at constant depth, and undo the change of depth of `c'`.
  obtain ⟨d, d', Φ₁, Φ₂, ⟨hb₁, hK₁, hΦ₁⟩, ⟨hb₂, hK₂, hΦ₂⟩, hcl, hsub, hd⟩ :=
    c.exists_diffeotopy_depth_eq c' hk hc hc'
  obtain ⟨Φ₃, hb₃, hK₃, δ, hδ, hΦ₃⟩ := d.exists_diffeotopy_final_apply_eq_of_depth_eq d' hcl
    (δ := 3 / 8) (by norm_num) (fun p hp ↦ (hd p hp).1) fun p hp ↦ (hd p hp).2
  have hfix {t : unitInterval} {x : M} (h₁ : Φ₁ (t, x) = x) (h₂ : Φ₂ (t, x) = x)
      (h₃ : Φ₃ (t, x) = x) : (Φ₁.trans (Φ₃.symm.trans Φ₂.symm)) (t, x) = x := by
    rw [← Diffeotopy.symm_apply_eq_self_iff] at h₂ h₃
    simp only [Diffeotopy.trans_apply, h₁, h₂, h₃]
  refine ⟨Φ₁.trans (Φ₃.symm.trans Φ₂.symm),
    fun t x hx ↦ hfix (hb₁ t x hx) (hb₂ t x hx) (hb₃ t x hx), fun t y hy ↦ ?_, δ, hδ,
    fun p hp ↦ ?_⟩
  · rw [mem_union, not_or] at hy
    exact hfix (hK₁ t y hy.1) (hK₂ t y hy.2) (hK₃ t y fun h ↦ hy.2 (hsub h))
  · simp only [Diffeotopy.final_trans, Diffeotopy.final_symm, Diffeomorph.coe_trans, comp_apply]
    rw [hΦ₁, ← hΦ₃ p hp, Diffeomorph.symm_apply_apply, ← hΦ₂ p, Diffeomorph.symm_apply_apply]

/-- **Uniqueness of smooth collars.** Let `c` and `c'` be `C^k` collars, `1 ≤ k ≤ ∞`, of a Hausdorff
smooth manifold `M` with σ-compact boundary, whose parts of depth at most `3 / 4` are closed in `M`.
There is a `C^k` diffeotopy of `M` whose final diffeomorphism carries `c` to `c'` on
`∂M × [0, 1 / 2)`, and which at all times fixes the boundary pointwise and every point outside the
parts of depth at most `3 / 4` of the two collars. -/
theorem exists_diffeotopy_final_apply_eq_of_isClosed (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    (hc : IsClosed (c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}))
    (hc' : IsClosed (c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4})) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 → Φ.final (c p) = c' p := by
  obtain ⟨Ψ, hb, hK, δ, hδ, hΨ⟩ := c.exists_diffeotopy_final_apply_eq_near c' hk hc hc'
  -- Conjugate by the diffeotopies which shrink the two collars to depth `e`.
  obtain ⟨e, he, he1, heδ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ δ :=
    ⟨min 1 δ, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hk' : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨S, -, hSb, hSK, hS⟩ := c.exists_diffeotopy_final_apply_eq_shrink he he1 hc hk'
  obtain ⟨S', -, hSb', hSK', hS'⟩ := c'.exists_diffeotopy_final_apply_eq_shrink he he1 hc' hk'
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

end Closed

/-! ### Collars of a possibly noncompact boundary -/

section SigmaCompact

variable [T2Space M] [SigmaCompactSpace M]

/-- **Uniqueness of smooth collars, up to shrinking.** Let `c` and `c'` be `C^k` collars,
`1 ≤ k ≤ ∞`, of a Hausdorff σ-compact smooth manifold `M`, whose boundary need not be compact, and
let `U` be a neighbourhood of the boundary. There are a smooth function `ε` on the boundary with
values in `(0, 1]` and a `C^k` diffeotopy of `M` whose final diffeomorphism carries `c` shrunk by
`ε` to `c'` shrunk by `ε`, and which at all times fixes the boundary pointwise and every point
outside `U`. -/
theorem exists_diffeotopy_final_comp_shrinkBy_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k)
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ (ε : ↥((𝓡∂ (n + 1)).boundary M) → ℝ) (hεs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ε)
      (hε : ∀ x, 0 < ε x) (hε1 : ∀ x, ε x ≤ 1) (Φ : Diffeotopy (𝓡∂ (n + 1)) k M),
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧ (∀ t, ∀ y ∉ U, Φ (t, y) = y) ∧
      Φ.final ∘ c.shrinkBy (hεs.of_le (by exact_mod_cast le_top)) hε hε1 =
        c'.shrinkBy (hεs.of_le (by exact_mod_cast le_top)) hε hε1 := by
  let _ : IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have hcl : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have : SigmaCompactSpace ↥((𝓡∂ (n + 1)).boundary M) := hcl.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (n + 1))
  -- A closed neighbourhood `V` of the boundary inside `U` and the images of both collars.
  have hW : interior U ∩ (range c ∩ range c') ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M) :=
    inter_mem (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 hU))
      (inter_mem (c.isOpen_range.mem_nhdsSet.2 c.boundary_subset_range)
        (c'.isOpen_range.mem_nhdsSet.2 c'.boundary_subset_range))
  obtain ⟨V, hVo, hVb, hVW⟩ := normal_exists_closure_subset hcl
    (isOpen_interior.inter (c.isOpen_range.inter c'.isOpen_range)) (subset_of_mem_nhdsSet hW)
  -- Shrink both collars into `V`.
  have hnhds (e : SmoothCollar n k M) (x) : e ⁻¹' V ∈ 𝓝 (x, normalIioOpensZero one_pos) :=
    e.continuous.continuousAt.preimage_mem_nhds
      (by rw [e.apply_zero]; exact hVo.mem_nhds (hVb x.property))
  obtain ⟨ε, hε, hε1, hεV⟩ := exists_contMDiffMap_forall_depth_le_mem (I := 𝓡 n)
    fun x ↦ inter_mem (hnhds c x) (hnhds c' x)
  have hεs : ContMDiff (𝓡 n) 𝓘(ℝ) k ε := ε.contMDiff.of_le (by exact_mod_cast le_top)
  have hrange : range (c.shrinkBy hεs hε fun x ↦ (hε1 x).le) ⊆ closure V := by
    rw [range_shrinkBy]
    exact image_subset_iff.2 fun p hp ↦ subset_closure (hεV p (le_of_lt hp)).1
  have hrange' : range (c'.shrinkBy hεs hε fun x ↦ (hε1 x).le) ⊆ closure V := by
    rw [range_shrinkBy]
    exact image_subset_iff.2 fun p hp ↦ subset_closure (hεV p (le_of_lt hp)).2
  obtain ⟨Φ, hb, hK, hΦ⟩ := (c.shrinkBy hεs hε fun x ↦ (hε1 x).le)
    |>.exists_diffeotopy_final_apply_eq_of_isClosed (c'.shrinkBy hεs hε fun x ↦ (hε1 x).le) hk
      (c.isClosed_image_shrinkBy_depth_le _ _ _ isClosed_closure
        (hVW.trans (inter_subset_right.trans inter_subset_left)) hrange (by norm_num))
      (c'.isClosed_image_shrinkBy_depth_le _ _ _ isClosed_closure
        (hVW.trans (inter_subset_right.trans inter_subset_right)) hrange' (by norm_num))
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h21 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨fun x ↦ ε x * (1 / 2), ε.contMDiff.mul contMDiff_const, fun x ↦ mul_pos (hε x) h2,
    fun x ↦ (mul_le_of_le_one_left h2.le (hε1 x).le).trans h21, Φ, hb, fun t y hy ↦ hK t y ?_, ?_⟩
  · have hyV (h : y ∈ closure V) : False := hy (interior_subset (hVW h).1)
    rintro (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    · exact hyV (hrange ⟨p, rfl⟩)
    · exact hyV (hrange' ⟨p, rfl⟩)
  · rw [← c.shrink_shrinkBy hεs hε (fun x ↦ (hε1 x).le) h2 h21,
      ← c'.shrink_shrinkBy hεs hε (fun x ↦ (hε1 x).le) h2 h21]
    refine funext fun p ↦ ?_
    rw [comp_apply, shrink_apply, shrink_apply,
      hΦ _ (normalCoord_normalIioOpensScale_lt h2 h21 p.2)]

/-- Two collars of a σ-compact manifold, whose boundary need not be compact, are carried to each
other near the boundary by a diffeomorphism which fixes the boundary and every point outside a
prescribed neighbourhood of it. -/
theorem exists_diffeomorph_eventually_eq_of_sigmaCompactSpace (c c' : SmoothCollar n k M)
    (hk : 1 ≤ k) {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, φ x = x) ∧ (∀ x ∉ U, φ x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos), φ (c p) = c' p := by
  obtain ⟨ε, hεs, hε, hε1, Φ, hb, hΦU, hΦ⟩ := c.exists_diffeotopy_final_comp_shrinkBy_eq c' hk hU
  refine ⟨Φ.final, fun x hx ↦ (Φ.final_apply x).trans (hb 1 x hx),
    fun x hx ↦ (Φ.final_apply x).trans (hΦU 1 x hx), fun x ↦ ?_⟩
  filter_upwards [(isOpen_lt continuous_normalCoord_snd
    (hεs.continuous.comp continuous_fst)).mem_nhds
    (show (x, normalIioOpensZero one_pos) ∈ _ by simpa using hε x)] with p hp
  -- Both collars are read through the same point of `∂M × [0, 1)`.
  obtain ⟨s, hs, -⟩ := exists_normalIioOpensScale_eq (hε p.1) (hε1 p.1) p.2 hp
  have h := congrFun hΦ (p.1, s)
  rwa [comp_apply, shrinkBy_apply, shrinkBy_apply, hs] at h

/-- A diffeomorphism `φ : M ≃ M'` of σ-compact manifolds, whose boundaries need not be compact, can
be corrected near the boundary of `M`, by a diffeomorphism `α` of `M` fixing the boundary, so that
it carries a given collar of `M` to a given collar of `M'` near the boundary. -/
theorem exists_diffeomorph_trans_eventually_eq_of_sigmaCompactSpace {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] (c : SmoothCollar n k M)
    (c' : SmoothCollar n k M') (φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') (hk : 1 ≤ k)
    {U : Set M} (hU : U ∈ 𝓝ˢ ((𝓡∂ (n + 1)).boundary M)) :
    ∃ α : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M,
      (∀ x ∈ (𝓡∂ (n + 1)).boundary M, α x = x) ∧ (∀ x ∉ U, α x = x) ∧
      ∀ x, ∀ᶠ p in 𝓝 (x, normalIioOpensZero one_pos),
        (α.trans φ) (c p) = c' ((α.trans φ).restrictBoundary p.1, p.2) := by
  obtain ⟨α, hα, hαU, hαc⟩ :=
    c.exists_diffeomorph_eventually_eq_of_sigmaCompactSpace (c'.map φ.symm) hk hU
  exact ⟨α, hα, hαU, fun x ↦ (hαc x).mono fun _ ↦ trans_apply_eq_of_apply_eq_map hα⟩

end SigmaCompact

/-! ### Collars of a compact boundary -/

variable [T2Space M] [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)]

/-- **Uniqueness of smooth collars of a compact boundary.** Let `c` and `c'` be `C^k` collars,
`1 ≤ k ≤ ∞`, of a Hausdorff smooth manifold with compact boundary. There is a `C^k` diffeotopy of
`M` whose final diffeomorphism carries `c` to `c'` on `∂M × [0, 1 / 2)`, and which at all times
fixes the boundary pointwise and every point outside the parts of depth at most `3 / 4` of the two
collars. -/
theorem exists_diffeotopy_final_apply_eq (c c' : SmoothCollar n k M) (hk : 1 ≤ k) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} ∪
        c' '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 → Φ.final (c p) = c' p :=
  c.exists_diffeotopy_final_apply_eq_of_isClosed c' hk
    (c.isClosed_image_depth_le (by norm_num)) (c'.isClosed_image_depth_le (by norm_num))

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
  · obtain ⟨s, hs, hd⟩ := exists_normalIioOpensScale_eq hε hε1 p.2 (by linarith)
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
  exact ⟨α, hα, hαU, fun x ↦ (hαc x).mono fun _ ↦ trans_apply_eq_of_apply_eq_map hα⟩

end SmoothCollar

end TauCeti
