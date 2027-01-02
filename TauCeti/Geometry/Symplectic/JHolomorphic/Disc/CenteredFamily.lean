/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.AdaptedChart
import TauCeti.Geometry.Symplectic.JHolomorphic.AffineFrame.HausdorffMeasure
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LocalFoliation

/-!
# Pseudoholomorphic discs with prescribed centre and varying direction

Let `J : E → (E →L[ℝ] E)` be an almost complex structure on a real normed space `E`, such as a chart
of an almost complex manifold. Through every point `x` near a given one there are small
`J`-holomorphic discs in all directions `ξ` near a given one. This file records the properties of
these discs that are used to read off a pseudoholomorphic curve from its intersections with them, in
a form which does not depend on the coordinates in which the discs were constructed
(`TauCeti.IsCenteredDiscFamily`): the discs `V (x, ξ)` have centre `x`, are immersed there, solve
the Cauchy–Riemann equation, and depend on `(x, ξ)` and on the point of the disc as a `C¹` map.
Moreover they **cover cones**: if `X` is a small vector close to the tangent plane of the disc
`V (x₁, ξ₁)` at its centre, the points `x` and `x + X`, for `x` near `x₁`, are joined by a disc
`V (x, ξ)` with `ξ` near `ξ₁`.

For `J` of class `C³` the family exists. In a complex frame at the given point it is the family
`ContDiffAt.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn`. There the discs depend on `ξ`
like the complex lines `z ↦ x + z ξ`, up to a relative error `1/4`, so `ξ ↦ V (x, ξ) z / z`
is a perturbation of the identity and covers a ball of fixed radius; this is the covering property.
A disc through the given point can be chosen to meet a given set of finite two-dimensional Hausdorff
measure countably often.

The family can also be chosen to contain a given immersed `J`-holomorphic disc `u`, up to rescaling.
In coordinates `(a, w) ∈ ℂ × N` adapted to `u` (`TauCeti.holomorphicNormalExtension`) this disc is
the complex line `a ↦ (a, 0)`, along which the structure is multiplication by `i`. The family
constructed for the structure in these coordinates contains this line, and the change of coordinates
carries centered disc families to centered disc families
(`TauCeti.IsCenteredDiscFamily.transport`).

## Main definitions

* `TauCeti.IsCenteredDiscFamily`: a family of `J`-holomorphic discs with prescribed centres and
  varying directions.

## Main results

* `TauCeti.exists_isCenteredDiscFamily_and_countable`: existence of such a family near a point, with
  a disc through this point which meets a set of finite area countably often.
* `TauCeti.exists_isCenteredDiscFamily_and_apply_eq`: every immersed `J`-holomorphic disc belongs,
  up to rescaling, to such a family.
* `TauCeti.IsCenteredDiscFamily.transport`: a `C¹` change of coordinates intertwining two almost
  complex structures carries centered disc families for one to centered disc families for the other.
* `TauCeti.IsCenteredDiscFamily.exists_forall_mem_and_norm_fderiv_sub_lt`: near a disc of the
  family, the family can be shrunk to small discs with almost constant derivative.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti

/-- **A family of `J`-holomorphic discs with prescribed centres and varying directions.** The disc
`V (x, ξ)`, for `(x, ξ)` in the open set `O` and defined on the disc of radius `ε`, has centre `x`
and is immersed there. The discs solve the Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0`, and depend
on `(x, ξ)` and the point of the disc as a `C¹` map. The discs with a given centre and directions
near `ξ` sweep out a cone about the tangent plane of the disc `V (x, ξ)` at its centre; here `ξ` is
only a parameter for the direction, which need not be the derivative of the disc. -/
structure IsCenteredDiscFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) : Prop where
  /-- The parameters `(x, ξ)` form an open set. -/
  isOpen : IsOpen O
  /-- The radius of the discs is positive. -/
  pos : 0 < ε
  /-- The disc with parameter `(x, ξ)` is centred at `x`. -/
  apply_zero : ∀ q ∈ O, V q 0 = q.1
  /-- The discs are jointly `C¹` in the parameter and the point. -/
  contDiffOn : ContDiffOn ℝ 1 (fun q : (E × E) × ℂ ↦ V q.1 q.2) (O ×ˢ ball 0 ε)
  /-- The discs solve the Cauchy–Riemann equation. -/
  cauchyRiemann : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε,
    fderiv ℝ (V q) z 1 + J (V q z) (fderiv ℝ (V q) z I) = 0
  /-- The discs are immersed at their centres. -/
  fderiv_ne_zero : ∀ q ∈ O, fderiv ℝ (V q) 0 ≠ 0
  /-- The discs through points `x` near `x₁` with directions near `ξ₁` cover a cone about the
  tangent plane of the disc with parameter `(x₁, ξ₁)`. -/
  exists_apply_eq : ∀ q ∈ O, ∀ r > 0, ∃ c > 0, ∀ᶠ p : E × ℂ in 𝓝 (q.1, 0), p.2 ≠ 0 →
    ∀ X : E, ‖X - fderiv ℝ (V q) 0 p.2‖ ≤ c * ‖p.2‖ → ∃ ξ ∈ ball q.2 r, V (p.1, ξ) p.2 = p.1 + X

/-- The parameters and the radius of a centered disc family can be shrunk. -/
theorem IsCenteredDiscFamily.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → E →L[ℝ] E} {V : E × E → ℂ → E} {O O' : Set (E × E)} {ε ε' : ℝ}
    (h : IsCenteredDiscFamily J V O ε) (hO' : IsOpen O') (hO : O' ⊆ O) (hε' : 0 < ε')
    (hε : ε' ≤ ε) : IsCenteredDiscFamily J V O' ε' :=
  have hb := ball_subset_ball (x := (0 : ℂ)) hε
  ⟨hO', hε', fun q hq ↦ h.apply_zero q (hO hq), h.contDiffOn.mono (prod_mono hO hb),
    fun q hq z hz ↦ h.cauchyRiemann q (hO hq) z (hb hz), fun q hq ↦ h.fderiv_ne_zero q (hO hq),
    fun q hq ↦ h.exists_apply_eq q (hO hq)⟩

/-- **Shrinking a centered disc family about a disc.** About a parameter `q₀`, the family can be
shrunk so that all its discs lie in a given neighbourhood of the centre of the disc with parameter
`q₀`, and have derivatives close to that of this disc at its centre. -/
theorem IsCenteredDiscFamily.exists_forall_mem_and_norm_fderiv_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E} {V : E × E → ℂ → E}
    {O : Set (E × E)} {ε : ℝ} (h : IsCenteredDiscFamily J V O ε) {q₀ : E × E} (hq₀ : q₀ ∈ O)
    {N : Set E} (hN : N ∈ 𝓝 q₀.1) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ O' ⊆ O, ∃ ε' ≤ ε, ε' ≤ δ ∧ q₀ ∈ O' ∧ IsCenteredDiscFamily J V O' ε' ∧
      ∀ q ∈ O', ∀ z ∈ ball (0 : ℂ) ε', V q z ∈ N ∧ ‖fderiv ℝ (V q) z - fderiv ℝ (V q₀) 0‖ < κ := by
  set G : (E × E) × ℂ → E := fun q ↦ V q.1 q.2
  have hG (q : (E × E) × ℂ) (hq : q ∈ O ×ˢ ball (0 : ℂ) ε) : ContDiffAt ℝ 1 G q :=
    h.contDiffOn.contDiffAt ((h.isOpen.prod isOpen_ball).mem_nhds hq)
  have h0 : (q₀, (0 : ℂ)) ∈ O ×ˢ ball (0 : ℂ) ε := ⟨hq₀, mem_ball_self h.pos⟩
  have hnhds := (h.isOpen.prod isOpen_ball).mem_nhds h0
  have h₁ : Tendsto G (𝓝 (q₀, 0)) (𝓝 q₀.1) := by
    simpa only [G, h.apply_zero q₀ hq₀] using (hG _ h0).continuousAt.tendsto
  have h₂ : ContinuousAt (fun q : (E × E) × ℂ ↦ fderiv ℝ (V q.1) q.2) (q₀, 0) :=
    (h.contDiffOn.continuousOn_fderiv_slice_right (h.isOpen.prod isOpen_ball)).continuousAt hnhds
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds
    (inter_mem (h₁ hN) (h₂.preimage_mem_nhds (ball_mem_nhds _ hκ))))
  rw [← ball_prod_same] at hball
  have hsub (q) (hq : q ∈ ball q₀ s) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (min ε (min δ s))) :=
    hball (show (q, z) ∈ _ from ⟨hq, ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hz⟩)
  refine ⟨O ∩ ball q₀ s, inter_subset_left, min ε (min δ s), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ⟨hq₀, mem_ball_self hs⟩,
    h.mono (h.isOpen.inter isOpen_ball) inter_subset_left (lt_min h.pos (lt_min hδ hs))
      (min_le_left _ _), fun q hq z hz ↦ ⟨(hsub q hq.2 z hz).2.1, ?_⟩⟩
  exact mem_ball_iff_norm.1 (hsub q hq.2 z hz).2.2

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The covering property of `TauCeti.IsCenteredDiscFamily` for a family of discs which depend on
the direction like the complex lines, up to a relative error `1/4`. -/
private theorem exists_pos_eventually_exists_apply_eq {V : F × F → ℂ → F} {δ ε : ℝ} (hε : 0 < ε)
    (hV0 : ∀ x ∈ ball (0 : F) δ, ∀ ξ : F, ‖ξ‖ ≤ 1 → V (x, ξ) 0 = x)
    (hjet : ∀ x ∈ ball (0 : F) δ, ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
      ‖V (x, ξ) z - V (x, ξ') z - z • (ξ - ξ')‖ ≤ 4⁻¹ * ‖ξ - ξ'‖ * ‖z‖) {q : F × F}
    (hq : q ∈ ball (0 : F) δ ×ˢ ball (0 : F) 1)
    (hVC : ContDiffAt ℝ 1 (fun q : (F × F) × ℂ ↦ V q.1 q.2) (q, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ᶠ p : F × ℂ in 𝓝 (q.1, 0), p.2 ≠ 0 → ∀ X : F,
      ‖X - fderiv ℝ (V q) 0 p.2‖ ≤ c * ‖p.2‖ → ∃ ξ ∈ ball q.2 r, V (p.1, ξ) p.2 = p.1 + X := by
  have hq2 : 0 < 1 - ‖q.2‖ := sub_pos.2 (mem_ball_zero_iff.1 hq.2)
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (lt_min hr hq2)
  have hsub (ξ : F) (hξ : ξ ∈ closedBall q.2 ρ) : ‖ξ‖ ≤ 1 := by
    linarith [norm_le_norm_add_norm_sub' ξ q.2, mem_closedBall_iff_norm.1 hξ,
      hρr.trans_le (min_le_right _ _)]
  have ht : Tendsto (fun p : F × ℂ ↦ ((p.1, q.2), p.2)) (𝓝 (q.1, 0)) (𝓝 (q, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hVd := hVC.differentiableAt one_ne_zero
  -- The displacement `V p z - p.1` from the centre vanishes for `z = 0`.
  have hcenter : ∀ᶠ p : F × F in 𝓝 q, V p 0 - p.1 = 0 := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hq] with p hp
    exact sub_eq_zero.2 (hV0 p.1 hp.1 p.2 (mem_ball_zero_iff.1 hp.2).le)
  have hdisp := ((hVC.hasStrictFDerivAt hVd.hasFDerivAt one_ne_zero).sub
    (hasStrictFDerivAt_fst.comp (q, (0 : ℂ)) hasStrictFDerivAt_fst)).isLittleO_sub_apply_inr hcenter
  refine ⟨4⁻¹ * ρ, by positivity, ?_⟩
  filter_upwards [ht.eventually (hdisp.def (show 0 < 4⁻¹ * ρ by positivity)),
    (isOpen_ball.prod isOpen_ball).mem_nhds
      (show (q.1, (0 : ℂ)) ∈ ball (0 : F) δ ×ˢ ball (0 : ℂ) ε from ⟨hq.1, mem_ball_self hε⟩)]
    with ⟨x, z⟩ hxz hp _ X hX
  simp only [Pi.sub_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Prod.fst_zero, sub_zero, hVd.fderiv_apply_zero_mk] at hxz
  -- For fixed `z ≠ 0`, the map `ξ ↦ V (x, ξ) z` is a perturbation of the homothety `ξ ↦ z ξ`.
  have happ : ApproximatesLinearOn (fun ξ ↦ V (x, ξ) z) (z • ContinuousLinearMap.id ℂ F)
      (closedBall q.2 ρ) (4⁻¹ * ‖z‖₊) := fun ξ hξ ξ' hξ' ↦ by
    calc _ = ‖V (x, ξ) z - V (x, ξ') z - z • (ξ - ξ')‖ := by simp
      _ ≤ 4⁻¹ * ‖ξ - ξ'‖ * ‖z‖ := hjet x hp.1 ξ ξ' (hsub ξ hξ) (hsub ξ' hξ') z hp.2
      _ = _ := by push_cast; ring
  obtain ⟨ξ, hξ, h⟩ := ApproximatesLinearOn.surjOn_closedBall_of_smul_id hρ.le happ
    (show x + X ∈ closedBall (V (x, q.2) z) ((1 - (4⁻¹ : ℝ≥0)) * ‖z‖ * ρ) by
      have h : x + X - V (x, q.2) z = (X - fderiv ℝ (V q) 0 z) -
          (V (x, q.2) z - x - fderiv ℝ (V q) 0 z) := by abel
      rw [mem_closedBall_iff_norm, h]
      refine (norm_sub_le _ _).trans ((add_le_add hX hxz).trans ?_)
      norm_num
      nlinarith [norm_nonneg z, hρ.le])
  exact ⟨ξ, closedBall_subset_ball (hρr.trans_le (min_le_left _ _)) hξ, h⟩

end Complex

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- At a point where the structure is multiplication by `i`, there is a centered disc family whose
discs through this point form a nearly linear family, with all directions of norm less than `1`, and
contain the complex lines which are `J`-holomorphic on the closed unit disc. -/
private theorem exists_isCenteredDiscFamily_of_apply_zero {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) :
    ∃ (V : F × F → ℂ → F) (O : Set (F × F)) (ε : ℝ), IsCenteredDiscFamily J V O ε ∧
      IsNearLinearDiscFamily (fun ξ ↦ V (0, ξ)) ε 16⁻¹ ∧
      (∀ ξ : F, ξ ≠ 0 → ‖ξ‖ < 1 → (0, ξ) ∈ O) ∧
      ∀ ξ : F, ‖ξ‖ ≤ 1 → (∀ z ∈ closedBall (0 : ℂ) 1, J (z • ξ) ξ = I • ξ) →
        ∀ z, V (0, ξ) z = z • ξ := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨δ, hδ, ε, hε, V, hfam, hV, hjet, hline, hVC⟩ :=
    hJ.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  set B : Set (F × F) := ball 0 δ ×ˢ ball 0 1
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  -- The derivatives of the discs at their centres depend continuously on the parameter.
  have hcont : ContinuousOn (fun q : F × F ↦ fderiv ℝ (V q.1 q.2) 0) B :=
    (hVC.continuousOn_fderiv_slice_right (f := fun q : F × F ↦ V q.1 q.2)
      (hB.prod isOpen_ball)).comp (f := fun q : F × F ↦ (q, (0 : ℂ))) (by fun_prop)
        fun q hq ↦ ⟨hq, mem_ball_self hε⟩
  refine ⟨fun q ↦ V q.1 q.2, B ∩ {q | fderiv ℝ (V q.1 q.2) 0 ≠ 0}, ε,
    ⟨hcont.isOpen_inter_preimage hB isOpen_compl_singleton, hε,
      fun q hq ↦ (hV q.1 hq.1.1 q.2 (mem_ball_zero_iff.1 hq.1.2).le).2.1,
      hVC.mono (prod_mono inter_subset_left subset_rfl),
      fun q hq z hz ↦ (hV q.1 hq.1.1 q.2 (mem_ball_zero_iff.1 hq.1.2).le).2.2.2 z hz,
      fun q hq ↦ hq.2, fun q hq r hr ↦ exists_pos_eventually_exists_apply_eq
        (V := fun q ↦ V q.1 q.2) hε (fun x hx ξ hξ ↦ (hV x hx ξ hξ).2.1) hjet hq.1
        (hVC.contDiffAt ((hB.prod isOpen_ball).mem_nhds ⟨hq.1, mem_ball_self hε⟩)) hr⟩, hfam,
    fun ξ hξ0 hξ ↦ ⟨⟨mem_ball_self hδ, mem_ball_zero_iff.2 hξ⟩, fun h ↦ hξ0 ?_⟩, hline⟩
  -- The derivative of the disc `V 0 ξ` in the direction `1` is `ξ`.
  have h1 := (hV 0 (mem_ball_self hδ) ξ hξ.le).2.2.1
  rw [h, standardFrame_self (ContinuousLinearMap.ext fun v ↦ by simp [hJ0, smul_smul])] at h1
  simpa using h1.symm

/-- If, on `ℂ × N`, the structure is `i` along the line `ℂ × 0` near the origin, then there is a
centered disc family which contains a disc `z ↦ (r z, 0)` of this line. -/
private theorem exists_isCenteredDiscFamily_and_apply_eq_mk_zero {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℂ N] [FiniteDimensional ℂ N] {J : ℂ × N → ℂ × N →L[ℝ] ℂ × N}
    (hJ : ContDiffAt ℝ 3 J 0) (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v)
    (hline : ∀ᶠ z : ℂ in 𝓝 0, J (z, 0) = I • ContinuousLinearMap.id ℝ (ℂ × N)) :
    ∃ (V : (ℂ × N) × (ℂ × N) → ℂ → ℂ × N) (O : Set ((ℂ × N) × (ℂ × N))) (ε : ℝ) (ξ : ℂ × N),
      IsCenteredDiscFamily J V O ε ∧ (0, ξ) ∈ O ∧ ∃ r > (0 : ℝ), ∀ z, V (0, ξ) z = (r * z, 0) := by
  obtain ⟨V, O, ε, hV, -, hO, hVline⟩ := exists_isCenteredDiscFamily_of_apply_zero hJ
    (fun v ↦ by rw [← Prod.mk_zero_zero, hline.self_of_nhds]; simp) hJJ
  obtain ⟨r, hr, hrJ⟩ := Metric.eventually_nhds_iff_ball.1 hline
  obtain ⟨s, hs, hsr⟩ := exists_between (lt_min hr one_pos)
  have hs1 := hsr.trans_le (min_le_right _ _)
  set ξ : ℂ × N := ((s : ℂ), 0)
  have hξ : ‖ξ‖ = s := by simp [ξ, Prod.norm_def, abs_of_pos hs, hs.le]
  have hzξ (z : ℂ) : z • ξ = (s * z, 0) := by simp [ξ, mul_comm]
  refine ⟨V, O, ε, ξ, hV, hO ξ (norm_pos_iff.1 (hξ ▸ hs)) (hξ ▸ hs1), s, hs, fun z ↦ ?_⟩
  rw [hVline ξ (hξ.trans_le hs1.le) fun z hz ↦ ?_, hzξ]
  rw [hzξ, hrJ _ ?_]
  · simp
  · rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right hs.le hz).trans_lt (hsr.trans_le (min_le_left _ _))

end FiniteDimensional

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [MeasurableSpace F]
  [BorelSpace F]

/-- `TauCeti.exists_isCenteredDiscFamily_and_countable` at a point where the structure is
multiplication by `i`. -/
private theorem exists_isCenteredDiscFamily_and_countable_of_apply_zero (hF : 2 ≤ finrank ℂ F)
    {J : F → F →L[ℝ] F} (hJ : ContDiffAt ℝ 3 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {Z : Set F} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball 0 r) ≠ ⊤) :
    ∃ (V : F × F → ℂ → F) (O : Set (F × F)) (ε : ℝ) (ξ : F), IsCenteredDiscFamily J V O ε ∧
      (0, ξ) ∈ O ∧ {z ∈ ball (0 : ℂ) ε | V (0, ξ) z ∈ Z}.Countable := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨V, O, ε₀, hV, hfam, hO, -⟩ := exists_isCenteredDiscFamily_of_apply_zero hJ hJ0 hJJ
  obtain ⟨ε, hεε₀, -, ξ, hξ, hξ0, hcount, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂, -⟩ :=
    hfam.exists_ne_zero_forall_norm_le_of_mem hF hV.pos hr hZ
  exact ⟨V, O, ε, ξ, hV.mono hV.isOpen subset_rfl (by linarith) hεε₀, hO ξ hξ0 hξ, hcount⟩

end InnerProduct

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map with strict derivative `A` at `x₀` carries displacements `X ≈ D z` from points near `x₀`
to displacements close to `A (D z)`, with small errors relative to `‖z‖`. -/
private theorem exists_pos_eventually_norm_sub_sub_le {g : E → F} {A : E →L[ℝ] F} {x₀ : E}
    (hg : HasStrictFDerivAt g A x₀) (D : ℂ →L[ℝ] E) {t : Set E} (ht : t ∈ 𝓝 x₀) {c : ℝ}
    (hc : 0 < c) :
    ∃ c' > 0, ∀ᶠ p : E × ℂ in 𝓝 (x₀, 0), ∀ X : E, ‖X - D p.2‖ ≤ c' * ‖p.2‖ →
      p.1 + X ∈ t ∧ ‖g (p.1 + X) - g p.1 - A (D p.2)‖ ≤ c * ‖p.2‖ := by
  set M := ‖D‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨ρ, hρ, hρA⟩ := Metric.eventually_nhds_iff_ball.1 ((hg.isLittleO.def
    (show 0 < c / (2 * M) by positivity)).and (continuousAt_fst.eventually_mem ht))
  rw [← ball_prod_same] at hρA
  have hp₂ : Tendsto (fun p : E × ℂ ↦ M * ‖p.2‖) (𝓝 (x₀, 0)) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨min 1 (c / (2 * (‖A‖ + 1))), by positivity, ?_⟩
  filter_upwards [hp₂.eventually (gt_mem_nhds (half_pos hρ)),
    continuousAt_fst.preimage_mem_nhds (ball_mem_nhds x₀ (half_pos hρ))] with p hpM hpx X hX
  have hX₁ : ‖X‖ ≤ M * ‖p.2‖ := by
    linarith [norm_le_norm_add_norm_sub' X (D p.2), D.le_opNorm p.2, add_mul ‖D‖ 1 ‖p.2‖,
      hX.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))]
  have hpX : p.1 + X ∈ ball x₀ ρ := by
    rw [mem_ball_iff_norm, add_sub_right_comm]
    linarith [norm_add_le (p.1 - x₀) X, mem_ball_iff_norm.1 hpx]
  obtain ⟨h₁, h₂⟩ := hρA (p.1 + X, p.1) ⟨hpX, ball_subset_ball (half_le_self hρ.le) hpx⟩
  rw [add_sub_cancel_left] at h₁
  refine ⟨h₂, ?_⟩
  have h₃ : ‖A (X - D p.2)‖ ≤ c / 2 * ‖p.2‖ := by
    refine (A.le_opNorm_of_le (hX.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (norm_nonneg _)))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg A]
  have h₄ : ‖g (p.1 + X) - g p.1 - A X‖ ≤ c / 2 * ‖p.2‖ := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left hX₁ (by positivity)).trans_eq ?_)
    field_simp
  have hsplit : g (p.1 + X) - g p.1 - A (D p.2) =
      (g (p.1 + X) - g p.1 - A X) + A (X - D p.2) := by
    rw [map_sub]
    abel
  rw [hsplit]
  linarith [norm_add_le (g (p.1 + X) - g p.1 - A X) (A (X - D p.2))]

/-- The covering property of `TauCeti.IsCenteredDiscFamily` is carried along a partial
homeomorphism `e` which is `C¹` with `C¹` inverse. -/
private theorem IsCenteredDiscFamily.exists_apply_eq_transport {J' : F → F →L[ℝ] F}
    {V : F × F → ℂ → F} {O : Set (F × F)} {ε : ℝ} (h : IsCenteredDiscFamily J' V O ε)
    {e : OpenPartialHomeomorph F E} (he : ContDiffOn ℝ 1 e e.source)
    (he' : ContDiffOn ℝ 1 e.symm e.target) (Φ : F ≃L[ℝ] E) {q : E × E} (hq₁ : q.1 ∈ e.target)
    (hq : (e.symm q.1, Φ.symm q.2) ∈ O) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ᶠ p : E × ℂ in 𝓝 (q.1, 0), p.2 ≠ 0 → ∀ X : E,
      ‖X - (fderiv ℝ e (e.symm q.1) ∘L fderiv ℝ (V (e.symm q.1, Φ.symm q.2)) 0) p.2‖ ≤
        c * ‖p.2‖ → ∃ ξ ∈ ball q.2 r, e (V (e.symm p.1, Φ.symm ξ) p.2) = p.1 + X := by
  have het := e.open_target.mem_nhds hq₁
  have hd' : ContDiffAt ℝ 1 e.symm q.1 := he'.contDiffAt het
  have hd : DifferentiableAt ℝ e (e.symm q.1) := (he.contDiffAt
    (e.open_source.mem_nhds (e.map_target hq₁))).differentiableAt one_ne_zero
  have hdd := hd'.differentiableAt one_ne_zero
  obtain ⟨c, hc, hev⟩ := h.exists_apply_eq _ hq (r / (‖(Φ : F →L[ℝ] E)‖ + 1)) (by positivity)
  have ht : Tendsto (fun p : E × ℂ ↦ (e.symm p.1, p.2)) (𝓝 (q.1, 0)) (𝓝 (e.symm q.1, 0)) :=
    (hd'.continuousAt.tendsto.comp (continuous_fst.tendsto (q.1, (0 : ℂ)))).prodMk_nhds
      (continuous_snd.tendsto (q.1, (0 : ℂ)))
  obtain ⟨c', hc', hev'⟩ := exists_pos_eventually_norm_sub_sub_le
    (hd'.hasStrictFDerivAt hdd.hasFDerivAt one_ne_zero)
    (fderiv ℝ e (e.symm q.1) ∘L fderiv ℝ (V (e.symm q.1, Φ.symm q.2)) 0) het hc
  refine ⟨c', hc', ?_⟩
  filter_upwards [ht.eventually hev, hev'] with p hp hp' hp0 X hX
  -- In the coordinates of `e`, the displacement is close to the tangent plane of the disc.
  obtain ⟨hXt, hX'⟩ := hp' X hX
  rw [ContinuousLinearMap.comp_apply, e.fderiv_symm_apply_fderiv_apply hq₁ hd hdd] at hX'
  obtain ⟨ξ, hξ, hξX⟩ := hp hp0 _ hX'
  refine ⟨Φ ξ, ?_, ?_⟩
  · have h1 := (Φ : F →L[ℝ] E).le_opNorm (ξ - Φ.symm q.2)
    rw [mem_ball_iff_norm, lt_div_iff₀ (by positivity)] at hξ
    rw [mem_ball_iff_norm]
    simp only [map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
    nlinarith [norm_nonneg (ξ - Φ.symm q.2)]
  · rw [Φ.symm_apply_apply, hξX, add_sub_cancel, e.right_inv hXt]

/-- **Centered disc families are carried along changes of coordinates.** Let `e` be a partial
homeomorphism, `C¹` with `C¹` inverse, whose derivatives intertwine `J'` with `J`. If its source
contains the discs of a centered disc family for `J'`, then `e` carries this family to one for `J`.
The directions, which are only parameters, are transformed by a linear isomorphism `Φ`. -/
theorem IsCenteredDiscFamily.transport {J' : F → F →L[ℝ] F} {J : E → E →L[ℝ] E}
    {V : F × F → ℂ → F} {O : Set (F × F)} {ε : ℝ} (h : IsCenteredDiscFamily J' V O ε)
    {e : OpenPartialHomeomorph F E} (he : ContDiffOn ℝ 1 e e.source)
    (he' : ContDiffOn ℝ 1 e.symm e.target)
    (hJ : ∀ x ∈ e.source, ∀ v, fderiv ℝ e x (J' x v) = J (e x) (fderiv ℝ e x v))
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ e.source) (Φ : F ≃L[ℝ] E) :
    IsCenteredDiscFamily J (fun q z ↦ e (V (e.symm q.1, Φ.symm q.2) z))
      (e.target ×ˢ univ ∩ (fun q : E × E ↦ (e.symm q.1, Φ.symm q.2)) ⁻¹' O) ε := by
  set a : E × E → F × F := fun q ↦ (e.symm q.1, Φ.symm q.2)
  have ha : ContDiffOn ℝ 1 a (e.target ×ˢ univ) :=
    (he'.comp contDiffOn_fst fun _ ↦ And.left).prodMk
      (Φ.symm.contDiff.comp contDiff_snd).contDiffOn
  have hfd (q) (hq : q ∈ O) (z) (hz : z ∈ ball (0 : ℂ) ε) :
      fderiv ℝ (fun z ↦ e (V q z)) z = fderiv ℝ e (V q z) ∘L fderiv ℝ (V q) z := by
    have hG := (h.contDiffOn.contDiffAt
      ((h.isOpen.prod isOpen_ball).mem_nhds (show (q, z) ∈ _ from ⟨hq, hz⟩))).differentiableAt
        one_ne_zero
    have hd : DifferentiableAt ℝ (V q) z := hG.comp (f := fun z ↦ (q, z)) z (by fun_prop)
    have hde : DifferentiableAt ℝ e (V q z) := (he.contDiffAt
      (e.open_source.mem_nhds (hV q hq z hz))).differentiableAt one_ne_zero
    exact (hde.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  refine ⟨ha.continuousOn.isOpen_inter_preimage (e.open_target.prod isOpen_univ) h.isOpen, h.pos,
    fun q hq ↦ ?_, ?_, fun q hq z hz ↦ ?_, fun q hq h0 ↦ h.fderiv_ne_zero _ hq.2 ?_,
    fun q hq r hr ↦ ?_⟩
  · have h0 : V (a q) 0 = (a q).1 := h.apply_zero _ hq.2
    rw [h0, e.right_inv hq.1.1]
  · refine he.comp (h.contDiffOn.comp (f := fun q : (E × E) × ℂ ↦ (a q.1, q.2)) ?_ fun q hq ↦
      ⟨hq.1.2, hq.2⟩) fun q hq ↦ hV _ hq.1.2 _ hq.2
    exact (ha.comp contDiffOn_fst fun _ hq ↦ (And.left hq).1).prodMk contDiffOn_snd
  · rw [hfd _ hq.2 z hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← hJ _ (hV _ hq.2 z hz), ← map_add, h.cauchyRiemann _ hq.2 z hz, map_zero]
  · have hmem := hV _ hq.2 0 (mem_ball_self h.pos)
    rw [hfd _ hq.2 0 (mem_ball_self h.pos)] at h0
    ext v
    have hv := e.fderiv_symm_apply_fderiv_apply_of_mem_source hmem
      ((he.contDiffAt (e.open_source.mem_nhds hmem)).differentiableAt one_ne_zero)
      ((he'.contDiffAt (e.open_target.mem_nhds (e.map_source hmem))).differentiableAt one_ne_zero)
      (fderiv ℝ (V (a q)) 0 v)
    rw [← hv, ← ContinuousLinearMap.comp_apply (fderiv ℝ e _), h0]
    simp
  · obtain ⟨c, hc, hev⟩ := h.exists_apply_eq_transport he he' Φ hq.1.1 hq.2 hr
    have h0 : V (a q) 0 = e.symm q.1 := h.apply_zero _ hq.2
    refine ⟨c, hc, ?_⟩
    rw [hfd _ hq.2 0 (mem_ball_self h.pos), h0]
    exact hev

end Transport

/-- **Pseudoholomorphic discs with prescribed centre and varying direction.** Let `E` be a
finite-dimensional real normed space of dimension at least `4`, let `J : E → (E →L[ℝ] E)` be of
class `C³` near `p` with `J(x)² = -1` near `p`, and let `Z ⊆ E` have finite two-dimensional
Hausdorff measure in a ball about `p`. Then there is a centered disc family for `J`, containing a
disc through `p` which meets `Z` in countably many points. -/
theorem exists_isCenteredDiscFamily_and_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : 4 ≤ finrank ℝ E)
    {J : E → E →L[ℝ] E} {p : E} (hJ : ContDiffAt ℝ 3 J p)
    (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v) {Z : Set E} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball p r) ≠ ⊤) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E), IsCenteredDiscFamily J V O ε ∧
      (p, ξ) ∈ O ∧ {z ∈ ball (0 : ℂ) ε | V (p, ξ) z ∈ Z}.Countable := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨n, Φ, J', hΦ, hJ', hJ'0, hJJ', -, r', hr', -, hZ'⟩ :=
    hJ.exists_continuousLinearEquiv_euclideanSpace_and_hausdorffMeasure_ne_top hJJ hr
      zero_le_two hZ
  have hEF := Φ.toLinearEquiv.finrank_eq
  obtain ⟨V, O, ε, ξ, hV, h0, hcount⟩ := exists_isCenteredDiscFamily_and_countable_of_apply_zero
    (by rw [finrank_real_of_complex] at hEF; omega) hJ' hJ'0 hJJ' hr' hZ'
  have hd (x) : HasFDerivAt (fun x ↦ p + Φ x) (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) x :=
    Φ.hasFDerivAt.const_add p
  let e := (Φ.toHomeomorph.trans (Homeomorph.addLeft p)).toOpenPartialHomeomorph
  have he : ⇑e = fun x ↦ p + Φ x := rfl
  have he' : ⇑e.symm = fun y ↦ Φ.symm (-p + y) := rfl
  refine ⟨_, _, ε, Φ ξ, hV.transport (e := e) ?_ ?_ (fun x _ v ↦ ?_) (fun _ _ _ _ ↦ mem_univ _) Φ,
    ⟨⟨mem_univ _, mem_univ _⟩, by simpa [he'] using h0⟩, by simpa [he, he'] using hcount⟩
  · rw [he]
    exact (contDiff_const.add Φ.contDiff).contDiffOn
  · rw [he']
    exact (Φ.symm.contDiff.comp (contDiff_const.add contDiff_id)).contDiffOn
  · rw [he, (hd x).fderiv]
    exact hΦ x v

/-- **Every immersed pseudoholomorphic disc belongs to a centered disc family.** Let `E` be a
finite-dimensional real normed space, and let `u : ℂ → E` be a disc of class `C⁴` near `0`,
immersed at `0`, which is `J`-holomorphic for a structure `J` of class `C⁴` near `u 0` with
`J(x)² = -1` near `u 0`. Then there is a centered disc family for `J` which contains a disc
`z ↦ u (r z)`, for some `r > 0`. -/
theorem exists_isCenteredDiscFamily_and_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E} {u : ℂ → E}
    (hJ : ContDiffAt ℝ 4 J (u 0)) (hJJ : ∀ᶠ x in 𝓝 (u 0), ∀ v, J x (J x v) = -v)
    (hu : ContDiffAt ℝ 4 u 0)
    (hCR : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hu0 : fderiv ℝ u 0 ≠ 0) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E), IsCenteredDiscFamily J V O ε ∧
      (u 0, ξ) ∈ O ∧ ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) ε, V (u 0, ξ) z = u (r * z) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Ω, hΩ, hΩo, hu0Ω⟩ := _root_.eventually_nhds_iff.1 ((hJ.eventually (by simp)).and hJJ)
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 ((hu.eventually (by simp)).and
    (hCR.and (hu.continuousAt.eventually_mem (hΩo.mem_nhds hu0Ω))))
  obtain ⟨n, W, hW, hbij⟩ := exists_euclideanSpace_bijective_coprod
    (ContinuousLinearMap.ext (hΩ _ hu0Ω).2) hCR.self_of_nhds hu0
  -- In the coordinates `e` adapted to the disc, the disc is `z ↦ (z, 0)` and `J` is `i` along it.
  obtain ⟨e, he, h0e, -, heΩ, heC, heC', hstd, -⟩ :=
    exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le hUo hΩo h0U (ℓ := 4) (by norm_num)
      (fun z hz ↦ (hU z hz).1.contDiffWithinAt) (fun x hx ↦ (hΩ x hx).1.contDiffWithinAt)
      (fun z hz ↦ (hU z hz).2.2) (fun z hz ↦ (hΩ _ (hU z hz).2.2).2)
      (fun z hz ↦ (hU z hz).2.1) hW hbij
  have hez (z : ℂ) : e (z, 0) = u z := by rw [he, holomorphicNormalExtension_zero]
  have hds (x) (hx : x ∈ e.source) : DifferentiableAt ℝ e x :=
    (heC.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hdt (x) (hx : x ∈ e.source) : DifferentiableAt ℝ e.symm (e x) :=
    (heC'.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have hsrc := e.open_source.mem_nhds h0e
  -- In these coordinates, there is a family which contains a rescaling of the line `z ↦ (z, 0)`.
  obtain ⟨V, O, ε, ξ, hV, hξO, s, hs, hξV⟩ := exists_isCenteredDiscFamily_and_apply_eq_mk_zero
    (J := e.pullbackEnd J) ((e.contDiffOn_pullbackEnd heC heC' (n := 3)
      (fun x hx ↦ ((hΩ x (heΩ hx)).1.of_le (by norm_num)).contDiffWithinAt)
      (by norm_num)).contDiffAt hsrc)
    (by
      filter_upwards [hsrc] with x hx
      exact e.pullbackEnd_apply_pullbackEnd_apply hx (hds x hx) (hdt x hx)
        (hΩ _ (heΩ (e.map_source hx))).2)
    (((Continuous.prodMk_left (0 : EuclideanSpace ℂ (Fin n))).continuousAt.eventually_mem
      hsrc).mono hstd)
  obtain ⟨O', -, ε', -, -, hξO', hV', hmem⟩ :=
    hV.exists_forall_mem_and_norm_fderiv_sub_lt hξO hsrc one_pos one_pos
  let Φ : (ℂ × EuclideanSpace ℂ (Fin n)) ≃L[ℝ] E := .ofBijective _
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have he0 : e.symm (u 0) = 0 := by rw [← hez, e.left_inv h0e]; rfl
  refine ⟨_, _, ε', Φ ξ, hV'.transport (heC.of_le (by norm_num)) (heC'.of_le (by norm_num))
    (fun x hx v ↦ congr($(e.fderiv_comp_pullbackEnd J hx (hds x hx) (hdt x hx)) v))
    (fun q hq z hz ↦ (hmem q hq z hz).1) Φ, ⟨⟨hez 0 ▸ e.map_source h0e, mem_univ _⟩, ?_⟩, s, hs,
    fun z _ ↦ ?_⟩
  · rwa [mem_preimage, he0, Φ.symm_apply_apply]
  · rw [he0, Φ.symm_apply_apply, hξV, hez]

end TauCeti
