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

## Main definitions

* `TauCeti.IsCenteredDiscFamily`: a family of `J`-holomorphic discs with prescribed centres and
  varying directions.

## Main results

* `TauCeti.exists_isCenteredDiscFamily_and_countable`: existence of such a family near a point, with
  a disc through this point which meets a set of finite area countably often.
* `TauCeti.IsCenteredDiscFamily.transport`: an affine isomorphism intertwining two almost complex
  structures carries centered disc families for one to centered disc families for the other.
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
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨δ, hδ, ε₀, hε₀, V, hfam, hV, hjet, hVC⟩ :=
    hJ.exists_pos_exists_isNearLinearDiscFamily_and_contDiffOn hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  obtain ⟨ε, hεε₀, -, ξ, hξ, hξ0, hcount, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂, -⟩ :=
    hfam.exists_ne_zero_forall_norm_le_of_mem hF hε₀ hr hZ
  have hε : 0 < ε := by linarith
  set G : (F × F) × ℂ → F := fun q ↦ V q.1.1 q.1.2 q.2
  set B : Set (F × F) := ball 0 δ ×ˢ ball 0 1
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  have hGC (q) (hq : q ∈ B ×ˢ ball (0 : ℂ) ε₀) : ContDiffAt ℝ 1 G q :=
    hVC.contDiffAt ((hB.prod isOpen_ball).mem_nhds hq)
  have h0 (q) (hq : q ∈ B) : ContDiffAt ℝ 1 G (q, 0) := hGC _ ⟨hq, mem_ball_self hε₀⟩
  -- The derivatives of the discs at their centres depend continuously on the parameter.
  have hcont : ContinuousOn (fun q : F × F ↦ fderiv ℝ (V q.1 q.2) 0) B :=
    (hVC.continuousOn_fderiv_slice_right (f := fun q : F × F ↦ V q.1 q.2)
      (hB.prod isOpen_ball)).comp (f := fun q : F × F ↦ (q, (0 : ℂ))) (by fun_prop)
        fun q hq ↦ ⟨hq, mem_ball_self hε₀⟩
  have hmem : (0, ξ) ∈ B := ⟨mem_ball_self hδ, mem_ball_zero_iff.2 hξ⟩
  have hsub := ball_subset_ball (x := (0 : ℂ)) hεε₀
  refine ⟨fun q ↦ V q.1 q.2, B ∩ {q | fderiv ℝ (V q.1 q.2) 0 ≠ 0}, ε, ξ,
    ⟨hcont.isOpen_inter_preimage hB isOpen_compl_singleton, hε,
      fun q hq ↦ (hV q.1 hq.1.1 q.2 (mem_ball_zero_iff.1 hq.1.2).le).2.1,
      hVC.mono (prod_mono inter_subset_left hsub),
      fun q hq z hz ↦ (hV q.1 hq.1.1 q.2 (mem_ball_zero_iff.1 hq.1.2).le).2.2.2 z (hsub hz),
      fun q hq ↦ hq.2, fun q hq r hr ↦ exists_pos_eventually_exists_apply_eq
        (V := fun q ↦ V q.1 q.2) hε₀ (fun x hx ξ hξ ↦ (hV x hx ξ hξ).2.1) hjet hq.1
        (h0 q hq.1) hr⟩, ⟨hmem, fun h ↦ hξ0 ?_⟩, hcount⟩
  -- The derivative of the disc `V 0 ξ` in the direction `1` is `ξ`.
  have h1 := (hV 0 (mem_ball_self hδ) ξ hξ.le).2.2.1
  rw [h, standardFrame_self (ContinuousLinearMap.ext fun v ↦ by simp [hJ0, smul_smul])] at h1
  simpa using h1.symm

end InnerProduct

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Centered disc families are carried along affine isomorphisms.** If the affine isomorphism
`x ↦ p + Φ x` intertwines `J'` with `J`, it carries a centered disc family for `J'` to one for `J`,
with the centres and the directions transformed accordingly. -/
theorem IsCenteredDiscFamily.transport {J' : F → F →L[ℝ] F} {J : E → E →L[ℝ] E}
    {V : F × F → ℂ → F} {O : Set (F × F)} {ε : ℝ} (h : IsCenteredDiscFamily J' V O ε)
    (Φ : F ≃L[ℝ] E) (p : E) (hJ : ∀ x v, Φ (J' x v) = J (p + Φ x) (Φ v)) :
    IsCenteredDiscFamily J (fun q z ↦ p + Φ (V (Φ.symm (q.1 - p), Φ.symm q.2) z))
      ((fun q : E × E ↦ (Φ.symm (q.1 - p), Φ.symm q.2)) ⁻¹' O) ε := by
  set a : E × E → F × F := fun q ↦ (Φ.symm (q.1 - p), Φ.symm q.2)
  have ha : Continuous a := by fun_prop
  have hnhds (q) (hq : q ∈ O ×ˢ ball (0 : ℂ) ε) := (h.isOpen.prod isOpen_ball).mem_nhds hq
  have hfd (q) (hq : a q ∈ O) (z) (hz : z ∈ ball (0 : ℂ) ε) :
      fderiv ℝ (fun z ↦ p + Φ (V (a q) z)) z = (Φ : F →L[ℝ] E) ∘L fderiv ℝ (V (a q)) z := by
    have hG := (h.contDiffOn.contDiffAt (hnhds (a q, z) ⟨hq, hz⟩)).differentiableAt one_ne_zero
    have hd : DifferentiableAt ℝ (V (a q)) z :=
      hG.comp (f := fun z ↦ (a q, z)) z (by fun_prop)
    exact ((Φ.hasFDerivAt.comp z hd.hasFDerivAt).const_add p).fderiv
  refine ⟨h.isOpen.preimage ha, h.pos, fun q hq ↦ ?_, ?_,
    fun q hq z hz ↦ ?_, fun q hq h0 ↦ h.fderiv_ne_zero _ hq ?_, fun q hq r hr ↦ ?_⟩
  · have h0 : V (a q) 0 = (a q).1 := h.apply_zero _ hq
    rw [h0, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  · exact contDiffOn_const.add (Φ.contDiff.comp_contDiffOn (h.contDiffOn.comp
      (f := fun q : (E × E) × ℂ ↦ (a q.1, q.2)) (by fun_prop) fun q hq ↦ hq))
  · rw [hfd q hq z hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [← hJ, ← map_add, h.cauchyRiemann _ hq z hz, map_zero]
  · rw [hfd q hq 0 (mem_ball_self h.pos)] at h0
    ext v
    simpa using congr($h0 v)
  · obtain ⟨c, hc, hev⟩ := h.exists_apply_eq _ hq (r / (‖(Φ : F →L[ℝ] E)‖ + 1)) (by positivity)
    have ht : Tendsto (fun x : E × ℂ ↦ (Φ.symm (x.1 - p), x.2)) (𝓝 (q.1, 0)) (𝓝 ((a q).1, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    refine ⟨c / (‖(Φ.symm : E →L[ℝ] F)‖ + 1), by positivity, ?_⟩
    filter_upwards [ht.eventually hev] with x hx hz X hX
    have hX' : ‖Φ.symm X - fderiv ℝ (V (a q)) 0 x.2‖ ≤ c * ‖x.2‖ := by
      have h1 := (Φ.symm : E →L[ℝ] F).le_opNorm (X - Φ (fderiv ℝ (V (a q)) 0 x.2))
      rw [hfd q hq 0 (mem_ball_self h.pos), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hX
      simp only [map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.comp_apply] at h1 hX
      nlinarith [norm_nonneg (X - Φ (fderiv ℝ (V (a q)) 0 x.2))]
    obtain ⟨ξ, hξ, hξX⟩ := hx hz (Φ.symm X) hX'
    refine ⟨Φ ξ, ?_, ?_⟩
    · have h1 := (Φ : F →L[ℝ] E).le_opNorm (ξ - Φ.symm q.2)
      rw [mem_ball_iff_norm, lt_div_iff₀ (by positivity)] at hξ
      rw [mem_ball_iff_norm]
      simp only [map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        at h1
      nlinarith [norm_nonneg (ξ - Φ.symm q.2)]
    · simp only [ContinuousLinearEquiv.symm_apply_apply, hξX, map_add,
        ContinuousLinearEquiv.apply_symm_apply]
      abel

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
  refine ⟨_, _, ε, Φ ξ, hV.transport Φ p hΦ, by simpa using h0, ?_⟩
  simpa using hcount

end TauCeti
