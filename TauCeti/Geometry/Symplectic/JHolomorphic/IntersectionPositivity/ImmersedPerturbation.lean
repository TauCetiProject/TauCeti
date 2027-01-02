/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.DoublePoints
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Geometry.Symplectic.JHolomorphic.Coincidence
import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalPoint
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Perturbation
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.CriticalBranch
import TauCeti.Geometry.Symplectic.JHolomorphic.UniqueContinuation
import TauCeti.Topology.MetricSpace.HausdorffDimension
import TauCeti.Topology.MetricSpace.ImageCoverage
import TauCeti.Topology.Separation.Hausdorff
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Immersed perturbations of critical pseudoholomorphic branches

Let `J` be an almost complex structure of class `C^ℓ`, `4 ≤ ℓ ≤ ∞`, on a real normed space `V` with
`2 < dim V`, written in coordinates, and let `u : ℂ → V` be a `J`-holomorphic disc which is not
constant near `a`; here `a` may be a critical point of `u`. Suppose that the double points of `u` in
a small closed disc about `a` lie in a smaller disc. This file shows that on the closed disc `u` is
a `C¹` limit of `J`-holomorphic discs of class `C^ℓ` which are immersed and have finitely many
double points, all of them in the smaller disc. If `dim V = 4` and `a` is a critical point, the
approximating discs can be chosen to have at least one double point
(`TauCeti.exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem`). If `u` is injective near
`a`, there is no condition on the discs
(`TauCeti.exists_immersed_perturbation_of_cauchyRiemann`). For example, the holomorphic cusp
`z ↦ (z², z³)` is the limit of the nodal curves `z ↦ (z², z³ - v² z)`, whose double point is
`(v, -v)`.

This is the local step from immersed to general simple curves in the adjunction formula
`c₁(u) = χ + A · A - 2 δ(u)` in a four-manifold: near each critical point the curve is replaced by
an immersed perturbation, `δ(u)` is half the sum of the local intersection indices at the ordered
double points of the result, and each critical point contributes a positive amount to it. For a
perturbation `w` the index at a double point `(z, z')` is positive when it is isolated
(`TauCeti.localIndex_pos_of_eventually_eq_sub_of_cauchyRiemann`). For a closed curve the
perturbations near the critical points are glued to the curve in
`TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.SimpleCurve`.

## Proof

Take the family `u_v` of `J`-holomorphic discs with `u_v(a) = u(a)` and `∂ₛu_v(a) = ∂ₛu(a) + v` of
`TauCeti.exists_isCauchyRiemannPerturbation`.

* **Double points stay near `a`.** Near `a`, but not at `a`, the disc `u` is an immersion. So on a
  compact set of pairs with no double points of `u`, small perturbations have no double points
  (`IsCompact.eventually_forall_eq_of_apply_eq`).
* **Most perturbations are immersed.** For fixed `z` the vector `∂ₛu_v(z)` moves at a definite rate
  with `v`, and for fixed `v` it is Lipschitz in `z`. So the parameters `v` for which it vanishes
  for some `z` form a set of Hausdorff dimension at most `2`
  (`TauCeti.dimH_setOf_exists_mem_eq_le`).
* **Critical points produce double points.** If `du(a) = 0`, then `u(z) - u(a) = o(|z - a|)`, while
  the points `u_v(z)` for `‖v‖ < δ` fill a ball about `u(z)` of radius proportional to `δ |z - a|`.
  Hence `u_{v₀}(z₀) = u(a) = u_{v₀}(a)` for some `z₀ ≠ a` and `v₀` as small as desired. This double
  point is isolated (`TauCeti.eventually_apply_fst_ne_apply_snd_of_isCompact`), so its local index
  is positive. An isolated zero of nonzero local index persists
  (`TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero`), so
  there is a double point for all `v` near `v₀`
  (`TauCeti.exists_pos_forall_exists_eq_zero_of_cauchyRiemann`), among which there are immersed
  ones.

## Main results

* `TauCeti.exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem`: immersed pseudoholomorphic
  perturbations of a nonconstant disc whose double points are confined to a smaller disc, with
  double points if the disc is critical in dimension four.
* `TauCeti.exists_immersed_perturbation_of_cauchyRiemann`: the same for an injective disc.

## References

* D. McDuff, *The local behaviour of holomorphic curves in almost complex 4-manifolds*,
  J. Differential Geom. 34 (1991), 143–164.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

/-! ### Perturbations of a nonconstant disc -/

/-- A family of perturbations of a disc `u` which on the ball of radius `r` about `a` takes the
value `u a` only at `a` and is critical at most at `a`. The perturbed discs take values in an open
set `Ω` on which `J` is a complex structure of class `C^ℓ`, `4 ≤ ℓ`. -/
private structure IsNonconstantPerturbation (ℓ : ℕ∞) (J : V → V →L[ℝ] V) (u : ℂ → V) (a : ℂ)
    (r c : ℝ) (Φ : V → ℂ → V) (Ω : Set V) : Prop
    extends IsCauchyRiemannPerturbation J u a r c Φ where
  four_le : (4 : WithTop ℕ∞) ≤ ℓ
  isOpen : IsOpen Ω
  contDiffOn_structure : ContDiffOn ℝ ℓ J Ω
  sq_eq : ∀ x ∈ Ω, ∀ w, J x (J x w) = -w
  mapsTo : ∀ v ∈ ball (0 : V) r, MapsTo (Φ v) (ball a r) Ω
  apply_ne : ∀ z ∈ ball a r, z ≠ a → u z ≠ u a
  fderiv_ne_zero : ∀ z ∈ ball a r, z ≠ a → fderiv ℝ u z ≠ 0

/-- The critical points of a nonconstant pseudoholomorphic disc, and the points with the same value
as the centre, are isolated. -/
private theorem eventually_nhdsNE_apply_ne_and_fderiv_ne_zero [FiniteDimensional ℝ V]
    {u : ℂ → V} {a : ℂ} {R : ℝ} (hR : 0 < R) (hJ : ∀ z ∈ ball a R, ContDiffAt ℝ 1 J (u z))
    (hJJ : ∀ z ∈ ball a R, J (u z) ∘L J (u z) = -ContinuousLinearMap.id ℝ V)
    (hu : ContDiffOn ℝ 1 u (ball a R))
    (hCR : ∀ z ∈ ball a R, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hne : ∃ᶠ z in 𝓝 a, u z ≠ u a) : ∀ᶠ z in 𝓝[≠] a, u z ≠ u a ∧ fderiv ℝ u z ≠ 0 := by
  have ha : a ∈ ball a R := mem_ball_self hR
  have hconn := (convex_ball a R).isPreconnected
  obtain ⟨z₁, hz₁, hz₁R⟩ := (hne.and_eventually (ball_mem_nhds a hR)).exists
  obtain ⟨K, t, ht, hK⟩ := (hJ a ha).exists_lipschitzOnWith
  have hval := setOf_ne_mem_codiscreteWithin_of_cauchyRiemann ⟨K, t, ht, hK⟩ (hJJ a ha)
    isOpen_ball hconn hu hCR ⟨z₁, hz₁R, hz₁⟩
  have hcrit := setOf_fderiv_ne_zero_mem_codiscreteWithin_of_cauchyRiemann_comp isOpen_ball hconn
    hJ hJJ hu hCR ⟨z₁, hz₁R, a, ha, hz₁⟩
  filter_upwards [mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hval a ha,
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hcrit a ha,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hR)] with z h₁ h₂ hzR
  exact ⟨h₁.resolve_right fun h ↦ h hzR, h₂.resolve_right fun h ↦ h hzR⟩

/-- A pseudoholomorphic disc of class `C¹` which is not constant near `a` has a family of
perturbations. -/
private theorem exists_isNonconstantPerturbation [FiniteDimensional ℝ V] {ℓ : ℕ∞} (hℓ : 4 ≤ ℓ)
    {u : ℂ → V} {a : ℂ} (hJ : ∀ᶠ x in 𝓝 (u a), ContDiffAt ℝ ℓ J x)
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 1 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hne : ∃ᶠ z in 𝓝 a, u z ≠ u a) :
    ∃ r > 0, ∃ c > 0, ∃ Φ Ω, IsNonconstantPerturbation ℓ J u a r c Φ Ω := by
  have hℓ' : (4 : WithTop ℕ∞) ≤ ℓ := WithTop.coe_le_coe.2 hℓ
  obtain ⟨Ω, hΩ, hΩo, haΩ⟩ := _root_.eventually_nhds_iff.1 (hJ.and hJJ)
  have hJΩ : ContDiffOn ℝ ℓ J Ω := fun x hx ↦ (hΩ x hx).1.contDiffWithinAt
  -- A ball on which `u` is a `C¹` disc with values in `Ω`.
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hu.eventually (by simp)).and
      (hCR.and (hu.continuousAt.eventually_mem (hΩo.mem_nhds haΩ))))
  have huR : ContDiffOn ℝ 1 u (ball a R) := fun z hz ↦ (hball z hz).1.contDiffWithinAt
  have hCRI (z) (hz : z ∈ ball a R) : fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1) := by
    rw [eq_neg_of_add_eq_zero_left (hball z hz).2.1, map_neg, (hΩ _ (hball z hz).2.2).2,
      neg_neg]
  have huℓ : ContDiffOn ℝ ℓ u (ball a R) := contDiffOn_of_fderiv_apply_I_eq isOpen_ball
    hΩo hJΩ huR (fun z hz ↦ (hball z hz).2.2) (fun z hz ↦ (hΩ _ (hball z hz).2.2).2) hCRI
  obtain ⟨R', hR', hcrit⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
    (eventually_nhdsNE_apply_ne_and_fderiv_ne_zero hR
      (fun z hz ↦ (hΩ _ (hball z hz).2.2).1.of_le (le_trans (by norm_num) hℓ'))
      (fun z hz ↦ ContinuousLinearMap.ext fun v ↦ by simpa using (hΩ _ (hball z hz).2.2).2 v)
      huR hCRI hne))
  obtain ⟨r, hr, c, hc, Φ, hΦ⟩ := exists_isCauchyRiemannPerturbation
    (hJ.self_of_nhds.of_le (le_trans (by norm_num) hℓ')) hJJ
    ((huℓ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).of_le hℓ') hCR
  obtain ⟨δ, hδ, hΦΩ⟩ := hΦ.exists_pos_forall_mem hr (hΩo.mem_nhds haΩ)
  refine ⟨min (min r δ) (min R R'), by positivity, c, hc, Φ, Ω,
    { hΦ.mono ((min_le_left _ _).trans (min_le_left _ _)) with
      four_le := hℓ'
      isOpen := hΩo
      contDiffOn_structure := hJΩ
      sq_eq := fun x hx ↦ (hΩ x hx).2
      mapsTo := fun v hv z hz ↦ hΦΩ v (ball_subset_ball ((min_le_left _ _).trans
        (min_le_right _ _)) hv) z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)
      apply_ne := fun z hz hza ↦ (hcrit z (ball_subset_ball ((min_le_right _ _).trans
        (min_le_right _ _)) hz) hza).1
      fderiv_ne_zero := fun z hz hza ↦ (hcrit z (ball_subset_ball ((min_le_right _ _).trans
        (min_le_right _ _)) hz) hza).2 }⟩

namespace IsNonconstantPerturbation

variable {ℓ : ℕ∞} {u : ℂ → V} {a : ℂ} {r c ρ R : ℝ} {Φ : V → ℂ → V} {Ω : Set V}

private theorem fderiv_apply_I (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω) {v : V}
    (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) :
    fderiv ℝ (Φ v) z I = J (Φ v z) (fderiv ℝ (Φ v) z 1) := by
  rw [eq_neg_of_add_eq_zero_left (h.cauchyRiemann v hv z hz), map_neg,
    h.sq_eq _ (h.mapsTo v hv hz), neg_neg]

/-- By elliptic regularity the perturbed discs are of class `C^ℓ`. -/
private theorem contDiffOn_apply [FiniteDimensional ℝ V]
    (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω) {v : V} (hv : v ∈ ball 0 r) :
    ContDiffOn ℝ ℓ (Φ v) (ball a r) :=
  contDiffOn_of_fderiv_apply_I_eq isOpen_ball h.isOpen h.contDiffOn_structure
    (fun _ hz ↦ ((h.contDiffAt hv hz).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (h.mapsTo v hv) (fun _ hz ↦ h.sq_eq _ (h.mapsTo v hv hz)) fun _ hz ↦ h.fderiv_apply_I hv hz

private theorem injective_fderiv (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω) {v : V}
    (hv : v ∈ ball 0 r) {z : ℂ} (hz : z ∈ ball a r) (h0 : fderiv ℝ (Φ v) z ≠ 0) :
    Injective (fderiv ℝ (Φ v) z) :=
  injective_fderiv_of_cauchyRiemann (h.sq_eq _ (h.mapsTo v hv hz)) (h.cauchyRiemann v hv z hz) h0

/-- If the double points of `u` in a closed ball lie in a smaller ball about the centre, so do those
of every small perturbation. -/
private theorem eventually_mem_of_apply_eq (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hr : 0 < r) (hR : R < r) (hρ : 0 < ρ)
    (hD : ∀ q ∈ (closedBall a R).offDiag, u q.1 = u q.2 → q ∈ ball a ρ ×ˢ ball a ρ) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ q ∈ (closedBall a R).offDiag, Φ v q.1 = Φ v q.2 →
      q ∈ ball a ρ ×ˢ ball a ρ := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  have hu : Φ 0 = u := funext h.zero_apply
  have hsub : closedBall a R ⊆ ball a r := closedBall_subset_ball hR
  have hQ : IsCompact ((closedBall a R ×ˢ closedBall a R) \ (ball a ρ ×ˢ ball a ρ)) :=
    ((isCompact_closedBall a R).prod (isCompact_closedBall a R)).diff
      (isOpen_ball.prod isOpen_ball)
  have hcoin (q : ℂ × ℂ) (hq : q ∈ (closedBall a R ×ˢ closedBall a R) \ (ball a ρ ×ˢ ball a ρ))
      (hq' : Φ 0 q.1 = Φ 0 q.2) : q.1 = q.2 ∧ Injective (fderiv ℝ (Φ 0) q.1) := by
    have heq : q.1 = q.2 := by_contra fun hne ↦
      hq.2 (hD q ⟨hq.1.1, hq.1.2, hne⟩ (by rwa [hu] at hq'))
    refine ⟨heq, h.injective_fderiv h0 (hsub hq.1.1) ?_⟩
    rw [hu]
    refine h.fderiv_ne_zero _ (hsub hq.1.1) fun hqa ↦ hq.2 ?_
    exact ⟨hqa ▸ mem_ball_self hρ, heq ▸ hqa ▸ mem_ball_self hρ⟩
  filter_upwards [hQ.eventually_forall_eq_of_apply_eq (fun q hq ↦
    ⟨h.contDiffAt h0 (hsub hq.1.1), h.contDiffAt h0 (hsub hq.1.2)⟩) one_ne_zero hcoin]
    with v hv q hq hq'
  exact by_contra fun hqρ ↦ hq.2.2 (hv q ⟨⟨hq.1, hq.2.1⟩, hqρ⟩ hq')

/-- Small perturbations are `C¹`-close to `u`. -/
private theorem eventually_norm_sub_lt (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hr : 0 < r) (hR : R < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ z ∈ closedBall a R,
      ‖Φ v z - u z‖ < ε ∧ ‖fderiv ℝ (Φ v) z - fderiv ℝ u z‖ < ε := by
  have hu : Φ 0 = u := funext h.zero_apply
  have hΦ (z) (hz : z ∈ closedBall a R) : ContDiffAt ℝ 1 (uncurry Φ) (0, z) :=
    h.contDiffAt (mem_ball_self hr) (closedBall_subset_ball hR hz)
  have h₀ := (isCompact_closedBall a R).tendstoUniformlyOn_of_continuousAt
    fun z hz ↦ (hΦ z hz).continuousAt
  have h₁ := (isCompact_closedBall a R).tendstoUniformlyOn_of_continuousAt
    (Φ := fun v z ↦ fderiv ℝ (Φ v) z)
    fun z hz ↦ ((hΦ z hz).fderiv_slice (m := 0) (by simp)).continuousAt
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h₀ ε hε,
    Metric.tendstoUniformlyOn_iff.1 h₁ ε hε] with v hv hv' z hz
  rw [← hu, ← dist_eq_norm', ← dist_eq_norm']
  exact ⟨hv z hz, hv' z hz⟩

/-- Arbitrarily close to every perturbation there is an immersed one: the critical points of the
perturbed discs depend on two real parameters, so if `dim V > 2` they are absent for a dense set of
perturbations. -/
private theorem exists_mem_forall_fderiv_ne_zero [FiniteDimensional ℝ V]
    (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hc : 0 < c) (hV : 2 < finrank ℝ V) {O : Set V} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOr : O ⊆ ball 0 r) : ∃ v ∈ O, ∀ z ∈ ball a r, fderiv ℝ (Φ v) z ≠ 0 := by
  have hdim := dimH_setOf_exists_mem_eq_le (f := fun v z ↦ fderiv ℝ (Φ v) z 1) (O := O)
    (K := ball a r) (y := 0) hc
    (fun v hv v' hv' z hz ↦ by
      simpa only [dist_eq_norm] using h.le_norm_fderiv_sub v (hOr hv) v' (hOr hv') z hz)
    fun v hv z hz _ ↦ by
      -- The first derivative of the perturbed disc is itself differentiable.
      have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (Φ v) z 1) z :=
        (((h.contDiffOn_apply (hOr hv)).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) (le_trans (by norm_num) h.four_le)).differentiableAt one_ne_zero |>.clm_apply
            (differentiableAt_const _)
      obtain ⟨L, hL⟩ := hd.hasFDerivAt.isBigO_sub.bound
      exact ⟨L, mem_nhdsWithin_of_mem_nhds (hL.mono fun z' hz' ↦ by
        simpa only [dist_eq_norm] using hz')⟩
  have hlt : dimH (ball a r) < finrank ℝ V := by
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_real_complex]
    exact_mod_cast hV
  obtain ⟨v, hvO, hv⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt hlt)).inter_open_nonempty
    O hO hOne
  exact ⟨v, hvO, fun z hz h0 ↦ hv ⟨hvO, z, hz, by rw [h0, zero_apply]⟩⟩

/-- If `u` is critical at `a`, some arbitrarily small perturbation passes a second time through
`u a`, at a point arbitrarily close to `a`. -/
private theorem exists_apply_eq_center [FiniteDimensional ℝ V]
    (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hc : 0 < c) (hu : fderiv ℝ u a = 0) (hR : 0 < R) (hRr : R ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r) : ∃ z ∈ ball a R, z ≠ a ∧ ∃ v ∈ ball (0 : V) δ, Φ v z = u a := by
  have hr : 0 < r := hR.trans_le hRr
  have hua : DifferentiableAt ℝ u a := by
    have := h.differentiableAt (mem_ball_self hr) (mem_ball_self hr)
    rwa [funext h.zero_apply] at this
  -- As `du(a) = 0`, the value `u z` approaches `u a` faster than linearly.
  have hsmall := hua.hasFDerivAt.isLittleO.bound (show 0 < c * δ / 2 by positivity)
  obtain ⟨z, ⟨hz, hzR⟩, hza⟩ := ((hsmall.and (ball_mem_nhds a hR)).filter_mono
    (nhdsWithin_le_nhds (s := {a}ᶜ)) |>.and self_mem_nhdsWithin).exists
  replace hza : z ≠ a := hza
  simp only [hu, zero_apply, sub_zero] at hz
  have hzr : z ∈ ball a r := ball_subset_ball hRr hzR
  have hza0 : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hsub : closedBall (0 : V) δ ⊆ ball 0 r := closedBall_subset_ball hδr
  refine ⟨z, hzR, hza, ?_⟩
  -- The perturbed values `Φ v z`, for `‖v‖ < δ`, fill the ball of radius `c δ |z - a|` about `u z`.
  have hfill : ball (u z) (c * ‖z - a‖ * δ) ⊆ (fun v ↦ Φ v z) '' ball 0 δ := by
    have hopen : IsOpen ((fun v ↦ Φ v z) '' ball 0 δ) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv' := hsub (ball_subset_closedBall hv)
      have hd := (((h.contDiffAt hv' hzr).comp v (f := fun v ↦ (v, z))
        (contDiffAt_id.prodMk contDiffAt_const))).hasStrictFDerivAt_fderiv one_ne_zero
      have hmap := hd.map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (h.surjective_fderiv hc hv' hzr hza))
      exact hmap ▸ image_mem_map (isOpen_ball.mem_nhds hv)
    have hcont : ContinuousOn (fun v ↦ Φ v z) (closedBall 0 δ) := fun v hv ↦
      ((h.contDiffAt (hsub hv) hzr).continuousAt.comp (f := fun v ↦ (v, z))
        (by fun_prop)).continuousWithinAt
    have := ball_subset_image_of_mul_dist_le hδ (mul_pos hc hza0) (isCompact_closedBall _ _) hcont
      hopen (fun v hv ↦ by
        simpa only [dist_eq_norm, mul_right_comm] using
          h.le_norm_sub v (hsub hv) 0 (mem_ball_self hr) z hzr) (convex_ball _ _).isPreconnected
    simpa only [h.zero_apply] using this
  obtain ⟨v, hv, hvz⟩ := hfill (show u a ∈ _ by
    rw [mem_ball, dist_comm, dist_eq_norm]
    refine hz.trans_lt ?_
    have : 0 < c * ‖z - a‖ * δ := by positivity
    linarith)
  exact ⟨v, hv, hvz⟩

/-- If `dim V = 4`, an isolated double point of a perturbed disc persists for nearby parameters. -/
private theorem eventually_exists_apply_eq (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hV : finrank ℝ V = 4) (hRr : R ≤ r) {v₀ : V} (hv₀ : v₀ ∈ ball 0 r) {q₀ : ℂ × ℂ}
    (hq₀ : q₀ ∈ (ball a R).offDiag) (heq : Φ v₀ q₀.1 = Φ v₀ q₀.2)
    (hiso : ∀ᶠ q in 𝓝[≠] q₀, Φ v₀ q.1 ≠ Φ v₀ q.2) :
    ∀ᶠ v in 𝓝 v₀, ∃ q ∈ (ball a R).offDiag, Φ v q.1 = Φ v q.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hRsub : ball a R ⊆ ball a r := ball_subset_ball hRr
  have hsm {z : ℂ} (hz : z ∈ ball a R) : ContDiffAt ℝ 4 (Φ v₀) z :=
    ((h.contDiffOn_apply hv₀).contDiffAt (isOpen_ball.mem_nhds (hRsub hz))).of_le h.four_le
  have hCR {z : ℂ} (hz : z ∈ ball a R) :
      ∀ᶠ z in 𝓝 z, fderiv ℝ (Φ v₀) z 1 + J (Φ v₀ z) (fderiv ℝ (Φ v₀) z I) = 0 :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun z hz ↦ h.cauchyRiemann v₀ hv₀ z (hRsub hz)
  have hΩ : Ω ∈ 𝓝 (Φ v₀ q₀.1) := h.isOpen.mem_nhds (h.mapsTo v₀ hv₀ (hRsub hq₀.1))
  obtain ⟨s, -, hsW, β, hβ, hpers⟩ := exists_pos_forall_exists_eq_zero_of_cauchyRiemann hV
    ((h.contDiffOn_structure.contDiffAt hΩ).of_le (le_trans (by norm_num) h.four_le))
    (eventually_of_mem hΩ h.sq_eq)
    (hsm hq₀.1) (hCR hq₀.1) (hsm hq₀.2.1) (hCR hq₀.2.1) heq hiso
    (isOpen_ball.offDiag.mem_nhds hq₀)
  have hdiff {v : V} (hv : v ∈ ball 0 r) {q : ℂ × ℂ} (hq : q ∈ closedBall q₀ s) :
      ContinuousAt (fun p : V × ℂ × ℂ ↦ Φ p.1 p.2.1 - Φ p.1 p.2.2) (v, q) :=
    ((h.contDiffAt hv (hRsub (hsW hq).1)).continuousAt.comp (x := (v, q))
      (f := fun p : V × ℂ × ℂ ↦ (p.1, p.2.1)) (by fun_prop)).sub
    ((h.contDiffAt hv (hRsub (hsW hq).2.1)).continuousAt.comp (x := (v, q))
      (f := fun p : V × ℂ × ℂ ↦ (p.1, p.2.2)) (by fun_prop))
  have hclose := Metric.tendstoUniformlyOn_iff.1
    ((isCompact_closedBall q₀ s).tendstoUniformlyOn_of_continuousAt
      (Φ := fun v (q : ℂ × ℂ) ↦ Φ v q.1 - Φ v q.2) (q := v₀) fun q hq ↦ hdiff hv₀ hq) β hβ
  filter_upwards [hclose, isOpen_ball.mem_nhds hv₀] with v hv hvr
  obtain ⟨q, hq, hq0⟩ := hpers (fun q ↦ Φ v q.1 - Φ v q.2)
    (fun q hq ↦ ((hdiff hvr hq).comp (x := q) (f := fun q : ℂ × ℂ ↦ (v, q))
      (by fun_prop)).continuousWithinAt) fun q hq ↦ by simpa only [dist_eq_norm'] using hv q hq
  exact ⟨q, hsW (ball_subset_closedBall hq), sub_eq_zero.1 hq0⟩

/-- **The perturbations of a critical disc have double points.** If `dim V = 4` and `u` is critical
at `a`, then arbitrarily small perturbations, forming a nonempty open set, have double points. -/
private theorem exists_isOpen_forall_exists_apply_eq (h : IsNonconstantPerturbation ℓ J u a r c Φ Ω)
    (hc : 0 < c) (hV : finrank ℝ V = 4) (hu : fderiv ℝ u a = 0) (hρ : 0 < ρ) (hρR : ρ < R)
    (hRr : R < r) (hD : ∀ q ∈ (closedBall a R).offDiag, u q.1 = u q.2 → q ∈ ball a ρ ×ˢ ball a ρ)
    {N : Set V} (hN : N ∈ 𝓝 0) :
    ∃ O ⊆ N, IsOpen O ∧ O.Nonempty ∧ ∀ v ∈ O, ∃ q ∈ (closedBall a R).offDiag,
      Φ v q.1 = Φ v q.2 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  have hR := hρ.trans hρR
  have hr := hR.trans hRr
  have hRsub : ball a R ⊆ ball a r := ball_subset_ball hRr.le
  -- A perturbation `v₀` through `u a` at `a` and at `z₀ ≠ a`, with double points close to `a`.
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hN
    (ball_mem_nhds 0 hr)) (h.eventually_mem_of_apply_eq hr hRr hρ hD))
  obtain ⟨z₀, hz₀, hz₀a, v₀, hv₀, hv₀z⟩ := h.exists_apply_eq_center hc hu hR hRr.le
    (δ := min δ (r / 2)) (by positivity) ((min_le_right _ _).trans_lt (half_lt_self hr))
  replace hv₀ : v₀ ∈ ball 0 δ := ball_subset_ball (min_le_left _ _) hv₀
  obtain ⟨⟨-, hv₀r⟩, hv₀D⟩ := hδN hv₀
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    exact h.apply_ne z₀ (hRsub hz₀) hz₀a (by rw [← h.zero_apply z₀, hv₀z])
  have hjet : fderiv ℝ (Φ v₀) a ≠ 0 := fun h0 ↦ hv₀0 (by
    simpa [h0, hu] using (h.fderiv_center_one v₀ hv₀r).symm)
  -- This double point is isolated, so it persists.
  have hiso : ∀ᶠ q in 𝓝[≠] (a, z₀), Φ v₀ q.1 ≠ Φ v₀ q.2 := by
    refine eventually_apply_fst_ne_apply_snd_of_isCompact (J := J) (K := closedBall a ρ)
      isOpen_ball (convex_ball a R).isPreconnected h.isOpen
      (((h.contDiffOn_apply hv₀r).mono hRsub).of_le (le_trans (by norm_num) h.four_le))
      (h.contDiffOn_structure.of_le (le_trans (by norm_num) h.four_le))
      ((h.mapsTo v₀ hv₀r).mono_left hRsub)
      (fun z hz ↦ h.sq_eq _ (h.mapsTo v₀ hv₀r (hRsub hz)))
      (fun z hz ↦ h.cauchyRiemann v₀ hv₀r z (hRsub hz)) (isCompact_closedBall _ _)
      (closedBall_subset_ball hρR) (fun q hq hq' ↦ ?_)
      ⟨mem_ball_self hR, hz₀, hz₀a.symm⟩ hjet
    exact prod_mono ball_subset_closedBall ball_subset_closedBall
      (hv₀D q (offDiag_mono ball_subset_closedBall hq) hq')
  have hO := h.eventually_exists_apply_eq hV hRr.le hv₀r (q₀ := (a, z₀))
    ⟨mem_ball_self hR, hz₀, hz₀a.symm⟩ ((h.apply_center v₀ hv₀r).trans hv₀z.symm) hiso
  refine ⟨interior {v | ∃ q ∈ (ball a R).offDiag, Φ v q.1 = Φ v q.2} ∩ ball 0 δ,
    fun v hv ↦ (hδN hv.2).1.1, isOpen_interior.inter isOpen_ball,
    ⟨v₀, mem_interior_iff_mem_nhds.2 hO, hv₀⟩, fun v hv ↦ ?_⟩
  obtain ⟨q, hq, hq'⟩ := interior_subset hv.1
  exact ⟨q, offDiag_mono ball_subset_closedBall hq, hq'⟩

end IsNonconstantPerturbation

/-! ### Immersed perturbations -/

/-- **Immersed perturbations of critical pseudoholomorphic branches with double points.** Let `J` be
a field of endomorphisms of a real normed space `V` of finite dimension greater than two, of class
`C^ℓ` near `u(a)`, `4 ≤ ℓ ≤ ∞`, and with `J² = -1` there, and let `u` be a `J`-holomorphic disc of
class `C¹` near `a` which is not constant near `a`; its derivative may vanish at `a`. Let `R` be
small, and suppose that the double points of `u` in the closed ball of radius `R` about `a` lie in
a smaller ball of radius `ρ`, that is, that no point of the annulus between them has the same value
as another point of the closed ball. Then there are immersed `J`-holomorphic discs `w` of class
`C^ℓ` with `w(a) = u(a)`, arbitrarily `C¹`-close to `u` on the closed ball, whose double points
there are finitely many and lie in the ball of radius `ρ`.

If `V` has dimension four and `u` is critical at `a`, these discs can be chosen to have a double
point. -/
theorem exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem (hV : 2 < finrank ℝ V) {ℓ : ℕ∞}
    (hℓ : 4 ≤ ℓ) {u : ℂ → V} {a : ℂ} (hJ : ∀ᶠ x in 𝓝 (u a), ContDiffAt ℝ ℓ J x)
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v)
    (hu : ContDiffAt ℝ 1 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hne : ∃ᶠ z in 𝓝 a, u z ≠ u a) :
    ∃ r > 0, ∀ ρ > 0, ∀ R, ρ < R → R < r →
      (∀ q ∈ (closedBall a R).offDiag, u q.1 = u q.2 → q ∈ ball a ρ ×ˢ ball a ρ) →
      ∀ ε > 0, ∃ w : ℂ → V,
        ContDiffOn ℝ ℓ w (ball a r) ∧ w a = u a ∧
        (∀ z ∈ ball a r, fderiv ℝ w z 1 + J (w z) (fderiv ℝ w z I) = 0) ∧
        (∀ z ∈ ball a r, Injective (fderiv ℝ w z)) ∧
        (∀ z ∈ closedBall a R, ‖w z - u z‖ < ε ∧ ‖fderiv ℝ w z - fderiv ℝ u z‖ < ε) ∧
        (∀ q ∈ (closedBall a R).offDiag, w q.1 = w q.2 → q ∈ ball a ρ ×ˢ ball a ρ) ∧
        {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Finite ∧
        (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
          {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Nonempty) := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by lia)
  obtain ⟨r, hr, c, hc, Φ, Ω, h⟩ := exists_isNonconstantPerturbation hℓ hJ hJJ hu hCR hne
  refine ⟨r, hr, fun ρ hρ R hρR hRr hD ε hε ↦ ?_⟩
  -- The perturbations which are close to `u` and have double points only in the smaller ball.
  have hN := Filter.inter_mem (ball_mem_nhds (0 : V) hr) (Filter.inter_mem
    (h.eventually_norm_sub_lt hr hRr hε) (h.eventually_mem_of_apply_eq hr hRr hρ hD))
  -- An open set of them, consisting of perturbations with double points if `u` is critical at `a`.
  obtain ⟨O, hON, hO, hOne, hOD⟩ : ∃ O ⊆ ball (0 : V) r ∩ _, IsOpen O ∧ O.Nonempty ∧
      (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
        ∀ v ∈ O, ∃ q ∈ (closedBall a R).offDiag, Φ v q.1 = Φ v q.2) := by
    by_cases hcrit : finrank ℝ V = 4 ∧ fderiv ℝ u a = 0
    · obtain ⟨O, hON, hO, hOne, hOD⟩ :=
        h.exists_isOpen_forall_exists_apply_eq hc hcrit.1 hcrit.2 hρ hρR hRr hD hN
      exact ⟨O, hON, hO, hOne, fun _ _ ↦ hOD⟩
    · exact ⟨interior _, interior_subset, isOpen_interior, ⟨0, mem_interior_iff_mem_nhds.2 hN⟩,
        fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hcrit⟩
  obtain ⟨v, hvO, himm⟩ := h.exists_mem_forall_fderiv_ne_zero hc hV hO hOne
    fun v hv ↦ (hON hv).1
  obtain ⟨hvr, hvu, hvD⟩ := hON hvO
  have hsub : closedBall a R ⊆ ball a r := closedBall_subset_ball hRr
  have himm' (z) (hz : z ∈ ball a r) : Injective (fderiv ℝ (Φ v) z) :=
    h.injective_fderiv hvr hz (himm z hz)
  have hsm := h.contDiffOn_apply hvr
  refine ⟨Φ v, hsm, h.apply_center v hvr, h.cauchyRiemann v hvr, himm', hvu, hvD, ?_,
    fun h₁ h₂ ↦ hOD h₁ h₂ v hvO⟩
  -- The double points form a compact set of coincidences in the open set of pairs `z ≠ z'`.
  have hcomp := (isCompact_closedBall a R).isCompact_doublePoints (u := Φ v)
    (fun z hz ↦ (hsm.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).of_le
      (le_trans (by norm_num) h.four_le))
    fun z hz ↦ himm' z (hsub hz)
  have heq : {q ∈ (closedBall a R).offDiag | Φ v q.1 = Φ v q.2} =
      {q ∈ (ball a R).offDiag | Φ v q.1 = Φ v q.2} := by
    refine Subset.antisymm (fun q hq ↦ ⟨?_, hq.2⟩)
      fun q hq ↦ ⟨offDiag_mono ball_subset_closedBall hq.1, hq.2⟩
    have hq' := prod_mono (ball_subset_ball hρR.le) (ball_subset_ball hρR.le) (hvD q hq.1 hq.2)
    exact ⟨hq'.1, hq'.2, hq.1.2.2⟩
  have hball : ball a R ⊆ ball a r := ball_subset_ball hRr.le
  rw [heq] at hcomp ⊢
  exact finite_setOf_apply_eq_of_isCompact (J := J) isOpen_ball h.isOpen
    (hsm.of_le (le_trans (by norm_num) h.four_le))
    (h.contDiffOn_structure.of_le (le_trans (by norm_num) h.four_le)) (h.mapsTo v hvr)
    (fun z hz ↦ h.sq_eq _ (h.mapsTo v hvr hz)) (h.cauchyRiemann v hvr) isOpen_ball
    (hsm.of_le (le_trans (by norm_num) h.four_le)) (h.cauchyRiemann v hvr)
    isOpen_ball.offDiag
    (fun q hq ↦ ⟨hball hq.1, hball hq.2.1⟩) hcomp fun q hq _ ↦ himm _ (hball hq.1)

/-- **Immersed perturbations of critical pseudoholomorphic branches.** Let `J` be a field of
endomorphisms of a real normed space `V` of finite dimension greater than two, of class `C^ℓ` near
`u(a)`, `4 ≤ ℓ ≤ ∞`, and with `J² = -1` there, and let `u` be a `J`-holomorphic disc of class `C¹`
near `a` which is injective near `a`; its derivative may vanish at `a`. Then on some ball of radius
`r` about `a` there are immersed `J`-holomorphic discs `w` of class `C^ℓ` with `w(a) = u(a)`,
arbitrarily `C¹`-close to `u` on each smaller closed ball, whose double points in this closed ball
are finitely many and arbitrarily close to `a`.

If `V` has dimension four and `u` is critical at `a`, these discs can be chosen to have a double
point: the critical point of `u` contributes to the number of double points of its immersed
perturbations, although `u` itself has no double points near `a`. -/
theorem exists_immersed_perturbation_of_cauchyRiemann (hV : 2 < finrank ℝ V) {ℓ : ℕ∞}
    (hℓ : 4 ≤ ℓ) {u : ℂ → V} {a : ℂ} (hJ : ∀ᶠ x in 𝓝 (u a), ContDiffAt ℝ ℓ J x)
    (hJJ : ∀ᶠ x in 𝓝 (u a), ∀ v, J x (J x v) = -v)
    (hu : ContDiffAt ℝ 1 u a)
    (hCR : ∀ᶠ z in 𝓝 a, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (hinj : ∃ s ∈ 𝓝 a, InjOn u s) :
    ∃ r > 0, ∀ R ∈ Ioo 0 r, ∀ ε > 0, ∃ w : ℂ → V,
      ContDiffOn ℝ ℓ w (ball a r) ∧ w a = u a ∧
      (∀ z ∈ ball a r, fderiv ℝ w z 1 + J (w z) (fderiv ℝ w z I) = 0) ∧
      (∀ z ∈ ball a r, Injective (fderiv ℝ w z)) ∧
      (∀ z ∈ closedBall a R, ‖w z - u z‖ < ε ∧ ‖fderiv ℝ w z - fderiv ℝ u z‖ < ε) ∧
      (∀ q ∈ (closedBall a R).offDiag, w q.1 = w q.2 → q ∈ ball a ε ×ˢ ball a ε) ∧
      {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Finite ∧
      (finrank ℝ V = 4 → fderiv ℝ u a = 0 →
        {q ∈ (closedBall a R).offDiag | w q.1 = w q.2}.Nonempty) := by
  -- An injective disc is not constant near `a`.
  obtain ⟨s, hs, hinj⟩ := hinj
  have hne : ∃ᶠ z in 𝓝 a, u z ≠ u a :=
    (((eventually_mem_nhdsWithin (a := a) (s := {a}ᶜ)).and (mem_nhdsWithin_of_mem_nhds hs)).mono
      fun z hz h ↦ hz.1 (hinj hz.2 (mem_of_mem_nhds hs) h)).frequently.filter_mono
        nhdsWithin_le_nhds
  obtain ⟨r, hr, h⟩ := exists_immersed_perturbation_of_cauchyRiemann_of_forall_mem hV hℓ hJ hJJ hu
    hCR hne
  obtain ⟨r', hr', hs⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨min r r', lt_min hr hr', fun R hR ε hε ↦ ?_⟩
  have hRs : closedBall a R ⊆ s :=
    (closedBall_subset_ball (hR.2.trans_le (min_le_right _ _))).trans hs
  obtain ⟨w, hw, hwa, hwCR, himm, hclose, hD, hfin⟩ := h (min ε (R / 2))
    (lt_min hε (half_pos hR.1)) R ((min_le_right _ _).trans_lt (half_lt_self hR.1))
    (hR.2.trans_le (min_le_left _ _))
    (fun q hq hq' ↦ absurd (hinj (hRs hq.1) (hRs hq.2.1) hq') hq.2.2) ε hε
  have hsub : ball a (min r r') ⊆ ball a r := ball_subset_ball (min_le_left _ _)
  exact ⟨w, hw.mono hsub, hwa, fun z hz ↦ hwCR z (hsub hz), fun z hz ↦ himm z (hsub hz), hclose,
    fun q hq hq' ↦ prod_mono (ball_subset_ball (min_le_left _ _))
      (ball_subset_ball (min_le_left _ _)) (hD q hq hq'), hfin⟩

end TauCeti
