/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The exponential map with a variable base point

Consider the exponential map with a variable base point, `(x, v) ↦ (x, exp_x v)`, from the
tangent bundle `TM` to `M × M`. It is smooth on the open set of tangent vectors in the natural
domain of the exponential map. At the zero vector `0_p` of `T_p M`, the tangent space of `TM`
splits as `T_p M × T_p M` (the horizontal and vertical summands of
`TauCeti.Bundle.zeroSectionTangentEquiv`), and in this splitting the differential of the map is
`(u, v) ↦ (u, u + v)`: the zero section goes to the diagonal, and the fibre over `p` is sent
through `exp_p`, whose differential at the origin is the identity. This differential is
invertible, and the map is a local diffeomorphism at `0_p`.
At a vector `v` in the domain of `exp_q`, the map is a local diffeomorphism at `⟨q, v⟩` exactly
when its restriction `exp_q` to the fibre over `q` is one at `v`. Hence on a tube of tangent balls
of radius `r` over a set `W` of points `q` at which `exp_q` is an injective local diffeomorphism on
the ball, the map is an injective local diffeomorphism, and for open `W` its image is open.
The local diffeomorphism statements at one vector are those for the Levi-Civita connection in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.VariableBase`.

## Main results

* `TauCeti.Manifold.contMDiffOn_prodMk_proj_riemannianExp`: the map `(x, v) ↦ (x, exp_x v)` is
  smooth where the exponential map is defined.
* `TauCeti.Manifold.mfderiv_prodMk_proj_riemannianExp_zeroSection_apply`: the differential of
  `(x, v) ↦ (x, exp_x v)` at a zero vector is `(u, v) ↦ (u, u + v)`.
* `TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection`: the
  variable-base inverse function theorem, `(x, v) ↦ (x, exp_x v)` is a local diffeomorphism at
  every zero vector.
* `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_prodMk`: where `(x, v) ↦ (x, exp_x v)`
  is a local diffeomorphism, so is `exp_q` on the fibre.
* `TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp`,
  `TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_iff`: conversely, where `exp_q`
  is a local diffeomorphism, so is `(x, v) ↦ (x, exp_x v)`.
* `TauCeti.Manifold.isLocalDiffeomorphOn_prodMk_proj_riemannianExp`,
  `TauCeti.Manifold.injOn_prodMk_proj_riemannianExp`: on the tube of tangent vectors of norm less
  than `r` over a set `W` of points `q` at which `exp_q` is an injective local diffeomorphism on the
  tangent ball of radius `r`, so is `(x, v) ↦ (x, exp_x v)`.
* `TauCeti.Manifold.isOpen_setOf_mem_riemannianExp_image_ball`: for such an open `W`, the pairs
  `(x, y)` with `x ∈ W` and `y ∈ exp_x '' B(0, r)` form an open subset of `M × M`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Theorem 3.7 (totally normal
  neighbourhoods), whose proof applies the inverse function theorem to the same map.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6
  (uniformly normal neighbourhoods).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Set Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The map `(x, v) ↦ (x, exp_x v)` is smooth on the open subset of the tangent bundle where the
exponential map is naturally defined. -/
theorem contMDiffOn_prodMk_proj_riemannianExp :
    ContMDiffOn I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd))
      {z | z.snd ∈ expDomain I M z.proj} :=
  (Bundle.contMDiff_proj (TangentSpace I)).contMDiffOn.prodMk
    contMDiffOn_riemannianExp_tangentBundle

/-- **The differential of `(x, v) ↦ (x, exp_x v)` at a zero vector.** In the splitting of the
tangent space of `TM` at `0_p` into horizontal and vertical parts, it sends `(u, v)` to
`(u, u + v)`. -/
theorem mfderiv_prodMk_proj_riemannianExp_zeroSection_apply (p : M) (u v : TangentSpace I p) :
    mfderiv I.tangent (I.prod I)
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd))
      (zeroSection E (TangentSpace I) p)
      ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) p).symm (u, v)) = (u, u + v) := by
  set F := fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)
  have hFd : MDifferentiableAt I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p) :=
    ((contMDiffOn_prodMk_proj_riemannianExp _ (zero_mem_expDomain p)).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds (zero_mem_expDomain p))).mdifferentiableAt
      (by simp)
  -- Split `(u, v)` into the differential of the zero section at `u` and the velocity of the
  -- fibre line `t ↦ t • v`, and compute the differential of `F` on each summand.
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add]
  have h1 : mfderiv I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p)
      (mfderiv I I.tangent (zeroSection E (TangentSpace I)) p u) = (u, u) := by
    have h := mfderiv_comp_apply p hFd (mdifferentiableAt_zeroSection ℝ _) u
    have hfun : F ∘ zeroSection E (TangentSpace I) = fun x : M ↦ (id x, id x) := by
      funext x
      simp [F, zeroSection]
    rw [hfun, mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id, mfderiv_id] at h
    exact h.symm.trans (ContinuousLinearMap.prod_apply _ _ u)
  have h2 : mfderiv I.tangent (I.prod I) F (zeroSection E (TangentSpace I) p)
      ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) p).symm (0, v)) = (0, v) := by
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    let line : ℝ → TangentBundle I M := fun t ↦ ⟨p, t • v⟩
    have hl : ContMDiff 𝓘(ℝ) I.tangent 1 line :=
      contMDiff_id.smul_totalSpace (contMDiff_const (c := (⟨p, v⟩ : TangentBundle I M)))
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hFd (hl.mdifferentiableAt one_ne_zero)
      (by simp [line, zeroSection]) (1 : ℝ)
    have hexp := (contMDiffAt_riemannianExp_smul_zero p v).mdifferentiableAt (by simp)
    have hfun : F ∘ line = fun t ↦ (p, riemannianExp I M p (t • v)) := rfl
    rw [hfun, mfderiv_prodMk mdifferentiableAt_const hexp, mfderiv_const] at h
    have hv := curveVelocity_riemannianExp_smul_zero p v
    rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ] at hv
    exact h.symm.trans ((ContinuousLinearMap.prod_apply _ _ 1).trans
      (Prod.ext (zero_apply 1) hv))
  rw [h1, h2]
  exact (Prod.mk_add_mk u 0 u v).trans (congrArg (·, u + v) (add_zero u))

/-- **The variable-base inverse function theorem.** The map `(x, v) ↦ (x, exp_x v)` from the
tangent bundle to `M × M` is a local diffeomorphism at every zero vector. -/
theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (p : M) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd))
      (zeroSection E (TangentSpace I) p) := by
  simp only [riemannianExp_eq_exp_leviCivitaConnection]
  exact (leviCivitaConnection I M).isLocalDiffeomorphAt_prodMk_proj_exp_zero (n := ⊤) le_top p

/-- At `v ∈ expDomain I M q`, the map `(x, v) ↦ (x, exp_x v)` is a local diffeomorphism at
`⟨q, v⟩` exactly when `exp_q` is one at `v`. -/
theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp_iff {q : M} {v : TangentSpace I q}
    (hv : v ∈ expDomain I M q) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
        (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ⟨q, v⟩ ↔
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) v := by
  have hv' : v ∈ (leviCivitaConnection I M).expDomain q := by
    rwa [← expDomain_eq_expDomain_leviCivitaConnection]
  have hF : (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) =
      fun z ↦ (z.proj, (leviCivitaConnection I M).exp z.proj z.snd) := by
    simp only [riemannianExp_eq_exp_leviCivitaConnection]
  rw [hF]
  refine ((leviCivitaConnection I M).isLocalDiffeomorphAt_prodMk_proj_exp_iff (n := ⊤) le_top
    hv').trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_riemannianExp q)
      (isOpen_expDomain q) hv BoundarylessManifold.isInteriorPoint (by simp) (fun w w' hw ↦ ?_) rfl
    exact h.injective ((mfderiv_riemannianExp_eq_mfderivExp hv w).symm.trans
      (hw.trans (mfderiv_riemannianExp_eq_mfderivExp hv w')))
  · obtain ⟨A, hA⟩ := h.isInvertible_mfderiv (by simp)
    exact ⟨A, ContinuousLinearMap.ext fun w ↦
      (DFunLike.congr_fun hA w).trans (mfderiv_riemannianExp_eq_mfderivExp hv w)⟩

/-- Where `(x, v) ↦ (x, exp_x v)` is a local diffeomorphism, so is its restriction `exp_q` to the
fibre over `q`. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_prodMk {q : M} {v : TangentSpace I q}
    (hv : v ∈ expDomain I M q)
    (h : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ⟨q, v⟩) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) v :=
  (isLocalDiffeomorphAt_prodMk_proj_riemannianExp_iff hv).1 h

/-- Where `exp_q` is a local diffeomorphism at `v ∈ expDomain I M q`, so is
`(x, v) ↦ (x, exp_x v)` at `⟨q, v⟩`. This is the converse of
`isLocalDiffeomorphAt_riemannianExp_of_prodMk`. -/
theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp {q : M} {v : TangentSpace I q}
    (hv : v ∈ expDomain I M q)
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) v) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ⟨q, v⟩ :=
  (isLocalDiffeomorphAt_prodMk_proj_riemannianExp_iff hv).2 h

variable {W : Set M} {r : ℝ}

/-- On the tube of tangent vectors of norm less than `r` over a set `W` of points `q` at which the
tangent ball of radius `r` lies in the domain of `exp_q` and `exp_q` is a local diffeomorphism on
it, the map `(x, v) ↦ (x, exp_x v)` is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_prodMk_proj_riemannianExp
    (hsub : ∀ q ∈ W, Metric.ball 0 r ⊆ expDomain I M q)
    (hloc : ∀ q ∈ W,
      IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) (Metric.ball 0 r)) :
    IsLocalDiffeomorphOn I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd))
      {z | z.proj ∈ W ∧ ‖z.snd‖ < r} := by
  rintro ⟨⟨q, v⟩, hq, hv⟩
  have hvr : v ∈ Metric.ball 0 r := mem_ball_zero_iff.2 hv
  exact isLocalDiffeomorphAt_prodMk_proj_riemannianExp (hsub q hq hvr) (hloc q hq ⟨v, hvr⟩)

omit [I.Boundaryless] [T2Space M] in
/-- On the tube of tangent vectors of norm less than `r` over a set `W` of points `q` at which
`exp_q` is injective on the tangent ball of radius `r`, the map `(x, v) ↦ (x, exp_x v)` is
injective. -/
theorem injOn_prodMk_proj_riemannianExp
    (hW : ∀ q ∈ W, InjOn (riemannianExp I M q) (Metric.ball 0 r)) :
    InjOn (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd))
      {z | z.proj ∈ W ∧ ‖z.snd‖ < r} := by
  rintro ⟨q, v⟩ ⟨hq, hv⟩ ⟨q', v'⟩ ⟨-, hv'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact congrArg (TotalSpace.mk q) (hW q hq (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hv') h)

omit [I.Boundaryless] [T2Space M] in
/-- The image of the tube of tangent vectors of norm less than `r` over `W` under
`(x, v) ↦ (x, exp_x v)` consists of the pairs `(x, y)` with `x ∈ W` and `y ∈ exp_x '' B(0, r)`. -/
theorem image_prodMk_proj_riemannianExp_setOf_norm_lt :
    (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) ''
        {z | z.proj ∈ W ∧ ‖z.snd‖ < r} =
      {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hq, v, mem_ball_zero_iff.2 hv, rfl⟩
  · rintro ⟨hx, v, hv, hy⟩
    exact ⟨⟨x, v⟩, ⟨hx, mem_ball_zero_iff.1 hv⟩, Prod.ext rfl hy⟩

/-- For an open set `W` of points `q` at which the tangent ball of radius `r` lies in the domain of
`exp_q` and `exp_q` is a local diffeomorphism on it, the pairs `(x, y)` with `x ∈ W` and
`y ∈ exp_x '' B(0, r)` form an open subset of `M × M`. -/
theorem isOpen_setOf_mem_riemannianExp_image_ball (hWo : IsOpen W)
    (hsub : ∀ q ∈ W, Metric.ball 0 r ⊆ expDomain I M q)
    (hloc : ∀ q ∈ W,
      IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) (Metric.ball 0 r)) :
    IsOpen {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [← image_prodMk_proj_riemannianExp_setOf_norm_lt]
  exact (isLocalDiffeomorphOn_prodMk_proj_riemannianExp hsub hloc).isLocalHomeomorphOn.isOpen_image
    (hWo.norm_lt_bundle r)

end TauCeti.Manifold
