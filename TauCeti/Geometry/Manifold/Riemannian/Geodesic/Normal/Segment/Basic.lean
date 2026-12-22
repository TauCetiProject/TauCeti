/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Short geodesic segments depend smoothly on both endpoints

Let `W` be a set of points of a Riemannian manifold `M` and `r > 0` a radius such that the
tangent ball of radius `r` at every point of `W` is a normal domain, as for the uniformly normal
neighbourhoods of `TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball` or near a compact
set by `IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`. For `x ∈ W` and
`y` in the normal neighbourhood `exp_x '' B(0, r)`, the Riemannian logarithm `log_x y` is the
initial velocity of the radial geodesic segment `t ↦ exp_x (t • log_x y)`, `t ∈ [0, 1]`, from `x`
to `y`.

The logarithm depends smoothly on **both** endpoints within the set of all such pairs
(`TauCeti.Manifold.normalDomainPairs`). The radial geodesic segment
`(x, y, t) ↦ exp_x (t • log_x y)` is jointly smooth within that set of pairs and `t ∈ [0, 1]`.
At pairs over an open `W`, the segment is smooth at any time for which `t • log_x y` lies in the
domain of `exp_x` (`TauCeti.Manifold.contMDiffAt_riemannianExp_smul_riemannianLog`).
The smoothness of `log_x` in `y` alone, for a fixed `x`, is
`TauCeti.Manifold.IsNormalDomain.contMDiffOn_riemannianLog`.

At `(x, log_x y)` the map `F(x, v) = (x, exp_x v)` is a local diffeomorphism
(`TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp`). Its smooth local inverse
takes values of norm less than `r` near `(x, y)`. For nearby pairs in `normalDomainPairs I M r`,
injectivity of the exponential map on each tangent ball identifies this inverse with
`(x, y) ↦ (x, log_x y)`.

When the distance is the Riemannian one, the normal neighbourhood `exp_x '' B(0, r)` is the
metric ball of radius `r` about `x` (`TauCeti.Manifold.IsNormalDomain.image_riemannianExp_ball`),
so the segments are smooth on the pairs at distance less than `r`. One radius serves for all
points of a compact set (`IsCompact.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`),
and so for all points of a compact manifold
(`TauCeti.Manifold.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`): pairs of points at
distance less than `r` are joined by short geodesic segments depending smoothly on the pair.

These segments are the minimizing ones. The segment from `x` to `y` has length `dist x y`
(`TauCeti.Manifold.IsNormalDomain.pathELength_riemannianExp_smul_eq_edist_of_mem_ball`), and a
piecewise `C¹` curve from `x` to `y` of the same length, parametrized proportionally to arc length
and staying in the normal neighbourhood, is this segment up to an affine change of time
(`TauCeti.Manifold.IsNormalDomain.eqOn_riemannianExp_smul_of_pathELength_eq_of_piecewise`). Such
smoothly varying segments interpolate broken geodesics through finitely many nearby points.

## Main definitions

* `TauCeti.Manifold.normalDomainPairs`: the pairs `(x, y)` with `B(0, r)` a normal domain at `x`
  and `y ∈ exp_x '' B(0, r)`.
* `TauCeti.Manifold.normalPairPath`: the radial geodesic on the unit interval joining such a pair.

## Main results

* `TauCeti.Manifold.exists_contMDiffAt_eventuallyEq_riemannianLog`: near each normal pair the
  logarithm agrees on nearby normal pairs with a smooth local inverse.
* `TauCeti.Manifold.contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs`,
  `TauCeti.Manifold.contMDiffOn_totalSpaceMk_riemannianLog`: the logarithm is jointly smooth
  on all normal pairs of radius `r` and on their restriction to any set of normal centres.
* `TauCeti.Manifold.contMDiffAt_riemannianExp_smul_riemannianLog`,
  `TauCeti.Manifold.contMDiffOn_riemannianExp_smul_riemannianLog_normalDomainPairs`,
  `TauCeti.Manifold.contMDiffOn_riemannianExp_smul_riemannianLog`, and
  `TauCeti.Manifold.IsUniformlyNormal.contMDiffOn_riemannianExp_smul_riemannianLog`: the short
  geodesic segments are jointly smooth in both endpoints and time.
* `TauCeti.Manifold.contMDiffOn_riemannianExp_smul_riemannianLog_of_forall_isNormalDomain`: when
  every tangent ball of radius `r` is a normal domain, the segments are smooth on the pairs at
  distance less than `r`.
* `TauCeti.Manifold.continuous_normalPairPath`: the segment, as a path on the unit interval,
  depends continuously on the normal pair in the compact-open topology.
* `TauCeti.Manifold.IsNormalDomain.mem_normalDomainPairs_iff_dist_lt`: when the tangent ball of
  radius `r` at `x` is a normal domain, `(x, y)` is a normal pair exactly when `dist x y < r`.
* `TauCeti.Manifold.contMDiffOn_norm_riemannianLog_sq`,
  `TauCeti.Manifold.contMDiffOn_toReal_edist_sq`,
  `TauCeti.Manifold.contMDiffAt_toReal_edist_sq`, `TauCeti.Manifold.contMDiffAt_dist_sq`: the
  squared norm of the logarithm and the squared Riemannian distance are jointly smooth in both
  endpoints.
* `TauCeti.Manifold.contMDiffAt_dist_sq_apply`: hence the squared distance between two
  coordinates of a finite tuple of points is smooth on the product manifold.
* `TauCeti.Manifold.contMDiffAt_toReal_edist`: away from the diagonal, so is the Riemannian
  distance itself.
* `IsCompact.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`,
  `TauCeti.Manifold.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog`: a single radius
  gives smooth segments from each point of a compact set, or between any two points of a compact
  Riemannian manifold, to every point closer than it.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §10,
  Theorem 10.3 (short geodesics depend differentiably on their two endpoints), whose proof applies
  the inverse function theorem to the same map.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Theorem 3.7 (totally normal
  neighbourhoods).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6
  (uniformly normal neighbourhoods).
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff ENNReal Manifold TauCeti Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Topological

variable
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {W : Set M} {r : ℝ}

variable (I M) in
/-- Pairs `(x, y)` for which the tangent ball of radius `r` at `x` is a normal domain and
`y` belongs to its image under the exponential map. -/
def normalDomainPairs (r : ℝ) : Set (M × M) :=
  {y | IsNormalDomain I M y.1 (Metric.ball 0 r) ∧
    y.2 ∈ riemannianExp I M y.1 '' Metric.ball 0 r}

omit [I.Boundaryless] [T2Space M] in
@[simp] theorem mem_normalDomainPairs {y : M × M} :
    y ∈ normalDomainPairs I M r ↔ IsNormalDomain I M y.1 (Metric.ball 0 r) ∧
      y.2 ∈ riemannianExp I M y.1 '' Metric.ball 0 r := Iff.rfl

open Metric in
/-- At a normal pair for radius `r`, nearby endpoints lie in the images of their corresponding
exponential balls of radius `r`. -/
theorem eventually_mem_exp_image {q p : M} {r : ℝ}
    (hq : IsNormalDomain I M q (ball 0 r)) (hp : p ∈ riemannianExp I M q '' ball 0 r) :
    ∀ᶠ y : M × M in 𝓝 (q, p), y.2 ∈ riemannianExp I M y.1 '' ball 0 r := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨s, hs, hsr⟩ := exists_between (mem_ball_zero_iff.1 hv)
  have hn : {q' : M | IsNormalDomain I M q' (ball 0 s)} ∈ 𝓝 q :=
    hq.eventually_isNormalDomain_ball ((norm_nonneg v).trans_lt hs) hsr
  obtain ⟨U, hU, hUopen, hqU⟩ := _root_.mem_nhds_iff.1 hn
  have hnormal (q' : M) (hq' : q' ∈ U) : IsNormalDomain I M q' (ball 0 s) := hU hq'
  have hopen := isOpen_setOf_mem_riemannianExp_image_ball (I := I) (r := s) hUopen
    (fun q' hq' ↦ (hnormal q' hq').subset_expDomain)
    (fun q' hq' ↦ (hnormal q' hq').isLocalDiffeomorphOn)
  have hmem : (q, riemannianExp I M q v) ∈
      {y : M × M | y.1 ∈ U ∧ y.2 ∈ riemannianExp I M y.1 '' ball 0 s} :=
    ⟨hqU, mem_image_of_mem _ (mem_ball_zero_iff.2 hs)⟩
  have hev : ∀ᶠ y in 𝓝 (q, riemannianExp I M q v),
      y.1 ∈ U ∧ y.2 ∈ riemannianExp I M y.1 '' ball 0 s := hopen.mem_nhds hmem
  exact hev.mono fun _ hy ↦ image_mono (ball_subset_ball hsr.le) hy.2

/-- Near a normal pair `(q, p)` the logarithm agrees with a smooth local map on all nearby
normal pairs of the same radius. -/
theorem exists_contMDiffAt_eventuallyEq_riemannianLog {q p : M}
    (hq : IsNormalDomain I M q (Metric.ball 0 r))
    (hp : p ∈ riemannianExp I M q '' Metric.ball 0 r) :
    ∃ L : M × M → TangentBundle I M, ContMDiffAt (I.prod I) I.tangent ∞ L (q, p) ∧
      L =ᶠ[𝓝[normalDomainPairs I M r] (q, p)]
        fun y ↦ ⟨y.1, riemannianLog I M y.1 (Metric.ball 0 r) y.2⟩ := by
  let F (z : TangentBundle I M) := (z.proj, riemannianExp I M z.proj z.snd)
  let z : TangentBundle I M := ⟨q, riemannianLog I M q (Metric.ball 0 r) p⟩
  have hz : z.snd ∈ Metric.ball 0 r := riemannianLog_mem hp
  have hF : F z = (q, p) := Prod.ext rfl (riemannianExp_riemannianLog hp)
  have he : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp (hq.subset_expDomain hz)
      (hq.isLocalDiffeomorphOn ⟨_, hz⟩)
  let L : M × M → TangentBundle I M := he.localInverse
  have hL : ContMDiffAt (I.prod I) I.tangent ∞ L (q, p) := hF ▸ he.contMDiffAt_localInverse
  have hL₀ : L (q, p) = z := hF ▸ he.localInverse_left_inv he.localInverse_mem_target
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hnorm : ∀ᶠ y in 𝓝 (q, p), ‖(L y).snd‖ < r := by
    refine hL.continuousAt.eventually (p := fun w ↦ ‖w.snd‖ < r) ?_
    rw [hL₀]
    exact (isOpen_lt (TauCeti.continuous_norm_bundle E _) continuous_const).mem_nhds
      (mem_ball_zero_iff.1 hz)
  have hright : ∀ᶠ y in 𝓝 (q, p), F (L y) = y := hF ▸ he.localInverse_eventuallyEq_right
  refine ⟨L, hL, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hnorm.filter_mono nhdsWithin_le_nhds,
    hright.filter_mono nhdsWithin_le_nhds] with y hy hynorm hyF
  have hproj : (L y).proj = y.1 := congrArg Prod.fst hyF
  have hFy : F ⟨y.1, riemannianLog I M y.1 (Metric.ball 0 r) y.2⟩ = y :=
    Prod.ext rfl (riemannianExp_riemannianLog hy.2)
  exact (injOn_prodMk_proj_riemannianExp
      (W := {x | IsNormalDomain I M x (Metric.ball 0 r)}) (fun _ hx ↦ hx.injOn))
    ⟨hproj ▸ hy.1, hynorm⟩ ⟨hy.1, mem_ball_zero_iff.1 (riemannianLog_mem hy.2)⟩
    (hyF.trans hFy.symm)

/-- The logarithm is jointly smooth within the set of all normal pairs of radius `r`. -/
theorem contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs :
    ContMDiffOn (I.prod I) I.tangent ∞
      (fun y : M × M ↦ (⟨y.1, riemannianLog I M y.1 (Metric.ball 0 r) y.2⟩ : TangentBundle I M))
      (normalDomainPairs I M r) := by
  intro y hy
  obtain ⟨L, hL, hLlog⟩ := exists_contMDiffAt_eventuallyEq_riemannianLog hy.1 hy.2
  exact hL.contMDiffWithinAt.congr_of_eventuallyEq_of_mem hLlog.symm hy

/-- **The Riemannian logarithm is smooth in both points.** For a set `W` of points at which
the tangent ball of radius `r` is a normal domain, the map `(x, y) ↦ (x, log_x y)` to the tangent
bundle is smooth on the pairs with `x ∈ W` and `y ∈ exp_x '' B(0, r)`. -/
theorem contMDiffOn_totalSpaceMk_riemannianLog
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) :
    ContMDiffOn (I.prod I) I.tangent ∞
      (fun x : M × M ↦ (⟨x.1, riemannianLog I M x.1 (Metric.ball 0 r) x.2⟩ : TangentBundle I M))
      {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} :=
  contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs.mono fun _ hy ↦ ⟨hW _ hy.1, hy.2⟩

/-- **Geodesics from `x` towards `y` are smooth in both endpoints and time.** For an open set `W`
of points at which the tangent ball of radius `r` is a normal domain, the map
`(x, y, t) ↦ exp_x (t • log_x y)` is smooth at every `(x, y, t)` with `x ∈ W`,
`y ∈ exp_x '' B(0, r)` and `t • log_x y` in the domain of `exp_x`. -/
theorem contMDiffAt_riemannianExp_smul_riemannianLog (hWo : IsOpen W)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) {x y : M} {t : ℝ} (hx : x ∈ W)
    (hy : y ∈ riemannianExp I M x '' Metric.ball 0 r)
    (ht : t • riemannianLog I M x (Metric.ball 0 r) y ∈ expDomain I M x) :
    ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) I ∞
      (fun x : (M × M) × ℝ ↦
        riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
      ((x, y), t) := by
  have hP := isOpen_setOf_mem_riemannianExp_image_ball hWo (fun q hq ↦ (hW q hq).subset_expDomain)
    fun q hq ↦ (hW q hq).isLocalDiffeomorphOn
  have hxy : (x, y) ∈
      {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} := ⟨hx, hy⟩
  have hL := (contMDiffOn_totalSpaceMk_riemannianLog hW).contMDiffAt (hP.mem_nhds hxy)
  have hG : ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) I.tangent ∞
      (fun x : (M × M) × ℝ ↦
        (⟨x.1.1, x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2⟩ : TangentBundle I M))
      ((x, y), t) :=
    contMDiffAt_snd.smul_totalSpace (hL.comp ((x, y), t) contMDiffAt_fst)
  have hz : (⟨x, t • riemannianLog I M x (Metric.ball 0 r) y⟩ : TangentBundle I M) ∈
      {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} := ht
  exact (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds hz)).comp ((x, y), t) hG

/-- The radial geodesic segment is jointly smooth on all normal pairs of radius `r` and times
in `[0, 1]`. -/
theorem contMDiffOn_riemannianExp_smul_riemannianLog_normalDomainPairs :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I ∞
      (fun x : (M × M) × ℝ ↦
        riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
      (normalDomainPairs I M r ×ˢ Icc (0 : ℝ) 1) := by
  have hG : ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I.tangent ∞
      (fun x : (M × M) × ℝ ↦
        (⟨x.1.1, x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2⟩ : TangentBundle I M))
      (normalDomainPairs I M r ×ˢ Icc (0 : ℝ) 1) :=
    contMDiff_snd.contMDiffOn.smul_totalSpace
      (contMDiffOn_totalSpaceMk_riemannianLog_normalDomainPairs.comp
        contMDiff_fst.contMDiffOn Set.mapsTo_fst_prod)
  refine contMDiffOn_riemannianExp_tangentBundle.comp hG ?_
  rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩
  exact hx.smul_riemannianLog_mem_expDomain hy ht

/-- The radial geodesic on the unit interval from `x` to `y ∈ exp_x '' B(0, r)` when the tangent
ball of radius `r` at `x` is a normal domain. -/
noncomputable def normalPairPath (p : normalDomainPairs I M r) : C(unitInterval, M) where
  toFun s := riemannianExp I M p.val.1
    ((s : ℝ) • riemannianLog I M p.val.1 (Metric.ball 0 r) p.val.2)
  continuous_toFun :=
    contMDiffOn_riemannianExp_smul_riemannianLog_normalDomainPairs.continuousOn.comp_continuous
      (f := fun s : unitInterval ↦ (p.val, (s : ℝ))) (by fun_prop)
      fun s ↦ ⟨p.property, s.property⟩

theorem normalPairPath_apply (p : normalDomainPairs I M r) (s : unitInterval) :
    normalPairPath p s = riemannianExp I M p.val.1
      ((s : ℝ) • riemannianLog I M p.val.1 (Metric.ball 0 r) p.val.2) :=
  (rfl)

/-- The radial path starts at the first point of the pair. -/
@[simp] theorem normalPairPath_zero (p : normalDomainPairs I M r) :
    normalPairPath p 0 = p.val.1 := by
  simp [normalPairPath_apply]

/-- The radial path ends at the second point of the pair. -/
@[simp] theorem normalPairPath_one (p : normalDomainPairs I M r) :
    normalPairPath p 1 = p.val.2 := by
  rw [normalPairPath_apply, Icc.coe_one, one_smul]
  exact riemannianExp_riemannianLog (mem_normalDomainPairs.mp p.property).2

/-- Radial geodesics on normal pairs depend continuously on both endpoints. -/
theorem continuous_normalPairPath :
    Continuous (normalPairPath (I := I) (M := M) (r := r)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    contMDiffOn_riemannianExp_smul_riemannianLog_normalDomainPairs.continuousOn.comp_continuous
      (f := fun z : normalDomainPairs I M r × unitInterval ↦ (z.1.val, (z.2 : ℝ))) (by fun_prop)
      fun z ↦ ⟨z.1.property, z.2.property⟩

/-- **Short geodesic segments are smooth in both endpoints.** For a set `W` of points at
which the tangent ball of radius `r` is a normal domain, the radial geodesic segment
`t ↦ exp_x (t • log_x y)`, `t ∈ [0, 1]`, from `x` to `y` depends smoothly on `(x, y, t)` for
`x ∈ W` and `y ∈ exp_x '' B(0, r)`. -/
theorem contMDiffOn_riemannianExp_smul_riemannianLog
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I ∞
      (fun x : (M × M) × ℝ ↦
        riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
      ({x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} ×ˢ
        Icc (0 : ℝ) 1) :=
  contMDiffOn_riemannianExp_smul_riemannianLog_normalDomainPairs.mono
    fun _ ⟨⟨hx, hy⟩, ht⟩ ↦ ⟨⟨hW _ hx, hy⟩, ht⟩

/-- **The squared norm of the Riemannian logarithm is jointly smooth in both points.** -/
theorem contMDiffOn_norm_riemannianLog_sq
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) :
    ContMDiffOn (I.prod I) 𝓘(ℝ) ∞
      (fun x : M × M ↦ ‖riemannianLog I M x.1 (Metric.ball 0 r) x.2‖ ^ 2)
      {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} := by
  have hL := contMDiffOn_totalSpaceMk_riemannianLog hW
  have hinner : ContMDiffOn (I.prod I) 𝓘(ℝ) ∞
      (fun x : M × M ↦ inner ℝ (riemannianLog I M x.1 (Metric.ball 0 r) x.2)
        (riemannianLog I M x.1 (Metric.ball 0 r) x.2))
      {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := Prod.fst) hL hL
  simpa only [real_inner_self_eq_norm_sq] using hinner

/-- On a uniformly normal set `W`, the radial geodesic segment map
`(x, y, t) ↦ exp_x (t • log_x y)` using `hW.normalRadius` is smooth on `(W ×ˢ W) ×ˢ Icc 0 1`. -/
theorem IsUniformlyNormal.contMDiffOn_riemannianExp_smul_riemannianLog
    (hW : IsUniformlyNormal I W) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I ∞
      (fun x : (M × M) × ℝ ↦
        riemannianExp I M x.1.1
          (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 hW.normalRadius) x.1.2))
      ((W ×ˢ W) ×ˢ Icc (0 : ℝ) 1) :=
  (TauCeti.Manifold.contMDiffOn_riemannianExp_smul_riemannianLog
    fun _ hq ↦ hW.isNormalDomain_ball hq).mono fun _ ⟨⟨hx, hy⟩, ht⟩ ↦
      ⟨⟨hx, hW.subset_image_riemannianExp_ball hx hy⟩, ht⟩

end Topological

section Metric

variable
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {W : Set M} {r : ℝ}

/-- The pairs `(x, y)` with `x ∈ W` and `y` in the normal neighbourhood `exp_x '' B(0, r)` are the
pairs with `x ∈ W` at distance less than `r`, when the tangent ball of radius `r` at every point
of `W` is a normal domain. -/
theorem setOf_mem_riemannianExp_image_ball_eq
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) :
    {x : M × M | x.1 ∈ W ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} =
      {x : M × M | x.1 ∈ W ∧ edist x.1 x.2 < ENNReal.ofReal r} := by
  ext ⟨x, y⟩
  refine and_congr_right fun hx ↦ ?_
  rw [(hW x hx).image_riemannianExp_ball subset_rfl, Metric.mem_eball']

/-- **Short geodesic segments between points at distance less than `r`.** If the tangent ball of
radius `r` at every point is a normal domain, the radial geodesic segment
`t ↦ exp_x (t • log_x y)`, `t ∈ [0, 1]`, from `x` to `y` is smooth in `(x, y, t)` on the pairs of
points at distance less than `r`. -/
theorem contMDiffOn_riemannianExp_smul_riemannianLog_of_forall_isNormalDomain
    (hW : ∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ)) I ∞
      (fun x : (M × M) × ℝ ↦
        riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
      ({x : M × M | edist x.1 x.2 < ENNReal.ofReal r} ×ˢ Icc (0 : ℝ) 1) := by
  have h := contMDiffOn_riemannianExp_smul_riemannianLog (W := univ) fun q _ ↦ hW q
  rw [setOf_mem_riemannianExp_image_ball_eq fun q _ ↦ hW q] at h
  simpa only [mem_univ, true_and] using h

/-- **The squared Riemannian distance is jointly smooth in both endpoints.** For a set `W` of
points at which the tangent ball of radius `r` is a normal domain, `(x, y) ↦ (edist x y).toReal ^ 2`
is smooth on `{x : M × M | x.1 ∈ W ∧ edist x.1 x.2 < ENNReal.ofReal r}`. -/
theorem contMDiffOn_toReal_edist_sq
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) :
    ContMDiffOn (I.prod I) 𝓘(ℝ) ∞
      (fun x : M × M ↦ (edist x.1 x.2).toReal ^ 2)
      {x : M × M | x.1 ∈ W ∧ edist x.1 x.2 < ENNReal.ofReal r} := by
  have hlog := contMDiffOn_norm_riemannianLog_sq hW
  rw [setOf_mem_riemannianExp_image_ball_eq hW] at hlog
  refine hlog.congr fun ⟨x, y⟩ ⟨hx, hxy⟩ ↦ ?_
  dsimp only
  rw [(hW x hx).toReal_edist_eq_norm_riemannianLog_of_mem_eball subset_rfl
    (Metric.mem_eball'.2 hxy)]

/-- At every pair `(x, y)` with `x` in an open uniformly normal set `W` of radius `r` and
`edist x y < ENNReal.ofReal r`, the squared distance `z ↦ (edist z.1 z.2).toReal ^ 2` is smooth. -/
theorem contMDiffAt_toReal_edist_sq (hWo : IsOpen W)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) {x y : M} (hx : x ∈ W)
    (hxy : edist x y < ENNReal.ofReal r) :
    ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M ↦ (edist z.1 z.2).toReal ^ 2) (x, y) := by
  have hP := isOpen_setOf_mem_riemannianExp_image_ball hWo (fun q hq ↦ (hW q hq).subset_expDomain)
    fun q hq ↦ (hW q hq).isLocalDiffeomorphOn
  rw [setOf_mem_riemannianExp_image_ball_eq hW] at hP
  exact (contMDiffOn_toReal_edist_sq hW).contMDiffAt (hP.mem_nhds ⟨hx, hxy⟩)

/-- **The Riemannian distance is jointly smooth away from the diagonal.** At every pair `(x, y)` of
distinct points with `x` in an open uniformly normal set `W` of radius `r` and
`edist x y < ENNReal.ofReal r`, the distance `z ↦ (edist z.1 z.2).toReal` is smooth. -/
theorem contMDiffAt_toReal_edist (hWo : IsOpen W)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) {x y : M} (hx : x ∈ W)
    (hxy : edist x y < ENNReal.ofReal r) (hne : x ≠ y) :
    ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M ↦ (edist z.1 z.2).toReal) (x, y) := by
  have hpos : (edist x y).toReal ^ 2 ≠ 0 :=
    pow_ne_zero _ (ENNReal.toReal_ne_zero.2 ⟨(edist_pos.2 hne).ne', (hxy.trans_le le_top).ne⟩)
  refine ((Real.contDiffAt_sqrt hpos).comp_contMDiffAt (x := (x, y))
    (f := fun z : M × M ↦ (edist z.1 z.2).toReal ^ 2)
    (contMDiffAt_toReal_edist_sq hWo hW hx hxy)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun z ↦ ?_
  simp [Real.sqrt_sq ENNReal.toReal_nonneg]

/-- **Short geodesic segments near a compact set.** For a compact set `K` of points of a
Riemannian manifold there is a radius `r > 0` such that the tangent ball of radius `r` at every
point of `K` is a normal domain, and the radial geodesic segment `t ↦ exp_x (t • log_x y)`,
`t ∈ [0, 1]`, from `x` to `y` is smooth in `(x, y, t)` at every `x ∈ K`, every `y` at distance
less than `r` from `x` and every `t ∈ [0, 1]`. -/
theorem _root_.IsCompact.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog {K : Set M}
    (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ (∀ q ∈ K, IsNormalDomain I M q (Metric.ball 0 r)) ∧
      ∀ x ∈ K, ∀ y, edist x y < ENNReal.ofReal r → ∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) I ∞
          (fun x : (M × M) × ℝ ↦
            riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
          ((x, y), t) := by
  obtain ⟨r, hr, U, hUo, hKU, hW⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  refine ⟨r, hr, fun q hq ↦ hW q (hKU hq), fun x hx y hxy t ht ↦ ?_⟩
  have hy : (x, y) ∈ {x : M × M | x.1 ∈ U ∧ x.2 ∈ riemannianExp I M x.1 '' Metric.ball 0 r} := by
    rw [setOf_mem_riemannianExp_image_ball_eq hW]
    exact ⟨hKU hx, hxy⟩
  exact contMDiffAt_riemannianExp_smul_riemannianLog hUo hW hy.1 hy.2
    ((hW x hy.1).smul_riemannianLog_mem_expDomain hy.2 ht)

/-- **Short geodesic segments between nearby points.** On a compact Riemannian manifold there is
a radius `r > 0` such that the tangent ball of radius `r` at every point is a normal domain, and
the radial geodesic segment `t ↦ exp_x (t • log_x y)`, `t ∈ [0, 1]`, from `x` to `y` is smooth in
`(x, y, t)` at every pair of points at distance less than `r` and every `t ∈ [0, 1]`. -/
theorem exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog [CompactSpace M] :
    ∃ r : ℝ, 0 < r ∧ (∀ q : M, IsNormalDomain I M q (Metric.ball 0 r)) ∧
      ∀ x y : M, edist x y < ENNReal.ofReal r → ∀ t ∈ Icc (0 : ℝ) 1,
        ContMDiffAt ((I.prod I).prod 𝓘(ℝ)) I ∞
          (fun x : (M × M) × ℝ ↦
            riemannianExp I M x.1.1 (x.2 • riemannianLog I M x.1.1 (Metric.ball 0 r) x.1.2))
          ((x, y), t) := by
  obtain ⟨r, hr, hW, h⟩ :=
    isCompact_univ.exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I := I) (M := M)
  exact ⟨r, hr, fun q ↦ hW q (mem_univ q), fun x ↦ h x (mem_univ x)⟩

end Metric

section MetricSpace

variable
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {W : Set M} {r : ℝ}

/-- When the tangent ball of radius `r` at the first point of a pair is a normal domain, the pair
is a normal pair exactly when its points are at distance less than `r`. -/
theorem IsNormalDomain.mem_normalDomainPairs_iff_dist_lt {p : M × M}
    (h : IsNormalDomain I M p.1 (Metric.ball 0 r)) :
    p ∈ normalDomainPairs I M r ↔ dist p.1 p.2 < r := by
  rw [mem_normalDomainPairs, and_iff_right h, h.image_riemannianExp_ball_eq_ball subset_rfl,
    Metric.mem_ball']

/-- **The squared Riemannian distance is jointly smooth in both endpoints**, in metric form: at
every pair `(x, y)` with `x` in an open uniformly normal set `W` of radius `r` and `dist x y < r`,
the squared distance `z ↦ dist z.1 z.2 ^ 2` is smooth. -/
theorem contMDiffAt_dist_sq (hWo : IsOpen W)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r)) {x y : M} (hx : x ∈ W)
    (hxy : dist x y < r) :
    ContMDiffAt (I.prod I) 𝓘(ℝ) ∞ (fun z : M × M ↦ dist z.1 z.2 ^ 2) (x, y) := by
  simpa only [dist_edist] using contMDiffAt_toReal_edist_sq hWo hW hx (edist_lt_ofReal.2 hxy)

/-- The squared distance between two vertices `q i` and `q j` of a tuple is smooth in the tuple,
where they are closer than a radius whose tangent balls are normal domains. -/
theorem contMDiffAt_dist_sq_apply {ι : Type*} [Fintype ι]
    (hr : ∀ x : M, IsNormalDomain I M x (Metric.ball 0 r)) {q : ι → M} {i j : ι}
    (hq : dist (q i) (q j) < r) :
    ContMDiffAt (ModelWithCorners.pi fun _ : ι ↦ I) 𝓘(ℝ) ∞
      (fun q : ι → M ↦ dist (q i) (q j) ^ 2) q :=
  (contMDiffAt_dist_sq isOpen_univ (fun x _ ↦ hr x) (mem_univ _) hq).comp
    (f := fun q : ι → M ↦ (q i, q j)) q (contMDiff_apply.prodMk contMDiff_apply).contMDiffAt

end MetricSpace

end TauCeti.Manifold
