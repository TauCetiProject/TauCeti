/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Normal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Normal domains and the Riemannian logarithm

A *normal domain* at a point `p` of a Riemannian manifold is an open star-shaped neighbourhood
`U` of the origin of `T_p M`, inside the natural domain of the exponential map, on which `exp_p`
restricts to a diffeomorphism onto its image.  The image `exp_p '' U` is the associated *normal
neighbourhood* of `p`.

Since the differential of `exp_p` at the origin is the identity, the inverse function theorem
produces a ball of some positive radius that is a normal domain at every point.  On a normal
neighbourhood the restricted exponential map has an inverse, the Riemannian logarithm `log_p`,
which is again smooth; it is the chart underlying normal coordinates, and it turns a point of the
normal neighbourhood into the initial velocity of the radial geodesic reaching it.

The logarithm is defined as a total function taking a junk value outside the normal
neighbourhood, so each theorem about its value carries the corresponding membership hypothesis.
There is deliberately no single global logarithm: beyond a normal neighbourhood the exponential
map may lose injectivity or local invertibility, so no canonical smooth global inverse is provided.

## Main definitions and results

* `TauCeti.Manifold.IsNormalDomain`: the predicate defining normal domains.
* `TauCeti.Manifold.riemannianLog`: the Riemannian logarithm relative to a normal domain, which is
  the logarithm of the Levi-Civita connection
  (`TauCeti.Manifold.riemannianLog_eq_log_leviCivitaConnection`).
* `TauCeti.Manifold.IsNormalDomain.toPartialDiffeomorph`: the exponential map and logarithm as a
  partial diffeomorphism between a normal domain and its normal neighbourhood.
* `TauCeti.Manifold.IsNormalDomain.exists_partialDiffeomorph_riemannianExp_comp`: the
  exponential map precomposed with a linear isomorphism carrying an open set into a normal domain
  is a partial diffeomorphism with that open set as source.
* `TauCeti.Manifold.IsNormalDomain.image_of_isLocalDiffeomorph`: transport of a normal domain along
  a local diffeomorphism and a tangent linear equivalence intertwining `exp`.
* `TauCeti.Manifold.isNormalDomain_iff_leviCivitaConnection_and_isInvertible`: Riemannian normal
  domains are the normal domains of the Levi-Civita connection on which every differential is
  invertible.
* `TauCeti.Manifold.exists_isNormalDomain_ball`: balls of small enough radius are normal domains.
* `TauCeti.Manifold.exists_pos_maximalGeodesic_eq_iff_of_not_sameRay`: radial geodesics in
  directions on no common ray meet for small nonnegative parameters only at zero parameters.
* `TauCeti.Manifold.IsNormalDomain.ball`: a tangent ball contained in a normal domain is
  itself a normal domain.
* `TauCeti.Manifold.isCompact_riemannianExp_image_closedBall`: a closed tangent ball in the
  exponential domain has compact exponential image.
* `TauCeti.Manifold.isCompact_riemannianExp_image_sphere`: a tangent sphere in the exponential
  domain has compact exponential image.
* `TauCeti.Manifold.exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall`:
  a smaller closed tangent ball inside a larger normal ball has compact exponential image.
* `TauCeti.Manifold.IsNormalDomain.isOpen_image`: a normal neighbourhood is open.
* `TauCeti.Manifold.IsNormalDomain.riemannianExp_ne`: on a normal domain, `exp_p v ≠ p` for a
  nonzero vector `v`.
* `TauCeti.Manifold.IsNormalDomain.riemannianExp_smul_ne`: on a tangent ball inside a normal
  domain, `exp_p (t v) ≠ p` for a unit vector `v` and `0 < t` less than the radius.
* `TauCeti.Manifold.IsNormalDomain.injective_mfderiv_riemannianExp`: the differential of the
  exponential map is injective on a normal domain.
* `TauCeti.Manifold.IsNormalDomain.contDiffOn_norm_angular_riemannianExp`: the length of the
  differential of the exponential map along a fixed vector is smooth on a normal domain.
* `TauCeti.Manifold.IsNormalDomain.opens`: a normal domain as an open subset of `T_p M`, on which
  the exponential map is smooth with invertible differential
  (`TauCeti.Manifold.IsNormalDomain.isInvertible_mfderiv_riemannianExp_comp_val`).
* `TauCeti.Manifold.IsNormalDomain.riemannianLog_riemannianExp` and
  `TauCeti.Manifold.riemannianExp_riemannianLog`: the two inverse identities.
* `TauCeti.Manifold.IsNormalDomain.riemannianLog_eq_of_subset`: the logarithm does not depend on
  the normal domain.
* `TauCeti.Manifold.IsNormalDomain.riemannianLog_self`: the logarithm vanishes at the base point.
* `TauCeti.Manifold.IsNormalDomain.riemannianLog_eq_neg_mfderiv_riemannianExp_radial`: the
  logarithm of `p` at `exp_p v` is the negated arrival velocity `-d(exp_p)_v v`.
* `TauCeti.Manifold.IsNormalDomain.contMDiffOn_riemannianLog`: the logarithm is smooth on the
  normal neighbourhood.
* `TauCeti.Manifold.IsNormalDomain.secondCountableTopology_image`: a normal neighbourhood is second
  countable.
* `TauCeti.Manifold.IsNormalDomain.mfderiv_riemannianLog_comp_mfderiv_riemannianExp` and
  `TauCeti.Manifold.IsNormalDomain.mfderiv_riemannianExp_comp_mfderiv_riemannianLog`: the
  differentials of the logarithm and the exponential map are mutually inverse.
* `TauCeti.Manifold.IsNormalDomain.mfderiv_riemannianLog_self_apply` and
  `TauCeti.Manifold.IsNormalDomain.mvfderiv_riemannianLog_self`: the differential of the logarithm
  at the base point is the identity.
* `MDifferentiableAt.hasFDerivAt_riemannianLog_comp_riemannianExp_zero`: the Fréchet derivative at
  `0` of `u ↦ log_{f p} (f (exp_p u))` is `mfderiv I J f p`.
* `TauCeti.Manifold.IsNormalDomain.mvfderiv_comp_riemannianLog_self`: composition with the
  logarithm preserves the scalar differential at the base point, without a regularity hypothesis.
* `TauCeti.Manifold.IsNormalDomain.mem_geodesicInterval` and
  `TauCeti.Manifold.IsNormalDomain.isGeodesicCurveOn_riemannianExp_smul_Icc`: the radial geodesic
  towards a vector of a normal domain is defined and a geodesic on `[0, 1]`.
* `TauCeti.Manifold.radialGeodesicHomotopyDomain` and `TauCeti.Manifold.radialGeodesicHomotopy`:
  the raw radial geodesic contraction `H(s, x) = exp_q (s • log_q x)` on a normal domain, its open
  natural domain, and its smoothness (`IsNormalDomain.contMDiffOn_radialGeodesicHomotopy`).

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 5 and 6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle CovariantDerivative Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Normal domains -/

variable (I M) in
/-- A **normal domain** at `p` is an open star-shaped neighbourhood `U` of the origin of `T_p M`,
contained in the natural domain of the exponential map, on which `exp_p` restricts to a
diffeomorphism onto its image.  The image `exp_p '' U` is the associated *normal neighbourhood*
of `p`. -/
structure IsNormalDomain (p : M) (U : Set (TangentSpace I p)) : Prop where
  /-- A normal domain is open. -/
  isOpen : IsOpen U
  /-- A normal domain contains the origin. -/
  zero_mem : (0 : TangentSpace I p) ∈ U
  /-- A normal domain is star-shaped at the origin. -/
  starConvex : StarConvex ℝ (0 : TangentSpace I p) U
  /-- A normal domain lies in the natural domain of the exponential map. -/
  subset_expDomain : U ⊆ expDomain I M p
  /-- The exponential map is injective on a normal domain. -/
  injOn : InjOn (riemannianExp I M p) U
  /-- The exponential map is a local diffeomorphism at each vector of a normal domain. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) U

namespace IsNormalDomain

variable {p : M} {U V : Set (TangentSpace I p)} {r : ℝ} {v : TangentSpace I p} {t : ℝ}

/-- An open star-shaped neighbourhood of the origin inside a normal domain is a normal domain. -/
theorem mono (h : IsNormalDomain I M p U) (hVU : V ⊆ U) (hV : IsOpen V)
    (hzero : (0 : TangentSpace I p) ∈ V) (hstar : StarConvex ℝ (0 : TangentSpace I p) V) :
    IsNormalDomain I M p V where
  isOpen := hV
  zero_mem := hzero
  starConvex := hstar
  subset_expDomain := hVU.trans h.subset_expDomain
  injOn := h.injOn.mono hVU
  isLocalDiffeomorphOn w := h.isLocalDiffeomorphOn ⟨w, hVU w.property⟩

/-- A tangent ball contained in a normal domain is itself a normal domain. -/
theorem ball (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  h.mono hU Metric.isOpen_ball (Metric.mem_ball_self hr)
    ((convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr))

/-- A normal neighbourhood is open. -/
theorem isOpen_image (h : IsNormalDomain I M p U) :
    IsOpen (riemannianExp I M p '' U) :=
  h.isLocalDiffeomorphOn.isLocalHomeomorphOn.isOpen_image h.isOpen

/-- The differential of the exponential map is injective at every vector of a normal domain. -/
theorem injective_mfderiv_riemannianExp (h : IsNormalDomain I M p U) (hv : v ∈ U) :
    Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) :=
  ((h.isLocalDiffeomorphOn ⟨v, hv⟩).isInvertible_mfderiv (by simp)).injective

/-- A vector of a normal domain can be shrunk towards the origin inside the normal domain. -/
theorem smul_mem (h : IsNormalDomain I M p U) (hv : v ∈ U) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • v ∈ U :=
  starConvex_zero_iff.1 h.starConvex hv ht₀ ht₁

/-- Every scalar in the unit interval keeps a vector of a normal domain in that domain. -/
theorem smul_mem_Icc (h : IsNormalDomain I M p U) (hv : v ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ U :=
  fun _ ht ↦ h.smul_mem hv ht.1 ht.2

/-- If `r • v` belongs to a normal domain and `r > 0`, then `t • v` belongs to it for every
`t ∈ Icc 0 r`. -/
theorem smul_mem_Icc_of_smul_mem (h : IsNormalDomain I M p U) (hr : 0 < r) (hv : r • v ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) r, t • v ∈ U := by
  intro t ht
  simpa only [smul_smul, div_mul_cancel₀ _ hr.ne'] using
    h.smul_mem hv (div_nonneg ht.1 hr.le) ((div_le_one hr).2 ht.2)

/-- **The radial geodesic of a normal domain is defined up to time one.**  The maximal geodesic
from `p` with initial velocity a vector `v` of a normal domain exists on `[0, 1]`; by
`riemannianExp_smul` its value at `t` is the exponential of `t • v`. -/
theorem mem_geodesicInterval (h : IsNormalDomain I M p U) (hv : v ∈ U)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : t ∈ geodesicInterval I M p v :=
  ordConnected_geodesicInterval.out
    (zero_mem_geodesicInterval_of_mem (mem_expDomain_iff.1 (h.subset_expDomain hv)))
    (mem_expDomain_iff.1 (h.subset_expDomain hv)) ⟨ht₀, ht₁⟩

/-- A tangent linear equivalence carries a normal domain to a normal domain when it maps into
the target exponential domain and intertwines the exponential maps with a local diffeomorphism
that is injective on the exponential image of the source domain. -/
theorem image_of_isLocalDiffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (h : IsNormalDomain I M p U) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f)
    (L : TangentSpace I p ≃L[ℝ] TangentSpace J (f p))
    (hdom : MapsTo L U (expDomain J N (f p)))
    (hexp : ∀ v ∈ U, riemannianExp J N (f p) (L v) = f (riemannianExp I M p v))
    (hinj : InjOn f (riemannianExp I M p '' U)) :
    IsNormalDomain J N (f p) (L '' U) := by
  refine ⟨L.toHomeomorph.isOpenMap U h.isOpen, ⟨0, h.zero_mem, map_zero L⟩,
    map_zero L ▸ h.starConvex.linear_image L.toLinearMap, hdom.image_subset, ?_, ?_⟩
  · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
    rw [hexp v₁ hv₁, hexp v₂ hv₂] at heq
    exact congrArg L (h.injOn hv₁ hv₂ (hinj (mem_image_of_mem _ hv₁) (mem_image_of_mem _ hv₂) heq))
  · rintro ⟨_, v, hv, rfl⟩
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace J (f p)) 𝓘(ℝ, TangentSpace I p) ∞ L.symm
        (L v) := by
      simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using
        L.symm.toDiffeomorph.isLocalDiffeomorph (L v)
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
        (L.symm (L v)) := by
      rw [L.symm_apply_apply]
      exact h.isLocalDiffeomorphOn ⟨v, hv⟩
    have hopen : IsOpen (L '' U) := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
        L.toHomeomorph.isOpenMap U h.isOpen
    refine ((h1.comp (hg := hloc)).comp (hg := hf _)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (mem_image_of_mem L hv)] with w hw
    obtain ⟨u, hu, rfl⟩ := hw
    simpa only [Function.comp_apply, L.symm_apply_apply] using hexp u hu

/-- A normal domain, as an open subset of the tangent space. -/
def opens (h : IsNormalDomain I M p U) : TopologicalSpace.Opens (TangentSpace I p) :=
  ⟨U, h.isOpen⟩

@[simp]
theorem coe_opens (h : IsNormalDomain I M p U) : (h.opens : Set (TangentSpace I p)) = U :=
  (rfl)

@[simp]
theorem mem_opens (h : IsNormalDomain I M p U) : v ∈ h.opens ↔ v ∈ U :=
  Iff.rfl

/-- The origin belongs to a normal domain, seen as an open subset of the tangent space. -/
theorem zero_mem_opens (h : IsNormalDomain I M p U) : (0 : TangentSpace I p) ∈ h.opens :=
  h.mem_opens.2 h.zero_mem

/-- A normal domain, seen as an open subset of the tangent space, is star-shaped about the
origin. -/
theorem starConvex_opens (h : IsNormalDomain I M p U) :
    StarConvex ℝ (0 : TangentSpace I p) (h.opens : Set (TangentSpace I p)) := by
  rw [coe_opens]
  exact h.starConvex

/-- The exponential map is smooth on a normal domain. -/
theorem contMDiff_riemannianExp_comp_val (h : IsNormalDomain I M p U) {n : ℕ∞ω}
    (hn : n ≤ ∞ + 1) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I n
      (riemannianExp I M p ∘ (Subtype.val : h.opens → TangentSpace I p)) := by
  intro v
  have h' : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (v : TangentSpace I p) :=
    h.isLocalDiffeomorphOn ⟨v, h.mem_opens.1 v.property⟩
  exact (h'.contMDiffAt.of_le (by simpa using hn)).comp v contMDiff_subtypeVal.contMDiffAt

/-- On a normal domain, the differential of the exponential map read on the open subset is the
differential of the exponential map, after identifying the tangent spaces of the open subset and
of `T_p M`. -/
theorem mfderiv_riemannianExp_comp_val (h : IsNormalDomain I M p U) (v : h.opens) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I
        (riemannianExp I M p ∘ (Subtype.val : h.opens → TangentSpace I p)) v =
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).comp
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I p)) v).toContinuousLinearMap := by
  have h' : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (v : TangentSpace I p) :=
    h.isLocalDiffeomorphOn ⟨v, h.mem_opens.1 v.property⟩
  rw [mfderiv_comp v (h'.contMDiffAt.mdifferentiableAt (by simp))
    (contMDiff_subtypeVal.contMDiffAt.mdifferentiableAt one_ne_zero),
    mfderiv_subtype_val (I := 𝓘(ℝ, TangentSpace I p)) v]

/-- The exponential map has invertible differential on a normal domain. -/
theorem isInvertible_mfderiv_riemannianExp_comp_val (h : IsNormalDomain I M p U)
    (v : h.opens) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p ∘ (Subtype.val : h.opens → TangentSpace I p)) v).IsInvertible := by
  rw [h.mfderiv_riemannianExp_comp_val v]
  exact ((h.isLocalDiffeomorphOn ⟨v, h.mem_opens.1 v.property⟩).isInvertible_mfderiv (by simp)).comp
    ContinuousLinearMap.isInvertible_equiv

variable [I.Boundaryless] [T2Space M]

/-- **The radial segment of a normal domain is a geodesic on `[0, 1]`.** -/
theorem isGeodesicCurveOn_riemannianExp_smul_Icc (h : IsNormalDomain I M p U) (hv : v ∈ U) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p (t • v)) (Icc 0 1) :=
  Manifold.isGeodesicCurveOn_riemannianExp_smul_Icc zero_lt_one
    (h.mem_geodesicInterval hv le_rfl zero_le_one) (h.mem_geodesicInterval hv zero_le_one le_rfl)

section BasePoint

omit [I.Boundaryless] [T2Space M]

/-- The base point belongs to every normal neighbourhood. -/
theorem self_mem_image (h : IsNormalDomain I M p U) : p ∈ riemannianExp I M p '' U :=
  ⟨0, h.zero_mem, riemannianExp_zero p⟩

/-- On a normal domain, the exponential image of a nonzero vector is not the base point `p`. -/
theorem riemannianExp_ne (h : IsNormalDomain I M p U) (hv : v ∈ U) (hv0 : v ≠ 0) :
    riemannianExp I M p v ≠ p := by
  simpa only [riemannianExp_zero] using (h.injOn.ne_iff hv h.zero_mem).2 hv0

/-- On a tangent ball inside a normal domain, the exponential image of a nonzero vector `t • v`
with `‖v‖ = 1` and `0 < t < r` is not the base point `p`. -/
theorem riemannianExp_smul_ne (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hv : ‖v‖ = 1) (ht : 0 < t) (htr : t < r) :
    riemannianExp I M p (t • v) ≠ p :=
  h.riemannianExp_ne (hU (smul_mem_ball_zero_of_norm_eq_one hv ht.le htr))
    (smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)))

/-- A normal neighbourhood is a neighbourhood of the base point. -/
theorem image_mem_nhds (h : IsNormalDomain I M p U) :
    riemannianExp I M p '' U ∈ 𝓝 p :=
  h.isOpen_image.mem_nhds h.self_mem_image

end BasePoint

/-- The Riemannian length of the differential of the exponential map, applied to a fixed tangent
vector `w`, is smooth on any normal domain, where that differential is injective. -/
theorem contDiffOn_norm_angular_riemannianExp {w : TangentSpace I p}
    (h : IsNormalDomain I M p U) :
    ContDiffOn ℝ ∞ (fun z : TangentSpace I p ↦
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z w‖) U := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun z _ ↦
      (congrArg norm (map_zero _)).trans norm_zero
  have hinner := (contDiffOn_inner_angular_riemannianExp (I := I) p w).mono
    h.subset_expDomain
  have hsqrt := hinner.sqrt fun z hz ↦ by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (fun hzero ↦ hw
      (h.injective_mfderiv_riemannianExp hz (hzero.trans (map_zero _).symm))))
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end IsNormalDomain

section

variable [I.Boundaryless] [T2Space M]

/-! ### Comparison with the normal domains of the Levi-Civita connection -/

/-- **Riemannian normal domains** are the normal domains of the Levi-Civita connection on which the
differential of the exponential map is everywhere invertible. -/
theorem isNormalDomain_iff_leviCivitaConnection_and_isInvertible {p : M}
    {U : Set (TangentSpace I p)} :
    IsNormalDomain I M p U ↔ (leviCivitaConnection I M).IsNormalDomain p U ∧
      ∀ v ∈ U, ((leviCivitaConnection I M).mfderivExp p v).IsInvertible := by
  let L := tangentSpaceCastModel I p
  have hL (v : TangentSpace I p) :
      IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) ∞ L v := by
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using L.toDiffeomorph.isLocalDiffeomorph v
  have hLsymm (e : E) :
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) ∞ L.symm e := by
    simpa only [ContinuousLinearEquiv.coe_toDiffeomorph] using
      L.symm.toDiffeomorph.isLocalDiffeomorph e
  constructor
  · intro h
    have hinv (v : TangentSpace I p) (hv : v ∈ U) :
        ((leviCivitaConnection I M).mfderivExp p v).IsInvertible := by
      refine (leviCivitaConnection I M).isInvertible_mfderivExp_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) ?_
      rw [exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm]
      exact IsLocalDiffeomorphAt.comp (hf := hLsymm (L v))
        (hg := by simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using
          h.isLocalDiffeomorphOn ⟨v, hv⟩)
    exact ⟨CovariantDerivative.isNormalDomain_of_isInvertible_mfderivExp h.isOpen h.zero_mem
      h.starConvex (h.subset_expDomain.trans_eq (expDomain_eq_expDomain_leviCivitaConnection p))
      (riemannianExp_eq_exp_leviCivitaConnection (I := I) (M := M) p ▸ h.injOn) hinv, hinv⟩
  · rintro ⟨h, hinv⟩
    refine ⟨h.isOpen, h.zero_mem, h.starConvex, h.subset_expDomain.trans_eq
      (expDomain_eq_expDomain_leviCivitaConnection p).symm,
      riemannianExp_eq_exp_leviCivitaConnection (I := I) (M := M) p ▸ h.injOn, fun v ↦ ?_⟩
    have hloc := (leviCivitaConnection I M).isLocalDiffeomorphAt_exp (n := ⊤) le_top
      (h.subset_expDomain v.property) (hinv v v.property)
    rw [exp_leviCivitaConnection_comp_tangentSpaceCastModel_symm] at hloc
    have hcomp := IsLocalDiffeomorphAt.comp (hf := hL v) (hg := hloc)
    rwa [comp_assoc, L.symm_comp_self, comp_id] at hcomp

/-! ### Existence of normal balls -/

/-- **Normal balls exist.**  There is a positive radius such that the ball of that radius around
the origin of `T_p M` is a normal domain at `p`; its image is a normal neighbourhood of `p`. -/
theorem exists_isNormalDomain_ball (p : M) :
    ∃ r : ℝ, 0 < r ∧ IsNormalDomain I M p (Metric.ball 0 r) := by
  obtain ⟨U, -, hU, hinv⟩ :=
    (leviCivitaConnection I M).exists_isNormalDomain_subset (p := p) Filter.univ_mem
  have h := isNormalDomain_iff_leviCivitaConnection_and_isInvertible.2 ⟨hU, hinv⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h.isOpen 0 h.zero_mem
  exact ⟨r, hr, h.ball hball hr⟩

/-- **Radial geodesics in different directions separate.** If the tangent vectors `v` and
`w` at `p` do not lie on a common ray, the radial geodesics from `p` with these initial
velocities meet for small nonnegative parameters exactly when both parameters vanish. -/
theorem exists_pos_maximalGeodesic_eq_iff_of_not_sameRay {p : M} {v w : TangentSpace I p}
    (hvw : ¬ SameRay ℝ v w) :
    ∃ ε > 0, ∀ a ∈ Ico 0 ε, ∀ b ∈ Ico 0 ε,
      maximalGeodesic I M p v a = maximalGeodesic I M p w b ↔ a = 0 ∧ b = 0 := by
  obtain ⟨r, hr, hN⟩ := exists_isNormalDomain_ball (I := I) p
  have hmem {x : TangentSpace I p} {a : ℝ} (ha : a ∈ Ico 0 (r / (‖x‖ + 1))) :
      a • x ∈ ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    have h := ha.2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg x, ha.1]
  refine ⟨min (r / (‖v‖ + 1)) (r / (‖w‖ + 1)), by positivity, fun a ha b hb ↦ ?_⟩
  refine ⟨fun hab ↦ ?_, ?_⟩
  · have hav := hmem (x := v) ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩
    have hbw := hmem (x := w) ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩
    rw [← riemannianExp_smul, ← riemannianExp_smul] at hab
    have heq := hN.injOn hav hbw hab
    by_cases ha0 : a = 0
    · refine ⟨ha0, ?_⟩
      have hw : w ≠ 0 := fun hw ↦ hvw (by simp [hw])
      simpa [ha0, hw] using heq.symm
    · by_cases hb0 : b = 0
      · have hv : v ≠ 0 := fun hv ↦ hvw (by simp [hv])
        have : a = 0 := by simpa [hb0, hv] using heq
        exact (ha0 this).elim
      · exact (hvw (Or.inr (Or.inr ⟨a, b, lt_of_le_of_ne ha.1 (Ne.symm ha0),
          lt_of_le_of_ne hb.1 (Ne.symm hb0), heq⟩))).elim
  · rintro ⟨rfl, rfl⟩
    simp

/-! ### Compactly contained normal balls -/

/-- The exponential image of a closed tangent ball contained in the exponential domain is
compact. -/
theorem isCompact_riemannianExp_image_closedBall
    (p : M) {r : ℝ} (hr : Metric.closedBall 0 r ⊆ expDomain I M p) :
    IsCompact (riemannianExp I M p '' Metric.closedBall 0 r) := by
  apply (isCompact_closedBall (0 : TangentSpace I p) r).image_of_continuousOn
  exact (continuousOn_riemannianExp (I := I) (M := M) p).mono hr

/-- The exponential image of a tangent sphere contained in the exponential domain is compact. -/
theorem isCompact_riemannianExp_image_sphere
    (p : M) {r : ℝ} (hr : Metric.sphere 0 r ⊆ expDomain I M p) :
    IsCompact (riemannianExp I M p '' Metric.sphere 0 r) := by
  apply (isCompact_sphere (0 : TangentSpace I p) r).image_of_continuousOn
  exact (continuousOn_riemannianExp (I := I) (M := M) p).mono hr

/-- **Normal balls can be chosen compactly contained in a larger normal ball.** More precisely,
there are positive radii `r < R` such that the ball of radius `R` is a normal domain and the
closed ball of radius `r` is contained in it.  The exponential image of that closed ball is
compact.

The nested tangent balls and compact exponential image are inputs to the escape estimate for
curves leaving a normal neighbourhood. -/
theorem exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall
    (p : M) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ IsNormalDomain I M p (Metric.ball 0 R) ∧
      Metric.closedBall 0 r ⊆ Metric.ball 0 R ∧
      IsCompact (riemannianExp I M p '' Metric.closedBall 0 r) := by
  obtain ⟨R, hR, hRnormal⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  refine ⟨R / 2, R, half_pos hR, half_lt_self hR, hRnormal,
    Metric.closedBall_subset_ball (half_lt_self hR), ?_⟩
  exact isCompact_riemannianExp_image_closedBall (I := I) (M := M) p
    ((Metric.closedBall_subset_ball (half_lt_self hR)).trans hRnormal.subset_expDomain)

end

/-! ### The Riemannian logarithm -/

variable (I M) in
/-- The **Riemannian logarithm** at `p` relative to a set `U` of tangent vectors: the logarithm
`CovariantDerivative.log` of the Levi-Civita connection, a chosen preimage in `U` under `exp_p`.
When `U` is a normal domain, it inverts `exp_p` on the normal neighbourhood `exp_p '' U`; outside
that neighbourhood it takes a junk value, so every theorem about its value carries a membership
hypothesis. -/
def riemannianLog (p : M) (U : Set (TangentSpace I p)) : M → TangentSpace I p :=
  (leviCivitaConnection I M).log p U

/-- **The Riemannian logarithm is the logarithm of the Levi-Civita connection.** -/
theorem riemannianLog_eq_log_leviCivitaConnection (p : M) (U : Set (TangentSpace I p)) :
    riemannianLog I M p U = (leviCivitaConnection I M).log p U :=
  (rfl)

/-- The Riemannian logarithm relative to `U` is `invFunOn` for `exp_p` restricted to `U`. -/
theorem riemannianLog_def (p : M) (U : Set (TangentSpace I p)) :
    riemannianLog I M p U = invFunOn (riemannianExp I M p) U := by
  rw [riemannianLog_eq_log_leviCivitaConnection, CovariantDerivative.log_def,
    riemannianExp_eq_exp_leviCivitaConnection]

section

variable {p : M} {U : Set (TangentSpace I p)} {q : M}

/-- The logarithm of a point of `exp_p '' U` lies in `U`. -/
theorem riemannianLog_mem (hq : q ∈ riemannianExp I M p '' U) :
    riemannianLog I M p U q ∈ U := by
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hq
  rw [riemannianLog_eq_log_leviCivitaConnection]
  exact CovariantDerivative.log_mem hq

/-- **The exponential map inverts the logarithm** on `exp_p '' U`. -/
@[simp] theorem riemannianExp_riemannianLog (hq : q ∈ riemannianExp I M p '' U) :
    riemannianExp I M p (riemannianLog I M p U q) = q := by
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hq ⊢
  rw [riemannianLog_eq_log_leviCivitaConnection]
  exact CovariantDerivative.exp_log hq

end

namespace IsNormalDomain

variable {p : M} {U : Set (TangentSpace I p)} {v : TangentSpace I p} {q : M}

/-- If `q ∈ exp_p '' U`, the segment from zero to its logarithm lies in the domain of `exp_p`. -/
theorem smul_riemannianLog_mem_expDomain (h : IsNormalDomain I M p U)
    (hq : q ∈ riemannianExp I M p '' U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • riemannianLog I M p U q ∈ expDomain I M p :=
  h.subset_expDomain (h.smul_mem (riemannianLog_mem hq) hs.1 hs.2)

/-- **The logarithm inverts the exponential map** on a normal domain. -/
@[simp] theorem riemannianLog_riemannianExp (h : IsNormalDomain I M p U) (hv : v ∈ U) :
    riemannianLog I M p U (riemannianExp I M p v) = v := by
  have hinj := h.injOn
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hinj ⊢
  rw [riemannianLog_eq_log_leviCivitaConnection]
  exact CovariantDerivative.log_exp_of_injOn hinj hv

/-- The logarithm does not depend on the normal domain: on the normal neighbourhood of a smaller
set `U ⊆ V`, the logarithms relative to `U` and to the normal domain `V` agree. -/
theorem riemannianLog_eq_of_subset {V : Set (TangentSpace I p)} (h : IsNormalDomain I M p V)
    (hUV : U ⊆ V) (hq : q ∈ riemannianExp I M p '' U) :
    riemannianLog I M p U q = riemannianLog I M p V q := by
  have hinj := h.injOn
  rw [riemannianExp_eq_exp_leviCivitaConnection] at hinj hq
  simp only [riemannianLog_eq_log_leviCivitaConnection]
  exact CovariantDerivative.log_eq_of_subset_of_injOn hinj hUV hq

/-- **The Riemannian logarithm is smooth** on the normal neighbourhood it inverts. -/
theorem contMDiffOn_riemannianLog (h : IsNormalDomain I M p U) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p U)
      (riemannianExp I M p '' U) := by
  rw [riemannianLog_def]
  exact h.isLocalDiffeomorphOn.contMDiffOn_invFunOn h.isOpen h.injOn

/-- The Riemannian logarithm is differentiable at every point of the normal neighbourhood. -/
theorem mdifferentiableAt_riemannianLog (h : IsNormalDomain I M p U)
    (hq : q ∈ riemannianExp I M p '' U) :
    MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q :=
  (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt
    (by simp)

/-- The Riemannian logarithm is continuous on the normal neighbourhood it inverts. -/
theorem continuousOn_riemannianLog (h : IsNormalDomain I M p U) :
    ContinuousOn (riemannianLog I M p U) (riemannianExp I M p '' U) :=
  h.contMDiffOn_riemannianLog.continuousOn

/-- The exponential map and Riemannian logarithm as a partial diffeomorphism from a normal domain
to its normal neighbourhood. -/
def toPartialDiffeomorph (h : IsNormalDomain I M p U) :
    PartialDiffeomorph (modelWithCornersSelf ℝ (TangentSpace I p)) I
      (TangentSpace I p) M ∞ :=
  h.isLocalDiffeomorphOn.partialDiffeomorphOfInjOn h.isOpen h.injOn

/-- The source of the normal-domain partial diffeomorphism is the normal domain. -/
@[simp] theorem toPartialDiffeomorph_source (h : IsNormalDomain I M p U) :
    h.toPartialDiffeomorph.source = U := by
  simp [toPartialDiffeomorph]

/-- The target of the normal-domain partial diffeomorphism is the normal neighbourhood. -/
@[simp] theorem toPartialDiffeomorph_target (h : IsNormalDomain I M p U) :
    h.toPartialDiffeomorph.target = riemannianExp I M p '' U := by
  simp [toPartialDiffeomorph]

/-- The forward map of the normal-domain partial diffeomorphism is the exponential map. -/
@[simp] theorem coe_toPartialDiffeomorph (h : IsNormalDomain I M p U) :
    ⇑h.toPartialDiffeomorph = riemannianExp I M p := by
  simp [toPartialDiffeomorph]

/-- The inverse map of the normal-domain partial diffeomorphism is the Riemannian logarithm. -/
@[simp] theorem toPartialDiffeomorph_symm_apply (h : IsNormalDomain I M p U) (q : M) :
    h.toPartialDiffeomorph.toPartialEquiv.symm q = riemannianLog I M p U q := by
  simp [toPartialDiffeomorph, riemannianLog_def]

/-- The exponential image of a subset of a normal domain is its preimage under the Riemannian
logarithm, within the normal neighbourhood. -/
theorem image_riemannianExp_eq_inter_preimage (h : IsNormalDomain I M p U)
    {s : Set (TangentSpace I p)} (hs : s ⊆ U) :
    riemannianExp I M p '' s = riemannianExp I M p '' U ∩ riemannianLog I M p U ⁻¹' s := by
  have hlog : ⇑h.toPartialDiffeomorph.toPartialEquiv.symm = riemannianLog I M p U :=
    funext h.toPartialDiffeomorph_symm_apply
  have := h.toPartialDiffeomorph.toPartialEquiv.image_eq_target_inter_inv_preimage
    (hs.trans_eq h.toPartialDiffeomorph_source.symm)
  rwa [hlog, h.toPartialDiffeomorph_target, h.coe_toPartialDiffeomorph] at this

/-- A normal neighbourhood is second countable, being homeomorphic to an open subset of the tangent
space; the manifold itself need not be. -/
theorem secondCountableTopology_image (h : IsNormalDomain I M p U) :
    SecondCountableTopology (riemannianExp I M p '' U) := by
  have : ProperSpace (TangentSpace I p) := FiniteDimensional.proper ℝ _
  have := h.toPartialDiffeomorph.toOpenPartialHomeomorph.toHomeomorphSourceTarget.symm
    |>.secondCountableTopology
  rwa [← h.toPartialDiffeomorph_target]

/-- The exponential map precomposed with a linear isomorphism that maps an open set into a normal
domain is a partial diffeomorphism with that open set as source. -/
theorem exists_partialDiffeomorph_riemannianExp_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : IsNormalDomain I M p U) (A : F ≃L[ℝ] TangentSpace I p)
    {s : Set F} (hs : IsOpen s) (hmap : MapsTo A s U) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞,
      Φ.source = s ∧ ⇑Φ = riemannianExp I M p ∘ A := by
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞ (riemannianExp I M p ∘ A) s := by
    intro x
    have hA := A.toDiffeomorph.isLocalDiffeomorph x.val
    rw [ContinuousLinearEquiv.coe_toDiffeomorph] at hA
    exact IsLocalDiffeomorphAt.comp I M hA (h.isLocalDiffeomorphOn ⟨A x, hmap x.property⟩)
  have hinj : InjOn (riemannianExp I M p ∘ A) s := fun x hx y hy hxy ↦
    A.injective (h.injOn (hmap hx) (hmap hy) hxy)
  exact ⟨hlocal.partialDiffeomorphOfInjOn hs hinj,
    hlocal.partialDiffeomorphOfInjOn_source hs hinj,
    hlocal.coe_partialDiffeomorphOfInjOn hs hinj⟩

variable [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The differential of the logarithm at `exp_p v` is a left inverse of the differential of the
exponential map at a vector `v` of the normal domain. -/
theorem mfderiv_riemannianLog_comp_mfderiv_riemannianExp (h : IsNormalDomain I M p U)
    (hv : v ∈ U) :
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p v) ∘L
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  have hq : riemannianExp I M p v ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have heq : riemannianLog I M p U ∘ riemannianExp I M p =ᶠ[𝓝 v] id :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hv) fun u hu ↦ h.riemannianLog_riemannianExp hu
  exact hasMFDerivAt_unique
    ((h.mdifferentiableAt_riemannianLog hq).hasMFDerivAt.comp v
      ((h.isLocalDiffeomorphOn ⟨v, hv⟩).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_id v).congr_of_eventuallyEq_abuse heq)

omit [I.Boundaryless] [T2Space M] in
/-- The differential of the logarithm at `exp_p v` is a right inverse of the differential of the
exponential map at a vector `v` of the normal domain. -/
theorem mfderiv_riemannianExp_comp_mfderiv_riemannianLog (h : IsNormalDomain I M p U)
    (hv : v ∈ U) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v ∘L
        mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p v) =
      ContinuousLinearMap.id ℝ (TangentSpace I (riemannianExp I M p v)) := by
  have hq : riemannianExp I M p v ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have heq : riemannianExp I M p ∘ riemannianLog I M p U =ᶠ[𝓝 (riemannianExp I M p v)] id :=
    Filter.eventually_of_mem (h.isOpen_image.mem_nhds hq) fun q hq ↦
      riemannianExp_riemannianLog hq
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (riemannianLog I M p U (riemannianExp I M p v)) := by
    rw [h.riemannianLog_riemannianExp hv]
    exact (h.isLocalDiffeomorphOn ⟨v, hv⟩).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := hasMFDerivAt_unique
    (hexp.hasMFDerivAt.comp (riemannianExp I M p v)
      (h.mdifferentiableAt_riemannianLog hq).hasMFDerivAt)
    ((hasMFDerivAt_id (riemannianExp I M p v)).congr_of_eventuallyEq_abuse heq)
  rwa [h.riemannianLog_riemannianExp hv] at hcomp

omit [I.Boundaryless] [T2Space M] in
/-- The differential of the logarithm is invertible at every point of the normal
neighbourhood. -/
theorem isInvertible_mfderiv_riemannianLog (h : IsNormalDomain I M p U)
    (hq : q ∈ riemannianExp I M p '' U) :
    (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q).IsInvertible := by
  obtain ⟨v, hv, rfl⟩ := hq
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv)
    (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv)

omit [I.Boundaryless] [T2Space M] in
/-- The logarithm vanishes at the base point. -/
@[simp] theorem riemannianLog_self (h : IsNormalDomain I M p U) :
    riemannianLog I M p U p = 0 := by
  have h0 := h.riemannianLog_riemannianExp h.zero_mem
  rwa [riemannianExp_zero] at h0

/-- **The logarithm of the base point along a radial geodesic.** If `v` lies in the domain of
`exp_p` and `-d(exp_p)_v v` lies in a normal domain `V` at `exp_p v`, then `log_{exp_p v} p` is
the negated arrival velocity `-d(exp_p)_v v`. -/
theorem riemannianLog_eq_neg_mfderiv_riemannianExp_radial
    {V : Set (TangentSpace I (riemannianExp I M p v))}
    (hq : IsNormalDomain I M (riemannianExp I M p v) V) (hv : v ∈ expDomain I M p)
    (hw : -mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v ∈ V) :
    riemannianLog I M (riemannianExp I M p v) V p =
      -mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v := by
  have hrev := riemannianExp_neg_mfderiv_riemannianExp_radial hv
  simpa only [hrev] using hq.riemannianLog_riemannianExp hw

/-- The differential of the logarithm at the base point is the identity. -/
@[simp] theorem mfderiv_riemannianLog_self_apply (h : IsNormalDomain I M p U)
    (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) p v = v := by
  have hcomp := DFunLike.congr_fun
    (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp h.zero_mem) v
  -- The composite runs through `TangentSpace I (riemannianExp I M p 0)`, which is only
  -- definitionally `TangentSpace I p`, so `ContinuousLinearMap.comp_apply` and `id_apply` do not
  -- match syntactically under `rw` or `simp`; unfold the application by defeq instead.
  change mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p 0)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v) = v at hcomp
  rwa [mfderiv_riemannianExp_apply_zero, riemannianExp_zero] at hcomp

/-- The vector-valued differential of the logarithm at the base point is the identity. -/
@[simp] theorem mvfderiv_riemannianLog_self (h : IsNormalDomain I M p U) :
    mvfderiv I (riemannianLog I M p U) p = ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  ext v
  simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, h.mfderiv_riemannianLog_self_apply,
    ContinuousLinearMap.id_apply]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- At the center, composition with the logarithm preserves the scalar differential. -/
theorem mvfderiv_comp_riemannianLog_self (h : IsNormalDomain I M p U)
    (P : TangentSpace I p → ℝ) :
    mvfderiv I (P ∘ riemannianLog I M p U) p = fderiv ℝ P 0 := by
  by_cases hP : DifferentiableAt ℝ P 0
  · have hdP : DifferentiableAt ℝ P (riemannianLog I M p U p) := by
      simpa only [h.riemannianLog_self] using hP
    ext v
    rw [mvfderiv_comp_apply_of_differentiableAt hdP
      (h.mdifferentiableAt_riemannianLog h.self_mem_image), h.mvfderiv_riemannianLog_self,
      ContinuousLinearMap.id_apply, h.riemannianLog_self]
  · have heq : (P ∘ riemannianLog I M p U) ∘ riemannianExp I M p =ᶠ[𝓝 0] P := by
      filter_upwards [h.isOpen.mem_nhds h.zero_mem] with v hv
      simp only [Function.comp_apply, h.riemannianLog_riemannianExp hv]
    have hnot : ¬MDifferentiableAt I 𝓘(ℝ) (P ∘ riemannianLog I M p U) p := by
      intro hcomp
      have hcomp' : MDifferentiableAt I 𝓘(ℝ) (P ∘ riemannianLog I M p U)
          (riemannianExp I M p 0) := by simpa only [riemannianExp_zero] using hcomp
      have hd := hcomp'.comp 0
        ((contMDiffAt_riemannianExp (zero_mem_expDomain p)).mdifferentiableAt (by simp))
      exact hP (heq.mdifferentiableAt_iff.mp hd).differentiableAt
    rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hP, ContinuousLinearMap.comp_zero]

end IsNormalDomain

/-! ### Radial geodesic homotopy on a normal domain -/

section RadialHomotopy

variable (I M) in
/-- The natural domain of the raw radial geodesic homotopy centered at `q` on a tangent set `U`:
pairs `(s, x) ∈ ℝ × M` with `x ∈ exp_q '' U` and `s • log_q x ∈ expDomain`. -/
def radialGeodesicHomotopyDomain (q : M) (U : Set (TangentSpace I q)) : Set (ℝ × M) :=
  {p : ℝ × M | p.2 ∈ riemannianExp I M q '' U ∧
    p.1 • riemannianLog I M q U p.2 ∈ expDomain I M q}

@[simp]
theorem mem_radialGeodesicHomotopyDomain_iff {q : M} {U : Set (TangentSpace I q)} {p : ℝ × M} :
    p ∈ radialGeodesicHomotopyDomain I M q U ↔
      p.2 ∈ riemannianExp I M q '' U ∧ p.1 • riemannianLog I M q U p.2 ∈ expDomain I M q := by
  rw [radialGeodesicHomotopyDomain]
  rfl

variable (I M) in
/-- The raw radial geodesic contraction `H(s, x) = exp_q (s • log_q x)` centered at `q` using a
tangent set `U`. -/
def radialGeodesicHomotopy (q : M) (U : Set (TangentSpace I q)) (p : ℝ × M) : M :=
  riemannianExp I M q (p.1 • riemannianLog I M q U p.2)

theorem radialGeodesicHomotopy_def (q : M) (U : Set (TangentSpace I q)) (p : ℝ × M) :
    radialGeodesicHomotopy I M q U p =
      riemannianExp I M q (p.1 • riemannianLog I M q U p.2) := by
  rw [radialGeodesicHomotopy]

theorem radialGeodesicHomotopy_one_left {q : M} {U : Set (TangentSpace I q)} {x : M}
    (hx : x ∈ riemannianExp I M q '' U) :
    radialGeodesicHomotopy I M q U (1, x) = x := by
  simp [radialGeodesicHomotopy, riemannianExp_riemannianLog hx]

/-- The raw radial geodesic homotopy does not depend on the normal domain: on the normal
neighbourhood of a smaller set `V ⊆ U`, the homotopies relative to `V` and `U` agree. -/
theorem IsNormalDomain.radialGeodesicHomotopy_eq_of_subset {q x : M}
    {U V : Set (TangentSpace I q)} (hq : IsNormalDomain I M q U) (hVU : V ⊆ U)
    (hx : x ∈ riemannianExp I M q '' V) (s : ℝ) :
    radialGeodesicHomotopy I M q V (s, x) = radialGeodesicHomotopy I M q U (s, x) := by
  rw [radialGeodesicHomotopy_def, radialGeodesicHomotopy_def, hq.riemannianLog_eq_of_subset hVU hx]

/-- The raw radial geodesic homotopy at `(s, x)` does not depend on the normal ball radius once `x`
lies in both normal balls. -/
theorem radialGeodesicHomotopy_ball_eq_of_isNormalDomain {q x : M} {r₁ r₂ : ℝ} (s : ℝ)
    (hq₁ : IsNormalDomain I M q (Metric.ball 0 r₁))
    (hq₂ : IsNormalDomain I M q (Metric.ball 0 r₂))
    (hx₁ : x ∈ riemannianExp I M q '' Metric.ball 0 r₁)
    (hx₂ : x ∈ riemannianExp I M q '' Metric.ball 0 r₂) :
    radialGeodesicHomotopy I M q (Metric.ball 0 r₁) (s, x) =
      radialGeodesicHomotopy I M q (Metric.ball 0 r₂) (s, x) := by
  rcases le_total r₁ r₂ with hle | hle
  · exact hq₂.radialGeodesicHomotopy_eq_of_subset (Metric.ball_subset_ball hle) hx₁ s
  · exact (hq₁.radialGeodesicHomotopy_eq_of_subset (Metric.ball_subset_ball hle) hx₂ s).symm

/-- For any subset `W ⊆ exp_q '' U` of a normal neighbourhood, the cylinder `[0, 1] ×ˢ W` lies in
`radialGeodesicHomotopyDomain I M q U`. -/
theorem IsNormalDomain.Icc_prod_subset_radialGeodesicHomotopyDomain {q : M}
    {U : Set (TangentSpace I q)} (hq : IsNormalDomain I M q U) {W : Set M}
    (hW : W ⊆ riemannianExp I M q '' U) :
    Icc (0 : ℝ) 1 ×ˢ W ⊆ radialGeodesicHomotopyDomain I M q U := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  rw [mem_radialGeodesicHomotopyDomain_iff]
  exact ⟨hW hx, hq.smul_riemannianLog_mem_expDomain (hW hx) hs⟩

/-- On a normal domain `U` at `q`, the raw radial geodesic homotopy maps `[0, 1] ×ˢ (exp_q '' U)`
into `exp_q '' U`. -/
theorem IsNormalDomain.mapsTo_radialGeodesicHomotopy {q : M} {U : Set (TangentSpace I q)}
    (hq : IsNormalDomain I M q U) :
    MapsTo (radialGeodesicHomotopy I M q U) (Icc (0 : ℝ) 1 ×ˢ (riemannianExp I M q '' U))
      (riemannianExp I M q '' U) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact ⟨s • riemannianLog I M q U x, hq.smul_mem (riemannianLog_mem hx) hs.1 hs.2, rfl⟩

@[simp]
theorem radialGeodesicHomotopy_zero_left (q : M) (U : Set (TangentSpace I q)) (x : M) :
    radialGeodesicHomotopy I M q U (0, x) = q := by
  simp [radialGeodesicHomotopy]

@[simp]
theorem IsNormalDomain.radialGeodesicHomotopy_self_right {q : M} {U : Set (TangentSpace I q)}
    (hq : IsNormalDomain I M q U) (s : ℝ) :
    radialGeodesicHomotopy I M q U (s, q) = q := by
  simp [radialGeodesicHomotopy, hq.riemannianLog_self]

variable [I.Boundaryless] [T2Space M]

/-- When `U` is a normal domain at `q`, the natural domain of `radialGeodesicHomotopy` is open in
`ℝ × M`. -/
theorem IsNormalDomain.isOpen_radialGeodesicHomotopyDomain {q : M} {U : Set (TangentSpace I q)}
    (hq : IsNormalDomain I M q U) :
    IsOpen (radialGeodesicHomotopyDomain I M q U) := by
  let V := riemannianExp I M q '' U
  have hcont : ContinuousOn (fun p : ℝ × M ↦ p.1 • riemannianLog I M q U p.2) (univ ×ˢ V) :=
    continuousOn_fst.smul (hq.continuousOn_riemannianLog.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hopen := hcont.isOpen_inter_preimage (isOpen_univ.prod hq.isOpen_image) (isOpen_expDomain q)
  have heq : (univ ×ˢ V) ∩
      (fun p : ℝ × M ↦ p.1 • riemannianLog I M q U p.2) ⁻¹' expDomain I M q =
      radialGeodesicHomotopyDomain I M q U := by
    ext ⟨s, x⟩
    simp [radialGeodesicHomotopyDomain, V]
  rwa [← heq]

/-- On a normal domain `U` at `q`, the raw radial geodesic homotopy is smooth on its open domain
`radialGeodesicHomotopyDomain I M q U`. -/
theorem IsNormalDomain.contMDiffOn_radialGeodesicHomotopy {q : M} {U : Set (TangentSpace I q)}
    (hq : IsNormalDomain I M q U) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) I ∞ (radialGeodesicHomotopy I M q U)
      (radialGeodesicHomotopyDomain I M q U) := by
  intro p hp
  rw [mem_radialGeodesicHomotopyDomain_iff] at hp
  have hlog : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, TangentSpace I q) ∞
      (fun u : ℝ × M ↦ riemannianLog I M q U u.2) p :=
    (hq.contMDiffOn_riemannianLog.contMDiffAt
      (hq.isOpen_image.mem_nhds hp.1)).comp p contMDiffAt_snd
  have hsmul : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, TangentSpace I q) ∞
      (fun u : ℝ × M ↦ u.1 • riemannianLog I M q U u.2) p :=
    contMDiffAt_fst.smul hlog
  exact ((contMDiffAt_riemannianExp hp.2).comp p hsmul).contMDiffWithinAt

end RadialHomotopy

end TauCeti.Manifold

namespace MDifferentiableAt

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The Fréchet derivative at `0` of the normal-coordinate representative
`u ↦ log_{f p} (f (exp_p u))` of a map `f : M → N` differentiable at `p` is `df_p`. -/
theorem hasFDerivAt_riemannianLog_comp_riemannianExp_zero {f : M → N} {p : M}
    (hf : MDifferentiableAt I J f p) {V : Set (TangentSpace J (f p))}
    (hN : IsNormalDomain J N (f p) V) :
    HasFDerivAt (fun u ↦ riemannianLog J N (f p) V (f (riemannianExp I M p u)))
      (mfderiv I J f p) 0 := by
  set L : N → TangentSpace J (f p) := riemannianLog J N (f p) V
  have hL : MDifferentiableAt J 𝓘(ℝ, TangentSpace J (f p)) L (f p) :=
    hN.mdifferentiableAt_riemannianLog hN.self_mem_image
  have hLf : MDifferentiableAt I 𝓘(ℝ, TangentSpace J (f p)) (L ∘ f) p := hL.comp p hf
  have h := hasFDerivAt_comp_riemannianExp_zero hLf
  have hderiv : mvfderiv I (L ∘ f) p = mfderiv I J f p := by
    ext v
    rw [mvfderiv_comp_apply p hL hf v, hN.mvfderiv_riemannianLog_self,
      ContinuousLinearMap.id_apply]
  rw [hderiv] at h
  exact h

end MDifferentiableAt

end
