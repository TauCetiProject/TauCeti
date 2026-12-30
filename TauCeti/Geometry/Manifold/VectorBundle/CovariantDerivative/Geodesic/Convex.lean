/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Normal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.VariableBase
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Convex normal sets of a connection

Let `∇` be a connection on the tangent bundle of `M`. A subset `U` of `M` is *convex normal* for `∇`
if it is a normal neighbourhood of each of its points: for every `p ∈ U` there is a normal domain at
`p` whose exponential image is `U`. Any two points of a convex normal set are then joined by exactly
one geodesic that stays in the set. No metric enters, so geodesics of `∇` joining two points of `U`
outside `U` are not excluded, and nothing is minimized.

Whitehead's theorem states that every point of a manifold with a `C¹` connection has arbitrarily
small convex normal neighbourhoods. The neighbourhoods constructed here are Euclidean balls in a
chart. In a chart at `p` the geodesic equation is `x'' = -Γ(x', x')`, so along a geodesic close to
`p` the function `‖x - x(p)‖²` has second derivative `2 ‖x'‖² - 2 ⟪x - x(p), Γ(x', x')⟫ ≥ 0`. This
function is therefore convex along the geodesic, which cannot leave a small ball around `p` between
two of its points.

The normal domain at `p` with image a convex normal set `U` is unique. It is
`CovariantDerivative.segmentDomain`, the set of vectors `v` for which the geodesic segment
`t ↦ exp_p (t v)`, `0 ≤ t ≤ 1`, stays in `U`.

## Main definitions

* `CovariantDerivative.segmentDomain`: the tangent vectors at `p` whose geodesic segment stays in
  `U`.
* `CovariantDerivative.IsConvexNormal`: **convex normal sets.**

## Main results

* `CovariantDerivative.IsConvexNormal.isNormalDomain_segmentDomain` and
  `CovariantDerivative.IsConvexNormal.image_exp_segmentDomain`: the segment domain of a convex
  normal set is a normal domain with image the whole set.
* `CovariantDerivative.IsConvexNormal.isGeodesicOn_exp_smul_log` and
  `CovariantDerivative.IsConvexNormal.eqOn_of_isGeodesicOn`: **existence and uniqueness of the
  geodesic** in a convex normal set between two of its points.
* `CovariantDerivative.IsConvexNormal.inter`: the intersection of two convex normal subsets of a
  convex normal set is convex normal.
* `CovariantDerivative.IsConvexNormal.contMDiffOn_log` and
  `CovariantDerivative.IsConvexNormal.contMDiffOn_exp_smul_log`: for a `C^n` connection, the
  initial velocity of the geodesic between two points and the geodesic itself are `C^n` functions of
  the endpoints, where the differentials of the exponential maps are invertible.
* `CovariantDerivative.exists_isConvexNormal_subset` and
  `CovariantDerivative.hasBasis_nhds_isConvexNormal`: **Whitehead's theorem**, the convex normal
  neighbourhoods of a point on which these differentials are invertible form a neighbourhood basis.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III,
  §8.
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex`: strongly geodesically convex subsets of a
  Riemannian manifold, a condition on minimizing geodesics.
-/

public section

open Bundle Function Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions

variable [IsManifold I 2 M] (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  {p : M} {U V : Set M} {v : TangentSpace I p}

/-- **The segment domain** of a set `U` at `p`: the vectors `v` in the domain of the exponential map
at `p` for which the geodesic segment `t ↦ exp_p (t v)`, `0 ≤ t ≤ 1`, stays in `U`. -/
def segmentDomain (p : M) (U : Set M) : Set (TangentSpace I p) :=
  {v | v ∈ cov.expDomain p ∧ ∀ t ∈ Icc (0 : ℝ) 1, cov.exp p (t • v) ∈ U}

/-- A vector lies in the segment domain of `U` when its geodesic segment is defined and stays in
`U`. -/
theorem mem_segmentDomain :
    v ∈ cov.segmentDomain p U ↔
      v ∈ cov.expDomain p ∧ ∀ t ∈ Icc (0 : ℝ) 1, cov.exp p (t • v) ∈ U :=
  Iff.rfl

/-- The segment domain lies in the domain of the exponential map. -/
theorem segmentDomain_subset_expDomain : cov.segmentDomain p U ⊆ cov.expDomain p :=
  fun _ hv ↦ hv.1

/-- The segment domain of a larger set is larger. -/
@[gcongr]
theorem segmentDomain_mono (h : U ⊆ V) : cov.segmentDomain p U ⊆ cov.segmentDomain p V :=
  fun _ hv ↦ ⟨hv.1, fun t ht ↦ h (hv.2 t ht)⟩

/-- The segment domain of an intersection is the intersection of the segment domains. -/
@[simp]
theorem segmentDomain_inter :
    cov.segmentDomain p (U ∩ V) = cov.segmentDomain p U ∩ cov.segmentDomain p V := by
  ext v
  simp only [mem_segmentDomain, mem_inter_iff, forall₂_and]
  tauto

/-- **A convex normal set** of the connection `cov`: a set `U` which is a normal neighbourhood of
each of its points, that is, for every `p ∈ U` there is a normal domain at `p` whose image under the
exponential map is `U`. Two points of such a set are joined by exactly one geodesic in the set.
The empty set is convex normal. -/
def IsConvexNormal (U : Set M) : Prop :=
  ∀ p ∈ U, ∃ D : Set (TangentSpace I p), cov.IsNormalDomain p D ∧ cov.exp p '' D = U

/-- A set is convex normal when it is the exponential image of a normal domain at each of its
points. -/
theorem isConvexNormal_iff :
    cov.IsConvexNormal U ↔
      ∀ p ∈ U, ∃ D : Set (TangentSpace I p), cov.IsNormalDomain p D ∧ cov.exp p '' D = U :=
  Iff.rfl

/-- The empty set is convex normal. -/
@[simp]
theorem isConvexNormal_empty : cov.IsConvexNormal ∅ :=
  fun _ hp ↦ hp.elim

end Definitions

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {p q : M} {U V W : Set M}

section Basic

variable [ContMDiffCovariantDerivative cov 1]

omit [I.Boundaryless] in
/-- A convex normal set is open. -/
theorem IsConvexNormal.isOpen (hU : cov.IsConvexNormal U) : IsOpen U :=
  isOpen_iff_mem_nhds.2 fun p hp ↦ by
    obtain ⟨D, hD, rfl⟩ := hU p hp
    exact hD.image_mem_nhds

/-- A normal domain is the segment domain of its normal neighbourhood. -/
theorem IsNormalDomain.segmentDomain_image {D : Set (TangentSpace I p)}
    (hD : cov.IsNormalDomain p D) : cov.segmentDomain p (cov.exp p '' D) = D :=
  ext fun _ ↦ hD.mem_iff.symm

/-- **The segment domain of a convex normal set is a normal domain** at each of its points. -/
theorem IsConvexNormal.isNormalDomain_segmentDomain (hU : cov.IsConvexNormal U) (hp : p ∈ U) :
    cov.IsNormalDomain p (cov.segmentDomain p U) := by
  obtain ⟨D, hD, rfl⟩ := hU p hp
  rwa [hD.segmentDomain_image]

/-- The exponential map at a point of a convex normal set maps the segment domain onto the whole
set. -/
theorem IsConvexNormal.image_exp_segmentDomain (hU : cov.IsConvexNormal U) (hp : p ∈ U) :
    cov.exp p '' cov.segmentDomain p U = U := by
  obtain ⟨D, hD, hDU⟩ := hU p hp
  rw [← hDU, hD.segmentDomain_image]

/-- The initial velocity `log_p q` of the geodesic between two points of a convex normal set lies in
the segment domain. -/
theorem IsConvexNormal.log_mem_segmentDomain (hU : cov.IsConvexNormal U) (hp : p ∈ U)
    (hq : q ∈ U) : cov.log p (cov.segmentDomain p U) q ∈ cov.segmentDomain p U :=
  log_mem ((hU.image_exp_segmentDomain hp).symm ▸ hq)

/-- In a convex normal set, `exp_p (log_p q) = q`. -/
theorem IsConvexNormal.exp_log (hU : cov.IsConvexNormal U) (hp : p ∈ U) (hq : q ∈ U) :
    cov.exp p (cov.log p (cov.segmentDomain p U) q) = q :=
  CovariantDerivative.exp_log ((hU.image_exp_segmentDomain hp).symm ▸ hq)

/-- **Existence of the geodesic between two points of a convex normal set**: the curve
`t ↦ exp_p (t log_p q)` is a geodesic on `[0, 1]`. It starts at `p`, ends at `q` by
`CovariantDerivative.IsConvexNormal.exp_log`, and stays in the set by
`CovariantDerivative.IsConvexNormal.mapsTo_exp_smul_log`. -/
theorem IsConvexNormal.isGeodesicOn_exp_smul_log (hU : cov.IsConvexNormal U) (hp : p ∈ U)
    (hq : q ∈ U) :
    cov.IsGeodesicOn (fun t : ℝ ↦ cov.exp p (t • cov.log p (cov.segmentDomain p U) q))
      (Icc 0 1) :=
  (hU.isNormalDomain_segmentDomain hp).isGeodesicOn_exp_smul_Icc (hU.log_mem_segmentDomain hp hq)

/-- The geodesic `t ↦ exp_p (t log_p q)`, `0 ≤ t ≤ 1`, between two points of a convex normal set
stays in the set. -/
theorem IsConvexNormal.mapsTo_exp_smul_log (hU : cov.IsConvexNormal U) (hp : p ∈ U) (hq : q ∈ U) :
    MapsTo (fun t : ℝ ↦ cov.exp p (t • cov.log p (cov.segmentDomain p U) q)) (Icc 0 1) U :=
  (hU.log_mem_segmentDomain hp hq).2

/-- **Uniqueness of the geodesic between two points of a convex normal set**: two geodesics on
`[0, 1]` in the set with the same endpoints agree. -/
theorem IsConvexNormal.eqOn_of_isGeodesicOn (hU : cov.IsConvexNormal U) {γ δ : ℝ → M}
    (hγ : cov.IsGeodesicOn γ (Icc 0 1)) (hδ : cov.IsGeodesicOn δ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) (hδU : MapsTo δ (Icc 0 1) U) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1) :
    EqOn γ δ (Icc 0 1) := by
  have hp : δ 0 ∈ U := hδU (left_mem_Icc.2 zero_le_one)
  have hD := hU.isNormalDomain_segmentDomain hp
  have himage := hU.image_exp_segmentDomain hp
  have hγ' := hD.eqOn_exp_smul_log hγ h0 (by rwa [himage])
  rw [h1] at hγ'
  exact hγ'.trans (hD.eqOn_exp_smul_log hδ rfl (by rwa [himage])).symm

/-- A nonempty convex normal set is path connected. -/
theorem IsConvexNormal.isPathConnected (hU : cov.IsConvexNormal U) (hne : U.Nonempty) :
    IsPathConnected U := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hp, fun {q} hq ↦ JoinedIn.ofLine
    (f := fun t : ℝ ↦ cov.exp p (t • cov.log p (cov.segmentDomain p U) q))
    (hU.isGeodesicOn_exp_smul_log hp hq).continuousOn (by simp) ?_
    (hU.mapsTo_exp_smul_log hp hq).image_subset⟩
  simpa only [one_smul] using hU.exp_log hp hq

/-- **Intersections.** The intersection of two convex normal subsets of a convex normal set is
convex normal. In general the geodesics in the two subsets between two common points can differ, as
for two overlapping arcs that cover a circle. -/
theorem IsConvexNormal.inter (hW : cov.IsConvexNormal W) (hU : cov.IsConvexNormal U)
    (hV : cov.IsConvexNormal V) (hUW : U ⊆ W) (hVW : V ⊆ W) : cov.IsConvexNormal (U ∩ V) := by
  rintro p ⟨hpU, hpV⟩
  have hDU := hU.isNormalDomain_segmentDomain hpU
  have hDV := hV.isNormalDomain_segmentDomain hpV
  have hDW := hW.isNormalDomain_segmentDomain (hUW hpU)
  refine ⟨cov.segmentDomain p U ∩ cov.segmentDomain p V,
    hDU.mono inter_subset_left (hDU.isOpen.inter hDV.isOpen) ⟨hDU.zero_mem, hDV.zero_mem⟩
      (hDU.starConvex.inter hDV.starConvex), ?_⟩
  -- Both segment domains lie in that of `W`, on which `exp_p` is injective.
  rw [hDW.injOn.image_inter (cov.segmentDomain_mono hUW) (cov.segmentDomain_mono hVW),
    hU.image_exp_segmentDomain hpU, hV.image_exp_segmentDomain hpV]

end Basic

/-! ### Dependence on the endpoints -/

section Regularity

/-- The tangent vectors whose geodesic segment stays in an open set form an open subset of the
tangent bundle. -/
theorem isOpen_setOf_mem_segmentDomain [ContMDiffCovariantDerivative cov 1] (hU : IsOpen U) :
    IsOpen {z : TangentBundle I M | z.snd ∈ cov.segmentDomain z.proj U} := by
  let D : Set (TangentBundle I M × ℝ) := {x | x.2 ∈ cov.geodesicInterval x.1.proj x.1.snd} ∩
    (fun x ↦ cov.maximalGeodesic x.1.proj x.1.snd x.2) ⁻¹' U
  have hD : IsOpen D := (cov.contMDiffOn_maximalGeodesic (n := 1) le_rfl).continuousOn
    |>.isOpen_inter_preimage cov.isOpen_setOfPred_mem_geodesicInterval hU
  have hmem (z : TangentBundle I M) :
      z.snd ∈ cov.segmentDomain z.proj U ↔ ∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∈ D := by
    simp only [mem_segmentDomain, CovariantDerivative.exp_smul,
      CovariantDerivative.mem_expDomain_iff]
    exact ⟨fun h t ht ↦ ⟨(cov.ordConnected_geodesicInterval _ _).out
      (cov.zero_mem_geodesicInterval _ _) h.1 ht, h.2 t ht⟩,
      fun h ↦ ⟨(h 1 (right_mem_Icc.2 zero_le_one)).1, fun t ht ↦ (h t ht).2⟩⟩
  simp only [hmem]
  exact isOpen_iff_eventually.2 fun z hz ↦ isCompact_Icc.eventually_forall_of_forall_eventually
    fun t ht ↦ hD.mem_nhds (hz t ht)

variable {n : ℕ∞}

/-- **Dependence of the initial velocity on the endpoints.** Let `U` be a convex normal set of a
`C^n` connection, `1 ≤ n ≤ ∞`, such that the differentials of the exponential maps at points of `U`
are invertible on the segment domains. Then the initial velocity `log_p q ∈ T_p M` of the geodesic
in `U` from `p` to `q` is a `C^n` function of `(p, q) ∈ U × U`, with values in the tangent
bundle. -/
theorem IsConvexNormal.contMDiffOn_log (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (hU : cov.IsConvexNormal U)
    (hinv : ∀ p ∈ U, ∀ v ∈ cov.segmentDomain p U, (cov.mfderivExp p v).IsInvertible) :
    ContMDiffOn (I.prod I) I.tangent n
      (fun x : M × M ↦ TotalSpace.mk' E x.1 (cov.log x.1 (cov.segmentDomain x.1 U) x.2))
      (U ×ˢ U) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  intro x hx
  have : Nonempty (TangentBundle I M) := ⟨⟨x.1, 0⟩⟩
  let F := fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)
  let D := {z : TangentBundle I M | z.snd ∈ cov.segmentDomain z.proj U}
  have hproj {z : TangentBundle I M} (hz : z ∈ D) : z.proj ∈ U := by
    simpa using hz.2 0 (left_mem_Icc.2 zero_le_one)
  have hinj : InjOn F D := by
    rintro ⟨p, v⟩ hv ⟨p', v'⟩ hv' h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact congrArg (TotalSpace.mk p)
      ((hU.isNormalDomain_segmentDomain (hproj hv)).injOn hv hv' h)
  have hloc : IsLocalDiffeomorphOn I.tangent (I.prod I) n F D := fun z ↦
    (cov.isLocalDiffeomorphAt_prodMk_proj_exp_iff hn z.property.1).2
      (hinv _ (hproj z.property) _ z.property)
  -- The map in the statement is the inverse of `F` on `D`.
  have hlogD {y : M × M} (hy : y ∈ U ×ˢ U) :
      (TotalSpace.mk' E y.1 (cov.log y.1 (cov.segmentDomain y.1 U) y.2) : TangentBundle I M) ∈ D :=
    hU.log_mem_segmentDomain hy.1 hy.2
  have hFlog {y : M × M} (hy : y ∈ U ×ˢ U) :
      F (TotalSpace.mk' E y.1 (cov.log y.1 (cov.segmentDomain y.1 U) y.2)) = y :=
    Prod.ext rfl (hU.exp_log hy.1 hy.2)
  have hinvFun : EqOn
      (fun x : M × M ↦ TotalSpace.mk' E x.1 (cov.log x.1 (cov.segmentDomain x.1 U) x.2))
      (invFunOn F D) (U ×ˢ U) := fun y hy ↦
    (hinj.leftInvOn_invFunOn (hlogD hy)).symm.trans (congrArg (invFunOn F D) (hFlog hy))
  have himage : U ×ˢ U ⊆ F '' D := fun y hy ↦ ⟨_, hlogD hy, hFlog hy⟩
  exact ((hloc.contMDiffOn_invFunOn (isOpen_setOf_mem_segmentDomain hU.isOpen) hinj).mono
    himage).congr hinvFun x hx

/-- **Dependence of geodesics on the endpoints.** Under the hypotheses of
`CovariantDerivative.IsConvexNormal.contMDiffOn_log`, the point `exp_p (t log_p q)` at time `t` of
the geodesic in `U` from `p` to `q` is a `C^n` function of `((p, q), t) ∈ (U × U) × [0, 1]`. -/
theorem IsConvexNormal.contMDiffOn_exp_smul_log (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (hU : cov.IsConvexNormal U)
    (hinv : ∀ p ∈ U, ∀ v ∈ cov.segmentDomain p U, (cov.mfderivExp p v).IsInvertible) :
    ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I n
      (fun x : (M × M) × ℝ ↦
        cov.exp x.1.1 (x.2 • cov.log x.1.1 (cov.segmentDomain x.1.1 U) x.1.2))
      ((U ×ˢ U) ×ˢ Icc 0 1) := by
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov n).one_of_one_le hn
  simp only [CovariantDerivative.exp_smul]
  have hlog := (hU.contMDiffOn_log hn hinv).comp
    (contMDiffOn_fst (I := I.prod I) (J := 𝓘(ℝ, ℝ)) (s := (U ×ˢ U) ×ˢ Icc (0 : ℝ) 1))
    fun x hx ↦ hx.1
  exact (cov.contMDiffOn_maximalGeodesic hn).comp (hlog.prodMk contMDiffOn_snd)
    fun x hx ↦ (hU.isNormalDomain_segmentDomain hx.1.1).mem_geodesicInterval
      (hU.log_mem_segmentDomain hx.1.1 hx.1.2) hx.2.1 hx.2.2

end Regularity

/-! ### Existence -/

section Existence

variable [ContMDiffCovariantDerivative cov 1]

omit [I.Boundaryless] in
variable (cov) in
/-- Near `p`, the squared Euclidean distance to `p` in the chart at `p` is convex along
geodesics. -/
private theorem exists_isOpen_convexOn_norm_sq_extChartAt (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∀ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) W →
        ConvexOn ℝ (Icc 0 1) fun t ↦
          ‖toEuclidean (extChartAt I p (γ t)) - toEuclidean (extChartAt I p p)‖ ^ 2 := by
  let e := trivializationAt E (TangentSpace I) p
  let φ := extChartAt I p
  let T := toEuclidean (E := E)
  let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  -- Close to `p`, the Christoffel map is bounded by `N`.
  have hΓ : ContinuousAt Γ p := by
    have : ContMDiffVectorBundle ((0 : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I := by
      rw [zero_add]
      infer_instance
    have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := 0) e.open_baseSet
    exact (contMDiffOn_christoffelMap (n := 0) (Module.finBasis ℝ E) _).continuousOn.continuousAt
      (e.open_baseSet.mem_nhds hpe)
  set N := ‖Γ p‖ + 1
  set K := ‖T.toContinuousLinearMap‖ * N * ‖T.symm.toContinuousLinearMap‖ ^ 2
  have hφ : ContinuousAt (fun y ↦ K * ‖T (φ y) - T (φ p)‖) p :=
    (((T.continuous.continuousAt.comp (continuousAt_extChartAt p)).sub
      continuousAt_const).norm).const_mul K
  have hsource : ∀ᶠ y in 𝓝 p, y ∈ φ.source :=
    (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)
  have hbase : ∀ᶠ y in 𝓝 p, y ∈ e.baseSet := e.open_baseSet.mem_nhds hpe
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 <|
    hsource.and <| hbase.and <| (hΓ.norm.eventually_lt_const (lt_add_one _)).and
      (hφ.eventually_lt_const (by simp : K * ‖T (φ p) - T (φ p)‖ < 1))
  refine ⟨W, hWo, hpW, fun y hy ↦ (hW y hy).1, fun γ hγ hmaps ↦ ?_⟩
  -- `x` is the geodesic in the chart, with derivatives `x'` and `x''` on `(0, 1)`.
  set J : Set ℝ := Ioo 0 1
  let x := φ ∘ γ
  let x' := derivWithin x J
  let x'' := derivWithin x' J
  have hγJ := hγ.mono (uniqueDiffOn_Ioo 0 1) Ioo_subset_Icc_self
  have hx : ContDiffOn ℝ 2 x J := contMDiffOn_iff_contDiffOn.1 <|
    (contMDiffOn_extChartAt (I := I) (x := p) (n := 2)).comp hγJ.contMDiffOn fun t ht ↦ by
      rw [mem_preimage, ← extChartAt_source (I := I)]
      exact (hW _ (hmaps (Ioo_subset_Icc_self ht))).1
  have hx' (t : ℝ) (ht : t ∈ J) : HasDerivAt x (x' t) t :=
    (hx.differentiableOn two_ne_zero t ht).hasDerivWithinAt.hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hx'' (t : ℝ) (ht : t ∈ J) : HasDerivAt x' (x'' t) t :=
    ((hx.derivWithin (uniqueDiffOn_Ioo 0 1) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero t ht).hasDerivWithinAt.hasDerivAt (isOpen_Ioo.mem_nhds ht)
  -- The geodesic equation in the chart.
  have hgeo (t : ℝ) (ht : t ∈ J) : x'' t = -Γ (γ t) (x' t) (x' t) := by
    have hbase := (hW _ (hmaps (Ioo_subset_Icc_self ht))).2.1
    have h := accelerationWithin_eq_symmL cov γ hγJ.uniqueDiffOn hγJ.contMDiffOn ht hbase
    rw [hγJ.accelerationWithin_eq_zero t ht] at h
    have h' := congrArg (e.continuousLinearMapAt ℝ (γ t)) h
    rw [e.continuousLinearMapAt_symmL (R := ℝ) hbase, map_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'.symm
  let g := fun t ↦ ‖T (x t) - T (φ p)‖ ^ 2
  let g' := fun t ↦ 2 * inner ℝ (T (x t) - T (φ p)) (T (x' t))
  have hTx (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s ↦ T (x s) - T (φ p)) (T (x' t)) t :=
    (T.hasFDerivAt.comp_hasDerivAt t (hx' t ht)).sub_const _
  have hg (t : ℝ) (ht : t ∈ J) : HasDerivAt g (g' t) t := (hTx t ht).norm_sq
  have hg' (t : ℝ) (ht : t ∈ J) : HasDerivAt g'
      (2 * (inner ℝ (T (x t) - T (φ p)) (T (x'' t)) + inner ℝ (T (x' t)) (T (x' t)))) t :=
    ((hTx t ht).inner ℝ (T.hasFDerivAt.comp_hasDerivAt t (hx'' t ht))).const_mul 2
  have hderiv : EqOn (deriv g) g' J := fun t ht ↦ (hg t ht).deriv
  have hcont : ContinuousOn g (Icc 0 1) := by
    have hφγ : ContinuousOn (φ ∘ γ) (Icc 0 1) :=
      (continuousOn_extChartAt p).comp hγ.continuousOn fun t ht ↦ (hW _ (hmaps ht)).1
    exact ((T.continuous.comp_continuousOn hφγ).sub continuousOn_const).norm.pow 2
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont ?_ ?_ ?_ <;> rw [interior_Icc]
  · exact fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt
  · exact DifferentiableOn.congr
      (fun t ht ↦ (hg' t ht).differentiableAt.differentiableWithinAt) hderiv
  · intro t ht
    have hd2 : deriv^[2] g t = _ :=
      ((hderiv.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq).trans (hg' t ht).deriv
    refine le_of_le_of_eq ?_ hd2.symm
    obtain ⟨-, -, hN, hK⟩ := hW _ (hmaps (Ioo_subset_Icc_self ht))
    set a := x' t
    set y := γ t
    have ha : ‖a‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T a‖ := by
      simpa using T.symm.toContinuousLinearMap.le_opNorm (T a)
    have hTΓ : ‖T (Γ y a a)‖ ≤ K * ‖T a‖ ^ 2 := calc
      ‖T (Γ y a a)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖Γ y a a‖ := T.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖T.toContinuousLinearMap‖ * (N * (‖T.symm.toContinuousLinearMap‖ * ‖T a‖) *
          (‖T.symm.toContinuousLinearMap‖ * ‖T a‖)) := by
        gcongr
        exact ((Γ y).le_opNorm₂ a a).trans (by gcongr)
      _ = K * ‖T a‖ ^ 2 := by ring
    have hinner : |inner ℝ (T (x t) - T (φ p)) (T (Γ y a a))| ≤ ‖T a‖ ^ 2 := calc
      _ ≤ ‖T (x t) - T (φ p)‖ * (K * ‖T a‖ ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = (K * ‖T (x t) - T (φ p)‖) * ‖T a‖ ^ 2 := by ring
      _ ≤ 1 * ‖T a‖ ^ 2 := by gcongr; exact hK.le
      _ = ‖T a‖ ^ 2 := one_mul _
    rw [hgeo t ht, map_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [le_abs_self (inner ℝ (T (x t) - T (φ p)) (T (Γ y a a)))]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/-- A neighbourhood of a zero vector in the tangent bundle contains an open neighbourhood that meets
each fibre in a star-shaped set and contains the zero vector over each of its base points. -/
private theorem exists_isOpen_subset_forall_smul_mem {O : Set (TangentBundle I M)}
    (hO : O ∈ 𝓝 (⟨p, 0⟩ : TangentBundle I M)) :
    ∃ A : Set M, IsOpen A ∧ p ∈ A ∧ ∃ S ⊆ O, IsOpen S ∧
      (∀ q ∈ A, (⟨q, 0⟩ : TangentBundle I M) ∈ S) ∧
      ∀ (q : M) (v : TangentSpace I q), (⟨q, v⟩ : TangentBundle I M) ∈ S → ∀ t ∈ Icc (0 : ℝ) 1,
        (⟨q, t • v⟩ : TangentBundle I M) ∈ S := by
  let e := trivializationAt E (TangentSpace I) p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p
  have hcoord {q : M} (hq : q ∈ e.baseSet) (v : TangentSpace I q) :
      e ⟨q, v⟩ = (q, e.continuousLinearMapAt ℝ q v) :=
    Prod.ext (e.coe_fst' hq) (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq v).symm
  have hsrc : (⟨p, 0⟩ : TangentBundle I M) ∈ e.source := e.mem_source.2 hpe
  -- In the trivialization at `p`, take a product of an open set and a ball.
  have himage : e.toOpenPartialHomeomorph '' (e.source ∩ O) ∈ 𝓝 (p, (0 : E)) := by
    have h := e.toOpenPartialHomeomorph.image_mem_nhds hsrc
      (Filter.inter_mem (e.open_source.mem_nhds hsrc) hO)
    simpa [hcoord hpe] using h
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 himage
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨A', hA'A, hA', hpA'⟩ := mem_nhds_iff.1 (Filter.inter_mem hA (e.open_baseSet.mem_nhds hpe))
  have hmem {q : M} (hq : q ∈ e.baseSet) (v : TangentSpace I q) :
      (⟨q, v⟩ : TangentBundle I M) ∈ e.source ∩ e ⁻¹' (A' ×ˢ Metric.ball 0 r) ↔
        q ∈ A' ∧ ‖e.continuousLinearMapAt ℝ q v‖ < r := by
    simp only [mem_inter_iff, e.mem_source, hq, true_and, mem_preimage, hcoord hq, mem_prod,
      mem_ball_zero_iff]
  refine ⟨A', hA', hpA', e.source ∩ e ⁻¹' (A' ×ˢ Metric.ball 0 r), ?_,
    e.continuousOn.isOpen_inter_preimage e.open_source (hA'.prod Metric.isOpen_ball), ?_, ?_⟩
  · rintro z ⟨hz, hzA, hzr⟩
    obtain ⟨z', ⟨hz', hz'O⟩, h⟩ := hAB (mk_mem_prod (hA'A hzA).1 (hball hzr))
    rwa [← e.injOn hz' hz h]
  · intro q hq
    simpa [hmem (hA'A hq).2] using ⟨hq, hr⟩
  · intro q v hv t ht
    have hq : q ∈ e.baseSet := e.mem_source.1 hv.1
    rw [hmem hq] at hv ⊢
    refine ⟨hv.1, ?_⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv.2

variable (cov) in
/-- **Whitehead's theorem: existence of convex normal neighbourhoods.** For a `C¹` connection on a
smooth Hausdorff manifold without boundary, every neighbourhood of a point `p` contains a convex
normal neighbourhood `U` of `p` such that the differentials of the exponential maps at the points of
`U` are invertible on the segment domains of `U`. -/
theorem exists_isConvexNormal_subset {G : Set M} (hG : G ∈ 𝓝 p) :
    ∃ U ⊆ G, p ∈ U ∧ cov.IsConvexNormal U ∧
      ∀ q ∈ U, ∀ v ∈ cov.segmentDomain q U, (cov.mfderivExp q v).IsInvertible := by
  let F := fun z : TangentBundle I M ↦ (z.proj, cov.exp z.proj z.snd)
  let φ := extChartAt I p
  let T := toEuclidean (E := E)
  let z₀ : TangentBundle I M := ⟨p, 0⟩
  obtain ⟨W, hWo, hpW, hWφ, hconv⟩ := cov.exists_isOpen_convexOn_norm_sq_extChartAt p
  -- On `S`, the map `F` is an injective local diffeomorphism and `exp` takes values in `W`.
  have hloc := cov.isLocalDiffeomorphAt_prodMk_proj_exp_zero (n := 1) le_rfl p
  have hF₀ : F z₀ = (p, p) := Prod.ext rfl (cov.exp_zero p)
  obtain ⟨O, hO, hinj⟩ := hloc.exists_mem_nhds_injOn
  have hdom : {z : TangentBundle I M | z.snd ∈ cov.expDomain z.proj} ∈ 𝓝 z₀ :=
    cov.isOpen_setOfPred_mem_expDomain.mem_nhds (cov.zero_mem_expDomain p)
  have hW₀ : (F z₀).2 ∈ W := by rwa [hF₀]
  have hexpW : ∀ᶠ z in 𝓝 z₀, (F z).2 ∈ W :=
    (continuous_snd.continuousAt.comp hloc.contMDiffAt.continuousAt).eventually_mem
      (hWo.mem_nhds hW₀)
  obtain ⟨A, hAo, hpA, S, hSO, hSo, hS0, hSsmul⟩ := exists_isOpen_subset_forall_smul_mem
    (Filter.inter_mem hO (Filter.inter_mem hdom (hexpW.and hloc.eventually)))
  have hFS : F '' S ∈ 𝓝 (p, p) := by
    have hlocS : IsLocalDiffeomorphOn I.tangent (I.prod I) (1 : ℕ∞) F S := fun z ↦
      (hSO z.property).2.2.2
    exact (hlocS.isLocalHomeomorphOn.isOpen_image hSo).mem_nhds ⟨z₀, hS0 p hpA, hF₀⟩
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.1 hFS
  -- `U` is a small Euclidean ball around `p` in the chart at `p`.
  obtain ⟨U, δ, hδ, hUdef, hUo, hUsub⟩ : ∃ (U : Set M) (δ : ℝ), 0 < δ ∧
      U = φ.source ∩ (T ∘ φ) ⁻¹' Metric.ball (T (φ p)) δ ∧ IsOpen U ∧
        U ⊆ G ∩ (W₁ ∩ W₂) ∩ A := by
    have hN : G ∩ (W₁ ∩ W₂) ∩ A ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem hG (Filter.inter_mem hW₁ hW₂)) (hAo.mem_nhds hpA)
    have hcont : ContinuousAt (φ.symm ∘ T.symm) (T (φ p)) := by
      refine ContinuousAt.comp ?_ T.symm.continuous.continuousAt
      rw [T.symm_apply_apply]
      exact continuousAt_extChartAt_symm p
    have hcenter : (φ.symm ∘ T.symm) (T (φ p)) = p := by
      rw [comp_apply, T.symm_apply_apply, φ.left_inv (mem_extChartAt_source p)]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      (hcenter.symm ▸ hN))
    exact ⟨_, δ, hδ, rfl, (T.continuous.comp_continuousOn (continuousOn_extChartAt p))
      |>.isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball, fun y hy ↦ by
        simpa [φ.left_inv hy.1] using hball hy.2⟩
  have hmemU {y : M} : y ∈ U ↔ y ∈ φ.source ∧ ‖T (φ y) - T (φ p)‖ ^ 2 < δ ^ 2 := by
    rw [hUdef, sq_lt_sq₀ (norm_nonneg _) hδ.le]
    simp [dist_eq_norm]
  have hpU : p ∈ U := hmemU.2 ⟨mem_extChartAt_source p, by simpa using pow_pos hδ 2⟩
  -- The normal domain at `q ∈ U` consists of the vectors in `S` which `exp_q` maps into `U`.
  have hnormal (q : M) (hq : q ∈ U) : ∃ D : Set (TangentSpace I q),
      cov.IsNormalDomain q D ∧ cov.exp q '' D = U ∧
        ∀ v ∈ D, (cov.mfderivExp q v).IsInvertible := by
    let D : Set (TangentSpace I q) := {v | (⟨q, v⟩ : TangentBundle I M) ∈ S} ∩ cov.exp q ⁻¹' U
    have hDdom : {v | (⟨q, v⟩ : TangentBundle I M) ∈ S} ⊆ cov.expDomain q :=
      fun v hv ↦ (hSO hv).2.1
    have hDinv (v : TangentSpace I q) (hv : v ∈ D) : (cov.mfderivExp q v).IsInvertible :=
      (cov.isLocalDiffeomorphAt_prodMk_proj_exp_iff le_rfl (hDdom hv.1)).1 (hSO hv.1).2.2.2
    refine ⟨D, isNormalDomain_of_isInvertible_mfderivExp ?_ ?_ ?_ (fun v hv ↦ hDdom hv.1) ?_ hDinv,
      ?_, hDinv⟩
    · exact ((cov.continuousOn_exp q).mono hDdom).isOpen_inter_preimage
        (hSo.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) q)) hUo
    · exact ⟨hS0 q (hUsub hq).2, by simpa using hq⟩
    · -- The geodesic segment of `v ∈ D` stays in `U` by convexity of the squared distance.
      refine starConvex_zero_iff.2 fun v hv t ht₀ ht₁ ↦ ⟨hSsmul q v hv.1 t ⟨ht₀, ht₁⟩, ?_⟩
      have hW (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : cov.exp q (s • v) ∈ W :=
        (hSO (hSsmul q v hv.1 s hs)).2.2.1
      have hgeo : cov.IsGeodesicOn (fun s : ℝ ↦ cov.exp q (s • v)) (Icc 0 1) :=
        (cov.isGeodesicOn_exp_smul q v).mono (uniqueDiffOn_Icc zero_lt_one) fun s hs ↦
          cov.smul_mem_expDomain_iff.1 (hDdom (hSsmul q v hv.1 s hs))
      have hmax := (hconv _ hgeo hW).le_max_of_mem_Icc (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) ⟨ht₀, ht₁⟩
      refine hmemU.2 ⟨hWφ (hW t ⟨ht₀, ht₁⟩), hmax.trans_lt (max_lt ?_ ?_)⟩
      · simp only [zero_smul, cov.exp_zero]
        exact (hmemU.1 hq).2
      · simp only [one_smul]
        exact (hmemU.1 hv.2).2
    · intro v hv w hw hvw
      exact TotalSpace.mk_inj.1 (hinj (hSO hv.1).1 (hSO hw.1).1 (Prod.ext rfl hvw))
    · refine Subset.antisymm (image_subset_iff.2 fun v hv ↦ hv.2) fun q' hq' ↦ ?_
      obtain ⟨⟨b, w⟩, hw, h⟩ := hW₁₂ (mk_mem_prod (hUsub hq).1.2.1 (hUsub hq').1.2.2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨w, ⟨hw, hq'⟩, rfl⟩
  refine ⟨U, fun y hy ↦ (hUsub hy).1.1, hpU,
    fun q hq ↦ (hnormal q hq).imp fun D hD ↦ ⟨hD.1, hD.2.1⟩, fun q hq v hv ↦ ?_⟩
  obtain ⟨D, hD, hDU, hinv⟩ := hnormal q hq
  rw [← hDU, hD.segmentDomain_image] at hv
  exact hinv v hv

variable (cov) in
/-- **Convex normal neighbourhoods form a neighbourhood basis** at every point, for a `C¹`
connection on a smooth Hausdorff manifold without boundary. The basis sets can be taken with
invertible differentials of the exponential maps on the segment domains, so that
`CovariantDerivative.IsConvexNormal.contMDiffOn_log` applies to them. -/
theorem hasBasis_nhds_isConvexNormal (p : M) :
    (𝓝 p).HasBasis (fun U : Set M ↦ p ∈ U ∧ cov.IsConvexNormal U ∧
      ∀ q ∈ U, ∀ v ∈ cov.segmentDomain q U, (cov.mfderivExp q v).IsInvertible) id :=
  ⟨fun _ ↦ ⟨fun hG ↦ by
      obtain ⟨U, hUG, hU⟩ := cov.exists_isConvexNormal_subset hG
      exact ⟨U, hU, hUG⟩,
    fun ⟨_, hU, hUG⟩ ↦ Filter.mem_of_superset (hU.2.1.isOpen.mem_nhds hU.1) hUG⟩⟩

end Existence

end CovariantDerivative

end
