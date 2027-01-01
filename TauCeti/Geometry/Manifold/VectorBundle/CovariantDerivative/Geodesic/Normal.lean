/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Exponential.Differential
public import TauCeti.Topology.VectorBundle.Radial
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.Maps.IsInducing

/-!
# Normal domains of a connection

Let `∇` be a connection on the tangent bundle of `M`. A *normal domain* of `∇` at `p` is an open
star-shaped neighbourhood `U` of the origin of `T_p M`, inside the domain of the exponential map, on
which `exp_p` restricts to a homeomorphism onto an open subset `exp_p '' U` of `M`, the associated
*normal neighbourhood* of `p`. No metric enters, and no regularity of `exp_p` or of its inverse is
part of the definition. When the connection is `C^n`, the inverse is `C^n` near the image of every
`v ∈ U` at which the differential `d(exp_p)_v` is invertible.

For a `C¹` connection on a smooth Hausdorff manifold without boundary the origin of `T_p M` has
arbitrarily small normal domains on which every differential is invertible, by the inverse function
theorem.

The inverse of `exp_p` on a normal domain is `CovariantDerivative.log`, a total function with junk
values outside the normal neighbourhood. The *position vector field* of a normal neighbourhood is
`P (exp_p v) = γ_v'(1)`, the velocity on arrival of the geodesic from `p`.

For the Levi-Civita connection of a Riemannian metric, `TauCeti.Manifold.IsNormalDomain` is the
notion with the exponential map a diffeomorphism; the comparison is
`TauCeti.Manifold.isNormalDomain_iff_leviCivitaConnection_and_isInvertible`.

## Main definitions

* `CovariantDerivative.IsNormalDomain`: **normal domains.**
* `CovariantDerivative.segmentDomain`: the tangent vectors at `p` whose geodesic segment stays in a
  given subset of `M`.
* `CovariantDerivative.log`: the inverse of the exponential map on a normal domain.
* `CovariantDerivative.IsNormalDomain.toOpenPartialHomeomorph`: the exponential map and the
  logarithm as a homeomorphism from a normal domain onto its normal neighbourhood.
* `CovariantDerivative.positionField`: the position vector field of a normal neighbourhood.

## Main results

* `CovariantDerivative.exists_isNormalDomain_subset`: **existence of normal domains** inside any
  neighbourhood of the origin.
* `CovariantDerivative.isNormalDomain_of_isInvertible_mfderivExp`: an open star-shaped set on which
  `exp_p` is injective with invertible differentials is a normal domain.
* `CovariantDerivative.IsNormalDomain.isOpen_image` and
  `CovariantDerivative.IsNormalDomain.continuousOn_log`: a normal neighbourhood is open, and the
  logarithm is continuous on it.
* `CovariantDerivative.IsNormalDomain.log_apply_of_mapsTo` and
  `CovariantDerivative.IsNormalDomain.eqOn_exp_smul_log`: **uniqueness of geodesics from the centre
  of a normal neighbourhood**, among all geodesics that stay in it.
* `CovariantDerivative.IsNormalDomain.segmentDomain_image`: a normal domain is determined by its
  normal neighbourhood, of which it is the segment domain.
* `CovariantDerivative.starConvex_segmentDomain` and `CovariantDerivative.subset_segmentDomain`: the
  segment domain of `A` is the largest star-shaped subset of the domain of `exp_p` which `exp_p`
  maps into `A`.
* `CovariantDerivative.setOfPred_mem_segmentDomain_eq_radialCore`: the segment domains of `A` are
  the fibres of the radial core of the vectors in the domain of `exp` which `exp` maps into `A`.
* `CovariantDerivative.isOpen_setOfPred_mem_segmentDomain`: the segment domains of an open set at
  all points form an open subset of the tangent bundle.
* `CovariantDerivative.IsNormalDomain.contMDiffAt_log` and
  `CovariantDerivative.IsNormalDomain.contMDiffOn_log`: the logarithm of a `C^n` connection is `C^n`
  where the differential of the exponential map is invertible.
* `CovariantDerivative.IsNormalDomain.positionField_exp`: `P (exp_p v) = d(exp_p)_v v`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
* `TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic`: normal domains of a Riemannian
  metric.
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

/-- A **normal domain** of the connection `cov` at `p`: an open star-shaped neighbourhood `U` of the
origin of `T_p M`, inside the domain of the exponential map, on which `exp_p` is a homeomorphism
onto an open subset of `M`. The image `exp_p '' U` is the associated *normal neighbourhood* of
`p`. -/
protected structure IsNormalDomain (p : M) (U : Set (TangentSpace I p)) : Prop where
  /-- A normal domain is open. -/
  isOpen : IsOpen U
  /-- A normal domain contains the origin. -/
  zero_mem : (0 : TangentSpace I p) ∈ U
  /-- A normal domain is star-shaped about the origin. -/
  starConvex : StarConvex ℝ (0 : TangentSpace I p) U
  /-- A normal domain lies in the domain of the exponential map. -/
  subset_expDomain : U ⊆ cov.expDomain p
  /-- The exponential map restricts to a homeomorphism from a normal domain onto an open subset of
  the manifold. -/
  isOpenEmbedding_domRestrict : IsOpenEmbedding (U.domRestrict (cov.exp p))

section SegmentDomain

variable {p : M} {A B : Set M} {v : TangentSpace I p}

/-- **The segment domain** of a set `A` at `p`: the vectors `v` in the domain of the exponential map
at `p` for which the geodesic segment `t ↦ exp_p (t v)`, `0 ≤ t ≤ 1`, stays in `A`. -/
def segmentDomain (p : M) (A : Set M) : Set (TangentSpace I p) :=
  {v | v ∈ cov.expDomain p ∧ ∀ t ∈ Icc (0 : ℝ) 1, cov.exp p (t • v) ∈ A}

/-- A vector lies in the segment domain of `A` when its geodesic segment is defined and stays in
`A`. -/
theorem mem_segmentDomain :
    v ∈ cov.segmentDomain p A ↔
      v ∈ cov.expDomain p ∧ ∀ t ∈ Icc (0 : ℝ) 1, cov.exp p (t • v) ∈ A :=
  Iff.rfl

/-- The segment domain lies in the domain of the exponential map. -/
theorem segmentDomain_subset_expDomain : cov.segmentDomain p A ⊆ cov.expDomain p :=
  fun _ hv ↦ hv.1

/-- The segment domain of a larger set is larger. -/
@[gcongr]
theorem segmentDomain_mono (h : A ⊆ B) : cov.segmentDomain p A ⊆ cov.segmentDomain p B :=
  fun _ hv ↦ ⟨hv.1, fun t ht ↦ h (hv.2 t ht)⟩

/-- **The segment domain is the largest star-shaped set** in the domain of the exponential map which
`exp_p` maps into `A`: it contains every such set. It is one itself by
`CovariantDerivative.starConvex_segmentDomain` and
`CovariantDerivative.mapsTo_exp_segmentDomain`. -/
theorem subset_segmentDomain {V : Set (TangentSpace I p)} (hV : StarConvex ℝ 0 V)
    (hVexp : V ⊆ cov.expDomain p) (hmaps : MapsTo (cov.exp p) V A) :
    V ⊆ cov.segmentDomain p A :=
  fun _ hv ↦ ⟨hVexp hv, fun _ ht ↦ hmaps (starConvex_zero_iff.1 hV hv ht.1 ht.2)⟩

/-- The exponential map at `p` maps the segment domain of `A` into `A`. -/
theorem mapsTo_exp_segmentDomain : MapsTo (cov.exp p) (cov.segmentDomain p A) A :=
  fun v hv ↦ by simpa only [one_smul] using hv.2 1 (right_mem_Icc.2 zero_le_one)

/-- The segment domain of an intersection is the intersection of the segment domains. -/
@[simp]
theorem segmentDomain_inter :
    cov.segmentDomain p (A ∩ B) = cov.segmentDomain p A ∩ cov.segmentDomain p B := by
  ext v
  simp only [mem_segmentDomain, mem_inter_iff, forall₂_and]
  tauto

/-- The segment domain of the whole manifold is the domain of the exponential map. -/
@[simp]
theorem segmentDomain_univ : cov.segmentDomain p univ = cov.expDomain p := by
  ext v
  simp [mem_segmentDomain]

/-- The segment domain of the empty set is empty. -/
@[simp]
theorem segmentDomain_empty : cov.segmentDomain p ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ hv.2 0 (left_mem_Icc.2 zero_le_one)

end SegmentDomain

/-- **The logarithm** at `p` relative to a set `U` of tangent vectors: a chosen preimage in `U`
under `exp_p`. When `U` is a normal domain it inverts `exp_p` on the normal neighbourhood
`exp_p '' U`; elsewhere its value is junk. -/
protected def log (p : M) (U : Set (TangentSpace I p)) : M → TangentSpace I p :=
  invFunOn (cov.exp p) U

/-- The logarithm relative to `U` is `invFunOn` for the exponential map on `U`. -/
protected theorem log_def (p : M) (U : Set (TangentSpace I p)) :
    cov.log p U = invFunOn (cov.exp p) U :=
  (rfl)

/-- **The position vector field** of the normal neighbourhood `exp_p '' U`: its value at
`x = exp_p v`, `v ∈ U`, is the velocity `γ_v'(1)` with which the geodesic with initial velocity `v`
arrives at `x`. Outside `exp_p '' U` its value is junk. -/
protected def positionField (p : M) (U : Set (TangentSpace I p)) (x : M) : TangentSpace I x :=
  -- The velocity lives in the tangent space at `exp_p (log_p x)`, which is `x` on the normal
  -- neighbourhood. All tangent spaces are the model space.
  tangentSpaceCast I (cov.maximalGeodesic p (cov.log p U x) 1) x
    (curveVelocity I (cov.maximalGeodesic p (cov.log p U x)) 1)

/-- The defining formula for the position vector field. -/
protected theorem positionField_def (p : M) (U : Set (TangentSpace I p)) (x : M) :
    cov.positionField p U x =
      tangentSpaceCast I (cov.maximalGeodesic p (cov.log p U x) 1) x
        (curveVelocity I (cov.maximalGeodesic p (cov.log p U x)) 1) :=
  (rfl)

variable {cov} {p : M} {U V : Set (TangentSpace I p)} {x : M} {v : TangentSpace I p} {t : ℝ}

/-- The logarithm of a point of `exp_p '' U` lies in `U`. -/
theorem log_mem (hx : x ∈ cov.exp p '' U) : cov.log p U x ∈ U :=
  invFunOn_mem hx

/-- **The exponential map inverts the logarithm** on `exp_p '' U`. -/
@[simp]
protected theorem exp_log (hx : x ∈ cov.exp p '' U) : cov.exp p (cov.log p U x) = x :=
  invFunOn_eq hx

/-- The logarithm inverts the exponential map on every set on which the exponential map is
injective. -/
theorem log_exp_of_injOn (h : InjOn (cov.exp p) U) (hv : v ∈ U) :
    cov.log p U (cov.exp p v) = v :=
  h.leftInvOn_invFunOn hv

/-- If the exponential map is injective on `U`, then on the exponential image of a smaller set
`V ⊆ U` the logarithms relative to `V` and to `U` agree. -/
theorem log_eq_of_subset_of_injOn (h : InjOn (cov.exp p) U) (hVU : V ⊆ U)
    (hx : x ∈ cov.exp p '' V) : cov.log p V x = cov.log p U x := by
  conv_rhs => rw [← CovariantDerivative.exp_log hx]
  exact (log_exp_of_injOn h (hVU (log_mem hx))).symm

namespace IsNormalDomain

/-- The exponential map is injective on a normal domain. -/
theorem injOn (h : cov.IsNormalDomain p U) : InjOn (cov.exp p) U :=
  injOn_iff_injective.2 h.isOpenEmbedding_domRestrict.injective

/-- The exponential map is continuous on a normal domain. -/
theorem continuousOn_exp (h : cov.IsNormalDomain p U) : ContinuousOn (cov.exp p) U :=
  continuousOn_iff_continuous_domRestrict.2 h.isOpenEmbedding_domRestrict.continuous

/-- The exponential map carries open subsets of a normal domain to open sets. -/
theorem isOpen_image_of_subset (h : cov.IsNormalDomain p U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsOpen (cov.exp p '' V) := by
  have himage := h.isOpenEmbedding_domRestrict.isOpenMap _ (hV.preimage continuous_subtypeVal)
  rwa [image_domRestrict, inter_eq_left.2 hVU] at himage

/-- **A normal neighbourhood is open.** -/
theorem isOpen_image (h : cov.IsNormalDomain p U) : IsOpen (cov.exp p '' U) :=
  h.isOpen_image_of_subset h.isOpen subset_rfl

/-- An open star-shaped neighbourhood of the origin inside a normal domain is a normal domain. -/
theorem mono (h : cov.IsNormalDomain p U) (hVU : V ⊆ U) (hV : IsOpen V)
    (hzero : (0 : TangentSpace I p) ∈ V) (hstar : StarConvex ℝ (0 : TangentSpace I p) V) :
    cov.IsNormalDomain p V where
  isOpen := hV
  zero_mem := hzero
  starConvex := hstar
  subset_expDomain := hVU.trans h.subset_expDomain
  isOpenEmbedding_domRestrict :=
    h.isOpenEmbedding_domRestrict.comp
      (.inclusion hVU (hV.preimage continuous_subtypeVal))

/-- A vector of a normal domain can be shrunk towards the origin inside the normal domain. -/
theorem smul_mem (h : cov.IsNormalDomain p U) (hv : v ∈ U) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    t • v ∈ U :=
  starConvex_zero_iff.1 h.starConvex hv ht₀ ht₁

/-- **The logarithm inverts the exponential map** on a normal domain. -/
@[simp]
theorem log_exp (h : cov.IsNormalDomain p U) (hv : v ∈ U) : cov.log p U (cov.exp p v) = v :=
  log_exp_of_injOn h.injOn hv

/-- The logarithm does not depend on the normal domain: on the normal neighbourhood of a smaller
set `V ⊆ U`, the logarithms relative to `V` and to the normal domain `U` agree. -/
theorem log_eq_of_subset (h : cov.IsNormalDomain p U) (hVU : V ⊆ U) (hx : x ∈ cov.exp p '' V) :
    cov.log p V x = cov.log p U x :=
  log_eq_of_subset_of_injOn h.injOn hVU hx

/-- **The logarithm is continuous** on the normal neighbourhood. -/
theorem continuousOn_log (h : cov.IsNormalDomain p U) :
    ContinuousOn (cov.log p U) (cov.exp p '' U) :=
  h.isOpenEmbedding_domRestrict.isInducing.continuousOn_invFunOn

/-- **The exponential homeomorphism** of a normal domain `U`: the exponential map and the logarithm
as an open partial homeomorphism from `U` onto the normal neighbourhood `exp_p '' U`. -/
def toOpenPartialHomeomorph (h : cov.IsNormalDomain p U) :
    OpenPartialHomeomorph (TangentSpace I p) M :=
  .ofContinuousOpenRestrict (h.injOn.toPartialEquiv (cov.exp p) U) h.continuousOn_exp
    h.isOpenEmbedding_domRestrict.isOpenMap h.isOpen

/-- The source of the exponential homeomorphism is the normal domain. -/
@[simp]
theorem toOpenPartialHomeomorph_source (h : cov.IsNormalDomain p U) :
    h.toOpenPartialHomeomorph.source = U :=
  (rfl)

/-- The target of the exponential homeomorphism is the normal neighbourhood. -/
@[simp]
theorem toOpenPartialHomeomorph_target (h : cov.IsNormalDomain p U) :
    h.toOpenPartialHomeomorph.target = cov.exp p '' U :=
  (rfl)

/-- The forward map of the exponential homeomorphism is the exponential map. -/
@[simp]
theorem coe_toOpenPartialHomeomorph (h : cov.IsNormalDomain p U) :
    ⇑h.toOpenPartialHomeomorph = cov.exp p :=
  (rfl)

/-- The inverse of the exponential homeomorphism is the logarithm. -/
@[simp]
theorem coe_toOpenPartialHomeomorph_symm (h : cov.IsNormalDomain p U) :
    ⇑h.toOpenPartialHomeomorph.symm = cov.log p U :=
  (rfl)

end IsNormalDomain

end Definitions

variable [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov 1] {p : M} {U : Set (TangentSpace I p)} {x : M}
  {v : TangentSpace I p} {t : ℝ}

section SegmentDomain

variable (cov) {A : Set M}

omit [I.Boundaryless] in
/-- A set with a vector in its segment domain at `p` contains `p`. -/
theorem mem_of_mem_segmentDomain (hv : v ∈ cov.segmentDomain p A) : p ∈ A := by
  simpa using hv.2 0 (left_mem_Icc.2 zero_le_one)

omit [I.Boundaryless] in
/-- The zero vector lies in the segment domain of `A` at `p` exactly when `p` lies in `A`. -/
@[simp]
theorem zero_mem_segmentDomain_iff : (0 : TangentSpace I p) ∈ cov.segmentDomain p A ↔ p ∈ A :=
  ⟨cov.mem_of_mem_segmentDomain, fun hp ↦ ⟨cov.zero_mem_expDomain p, fun t _ ↦ by simpa using hp⟩⟩

/-- **The segment domains are the fibres of a radial core**: a tangent vector lies in the segment
domain of `A` exactly when its whole radial segment lies in the part of the domain of the
exponential map which the exponential map sends into `A`. -/
theorem setOfPred_mem_segmentDomain_eq_radialCore (A : Set M) :
    {z : TangentBundle I M | z.snd ∈ cov.segmentDomain z.proj A} =
      VectorBundle.radialCore ({z : TangentBundle I M | z.snd ∈ cov.expDomain z.proj} ∩
        (fun z ↦ cov.exp z.proj z.snd) ⁻¹' A) :=
  Subset.antisymm
    (fun _ hz ↦ VectorBundle.mem_radialCore.2 fun t ht ↦
      ⟨starConvex_zero_iff.1 (cov.starConvex_expDomain _) hz.1 ht.1 ht.2, hz.2 t ht⟩)
    fun _ hz ↦ ⟨(VectorBundle.radialCore_subset _ hz).1,
      fun t ht ↦ (VectorBundle.mem_radialCore.1 hz t ht).2⟩

/-- **The segment domain is star-shaped** about the zero vector. -/
theorem starConvex_segmentDomain (p : M) (A : Set M) :
    StarConvex ℝ (0 : TangentSpace I p) (cov.segmentDomain p A) := by
  have h := VectorBundle.starConvex_radialCore
    ({z : TangentBundle I M | z.snd ∈ cov.expDomain z.proj} ∩
      (fun z ↦ cov.exp z.proj z.snd) ⁻¹' A) p
  rwa [← cov.setOfPred_mem_segmentDomain_eq_radialCore A] at h

/-- The tangent vectors whose geodesic segment stays in an open set form an open subset of the
tangent bundle. -/
theorem isOpen_setOfPred_mem_segmentDomain (hA : IsOpen A) :
    IsOpen {z : TangentBundle I M | z.snd ∈ cov.segmentDomain z.proj A} := by
  rw [cov.setOfPred_mem_segmentDomain_eq_radialCore]
  exact VectorBundle.isOpen_radialCore <|
    (cov.contMDiffOn_exp_tangentBundle (n := 1) le_rfl).continuousOn.isOpen_inter_preimage
      cov.isOpen_setOfPred_mem_expDomain hA

end SegmentDomain

/-! ### Existence -/

/-- **A criterion for normal domains.** An open star-shaped neighbourhood of the origin in the
domain of the exponential map is a normal domain if `exp_p` is injective on it, with invertible
differentials. -/
theorem isNormalDomain_of_isInvertible_mfderivExp (hU : IsOpen U)
    (hzero : (0 : TangentSpace I p) ∈ U) (hstar : StarConvex ℝ (0 : TangentSpace I p) U)
    (hdom : U ⊆ cov.expDomain p) (hinj : InjOn (cov.exp p) U)
    (hinv : ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible) : cov.IsNormalDomain p U where
  isOpen := hU
  zero_mem := hzero
  starConvex := hstar
  subset_expDomain := hdom
  isOpenEmbedding_domRestrict := by
    let L := tangentSpaceCastModel I p
    have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ((1 : ℕ∞) : ℕ∞ω)
        (fun w : E ↦ cov.exp p (L.symm w)) (L.symm ⁻¹' U) := fun w ↦ by
      simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using
        cov.isLocalDiffeomorphAt_exp le_rfl (v := L.symm w) (hdom w.property)
          (hinv _ w.property)
    have hexp : IsLocalHomeomorphOn (cov.exp p) U := by
      simpa only [Function.comp_def, L.coe_toHomeomorph, L.symm_apply_apply] using
        hlocal.isLocalHomeomorphOn.comp
          (L.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn (s := U))
          fun v hv ↦ by simpa using hv
    exact (hexp.isLocalHomeomorph_domRestrict hU).isOpenEmbedding_of_injective
      (injOn_iff_injective.1 hinj)

variable (cov) in
/-- **Normal domains exist.** For a `C¹` connection on a smooth Hausdorff manifold without boundary,
every neighbourhood of the origin of `T_p M` contains a normal domain on which all differentials of
the exponential map are invertible. -/
theorem exists_isNormalDomain_subset {W : Set (TangentSpace I p)}
    (hW : W ∈ 𝓝 (0 : TangentSpace I p)) :
    ∃ U ⊆ W, cov.IsNormalDomain p U ∧ ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible := by
  let L := tangentSpaceCastModel I p
  have hd := cov.isLocalDiffeomorphAt_exp (n := 1) le_rfl (cov.zero_mem_expDomain p)
    (cov.isInvertible_mfderivExp_zero p)
  rw [map_zero] at hd
  obtain ⟨O, hO, hinj⟩ := hd.exists_mem_nhds_injOn
  have hsymm : Filter.Tendsto L.symm (𝓝 0) (𝓝 (0 : TangentSpace I p)) := by
    simpa using L.symm.continuous.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem hO hd.eventually)
    (hsymm (Filter.inter_mem hW (cov.expDomain_mem_nhds_zero p))))
  have hzero : (0 : TangentSpace I p) ∈ L ⁻¹' Metric.ball 0 r := by simpa using hr
  have hinv (v : TangentSpace I p) (hv : v ∈ L ⁻¹' Metric.ball 0 r) :
      (cov.mfderivExp p v).IsInvertible :=
    cov.isInvertible_mfderivExp_of_isLocalDiffeomorphAt one_ne_zero (hball hv).1.2
  refine ⟨L ⁻¹' Metric.ball 0 r, fun v hv ↦ by simpa [L] using (hball hv).2.1,
    isNormalDomain_of_isInvertible_mfderivExp (Metric.isOpen_ball.preimage L.continuous) hzero
      (((convex_ball (0 : E) r).linear_preimage L.toLinearMap).starConvex hzero)
      (fun v hv ↦ by simpa [L] using (hball hv).2.2) (fun v hv w hw hvw ↦ ?_) hinv, hinv⟩
  refine L.injective (hinj (hball hv).1.1 (hball hw).1.1 ?_)
  simp only [L, ContinuousLinearEquiv.symm_apply_apply]
  exact hvw

namespace IsNormalDomain

/-! ### The base point and the radial geodesics -/

omit [I.Boundaryless] in
/-- The base point belongs to its normal neighbourhoods. -/
theorem self_mem_image (h : cov.IsNormalDomain p U) : p ∈ cov.exp p '' U :=
  ⟨0, h.zero_mem, cov.exp_zero p⟩

omit [I.Boundaryless] in
/-- A normal neighbourhood is a neighbourhood of the base point. -/
theorem image_mem_nhds (h : cov.IsNormalDomain p U) : cov.exp p '' U ∈ 𝓝 p :=
  h.isOpen_image.mem_nhds h.self_mem_image

omit [I.Boundaryless] in
/-- The logarithm vanishes at the base point. -/
@[simp]
theorem log_self (h : cov.IsNormalDomain p U) : cov.log p U p = 0 := by
  simpa only [CovariantDerivative.exp_zero] using h.log_exp h.zero_mem

/-- The radial geodesic of a vector of a normal domain is defined on `[0, 1]`. -/
theorem mem_geodesicInterval (h : cov.IsNormalDomain p U) (hv : v ∈ U) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : t ∈ cov.geodesicInterval p v :=
  cov.smul_mem_expDomain_iff.1 (h.subset_expDomain (h.smul_mem hv ht₀ ht₁))

/-- **The radial segment is a geodesic**: in a normal neighbourhood, `t ↦ exp_p (t v)` is a geodesic
on `[0, 1]` from `p` to `exp_p v`. -/
theorem isGeodesicOn_exp_smul_Icc (h : cov.IsNormalDomain p U) (hv : v ∈ U) :
    cov.IsGeodesicOn (fun t : ℝ ↦ cov.exp p (t • v)) (Icc 0 1) :=
  (cov.isGeodesicOn_exp_smul p v).mono (uniqueDiffOn_Icc zero_lt_one)
    fun _ ht ↦ h.mem_geodesicInterval hv ht.1 ht.2

/-- **A geodesic from the centre of a normal neighbourhood which stays in it is radial**: if a
geodesic `γ` on `[0, 1]` has initial velocity `v` at `p` and stays in `exp_p '' U`, then
`log_p (γ t) = t v`. -/
theorem log_apply_of_mapsTo (h : cov.IsNormalDomain p U) {γ : ℝ → M}
    (hγ : cov.IsGeodesicOn γ (Icc 0 1))
    (hv : curveVelocityLiftWithin I γ (Icc 0 1) 0 = TotalSpace.mk' E p v)
    (hmaps : MapsTo γ (Icc 0 1) (cov.exp p '' U)) (ht : t ∈ Icc (0 : ℝ) 1) :
    cov.log p U (γ t) = t • v := by
  have hγ0 : γ 0 = p := by
    simpa only [curveVelocityLiftWithin_proj] using congrArg TotalSpace.proj hv
  -- Continuous induction: the set of times at which the claim holds is closed in `[0, 1]`.
  have hclosed : IsClosed ({t | cov.log p U (γ t) = t • v} ∩ Icc 0 1) := by
    rw [inter_comm]
    exact ((h.continuousOn_log.comp hγ.continuousOn hmaps).prodMk
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ t • v) (Icc 0 1))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_diagonal
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin (by simp [hγ0, h.log_self])
    (fun x hx ↦ ?_) ht
  -- At a time `s > x` with `s v` still in `U`, uniqueness of geodesics gives `γ s = exp_p (s v)`.
  have hxU : x • v ∈ U := hx.1 ▸ log_mem (hmaps (Ico_subset_Icc_self hx.2))
  have hnear : ∀ᶠ s in 𝓝 x, s • v ∈ U :=
    (by fun_prop : Continuous fun s : ℝ ↦ s • v).continuousAt.eventually_mem (h.isOpen.mem_nhds hxU)
  filter_upwards [nhdsWithin_le_nhds hnear, Ioc_mem_nhdsGT hx.2.2] with s hsU hs
  have hs0 : 0 < s := hx.2.1.trans_lt hs.1
  have hsub : Icc 0 s ⊆ cov.geodesicInterval p v :=
    (cov.ordConnected_geodesicInterval p v).out (cov.zero_mem_geodesicInterval p v)
      (cov.smul_mem_expDomain_iff.1 (h.subset_expDomain hsU))
  have hvel : curveVelocityLiftWithin I γ (Icc 0 s) 0 =
      curveVelocityLiftWithin I (cov.maximalGeodesic p v) (Icc 0 s) 0 := by
    rw [curveVelocityLiftWithin_Icc_eq_Ici γ hs0, ← curveVelocityLiftWithin_Icc_eq_Ici γ one_pos,
      hv, cov.curveVelocityLiftWithin_maximalGeodesic_zero
        (uniqueDiffOn_Icc hs0 0 (left_mem_Icc.2 hs0.le))]
  have heq : EqOn γ (cov.maximalGeodesic p v) (Icc 0 s) :=
    (hγ.mono (uniqueDiffOn_Icc hs0) (Icc_subset_Icc_right hs.2)).eqOn_of_curveVelocityLiftWithin_eq
      ((cov.isGeodesicOn_maximalGeodesic p v).mono (uniqueDiffOn_Icc hs0) hsub)
      isPreconnected_Icc (left_mem_Icc.2 hs0.le) hvel
  rw [heq (right_mem_Icc.2 hs0.le), ← CovariantDerivative.exp_smul, h.log_exp hsU]

/-- **Uniqueness of geodesics from the centre of a normal neighbourhood**: a geodesic on `[0, 1]`
which starts at `p` and stays in the normal neighbourhood `exp_p '' U` is the radial geodesic
`t ↦ exp_p (t log_p x)` to its endpoint `x`. -/
theorem eqOn_exp_smul_log (h : cov.IsNormalDomain p U) {γ : ℝ → M}
    (hγ : cov.IsGeodesicOn γ (Icc 0 1)) (h0 : γ 0 = p)
    (hmaps : MapsTo γ (Icc 0 1) (cov.exp p '' U)) :
    EqOn γ (fun t : ℝ ↦ cov.exp p (t • cov.log p U (γ 1))) (Icc 0 1) := by
  subst h0
  intro t ht
  have hlog {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :=
    h.log_apply_of_mapsTo hγ (curveVelocityLiftWithin_apply γ _ 0) hmaps ht
  simp only [hlog (right_mem_Icc.2 zero_le_one), one_smul, ← hlog ht,
    CovariantDerivative.exp_log (hmaps ht)]

/-- **A normal domain is determined by its normal neighbourhood**: it is the segment domain of its
normal neighbourhood, that is, it consists of the vectors `v` in the domain of the exponential map
whose radial geodesic `t ↦ exp_p (t v)`, `0 ≤ t ≤ 1`, stays in the normal neighbourhood. -/
@[simp]
theorem segmentDomain_image (h : cov.IsNormalDomain p U) :
    cov.segmentDomain p (cov.exp p '' U) = U := by
  refine Subset.antisymm (fun v ⟨hv, hmaps⟩ ↦ ?_)
    (cov.subset_segmentDomain h.starConvex h.subset_expDomain (mapsTo_image _ _))
  have hsub : Icc 0 1 ⊆ cov.geodesicInterval p v :=
    (cov.ordConnected_geodesicInterval p v).out (cov.zero_mem_geodesicInterval p v)
      (cov.mem_expDomain_iff.1 hv)
  have hvel : curveVelocityLiftWithin I (fun t : ℝ ↦ cov.exp p (t • v)) (Icc 0 1) 0 =
      TotalSpace.mk' E p v := by
    simp only [CovariantDerivative.exp_smul]
    exact cov.curveVelocityLiftWithin_maximalGeodesic_zero
      (uniqueDiffOn_Icc one_pos 0 (left_mem_Icc.2 zero_le_one)) p v
  have hlog := h.log_apply_of_mapsTo
    ((cov.isGeodesicOn_exp_smul p v).mono (uniqueDiffOn_Icc one_pos) hsub) hvel hmaps
    (right_mem_Icc.2 zero_le_one)
  rw [one_smul] at hlog
  have hmem := hmaps 1 (right_mem_Icc.2 zero_le_one)
  rw [one_smul] at hmem
  exact hlog ▸ log_mem hmem

/-! ### Regularity of the logarithm -/

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The logarithm of a `C^n` connection is `C^n`** at `exp_p v` for every vector `v` of a normal
domain at which the differential of the exponential map is invertible, for `1 ≤ n ≤ ∞`. The tangent
space at `p` is read in the model space `E`. -/
theorem contMDiffAt_log {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (h : cov.IsNormalDomain p U) (hv : v ∈ U) (hinv : (cov.mfderivExp p v).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ, E) n (fun x ↦ tangentSpaceCastModel I p (cov.log p U x)) (cov.exp p v) := by
  let L := tangentSpaceCastModel I p
  have hinj : InjOn (fun w : E ↦ cov.exp p (L.symm w)) (L.symm ⁻¹' U) := fun _ hw _ hw' he ↦
    L.symm.injective (h.injOn hw hw' he)
  have hmem {u : TangentSpace I p} (hu : u ∈ U) : L u ∈ L.symm ⁻¹' U := by
    rwa [mem_preimage, L.symm_apply_apply]
  have hsmooth : ContMDiffAt I 𝓘(ℝ, E) n
      (invFunOn (fun w : E ↦ cov.exp p (L.symm w)) (L.symm ⁻¹' U)) (cov.exp p (L.symm (L v))) :=
    (cov.isLocalDiffeomorphAt_exp hn (h.subset_expDomain hv) hinv).contMDiffAt_invFunOn
      (h.isOpen.preimage L.symm.continuous) (hmem hv) hinj
  rw [L.symm_apply_apply] at hsmooth
  refine hsmooth.congr_of_eventuallyEq ?_
  -- On the normal neighbourhood the logarithm, read in `E`, is the inverse of `exp_p` read in `E`.
  filter_upwards [h.isOpen_image.mem_nhds (mem_image_of_mem _ hv)]
  rintro _ ⟨u, hu, rfl⟩
  simpa only [h.log_exp hu, L.symm_apply_apply] using (hinj.leftInvOn_invFunOn (hmem hu)).symm

omit [ContMDiffCovariantDerivative cov 1] in
/-- **The logarithm of a `C^n` connection is `C^n` on the normal neighbourhood** when the
differential of the exponential map is invertible throughout the normal domain, for `1 ≤ n ≤ ∞`: the
exponential map is then a `C^n` diffeomorphism from the normal domain onto the normal
neighbourhood. -/
theorem contMDiffOn_log {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n]
    (h : cov.IsNormalDomain p U) (hinv : ∀ v ∈ U, (cov.mfderivExp p v).IsInvertible) :
    ContMDiffOn I 𝓘(ℝ, E) n (fun x ↦ tangentSpaceCastModel I p (cov.log p U x))
      (cov.exp p '' U) := by
  rintro _ ⟨v, hv, rfl⟩
  exact (h.contMDiffAt_log hn hv (hinv v hv)).contMDiffWithinAt

/-! ### The position vector field -/

/-- **The position vector field is the radial differential of the exponential map**:
`P (exp_p v) = d(exp_p)_v v` for `v` in the normal domain. -/
@[simp]
theorem positionField_exp (h : cov.IsNormalDomain p U) (hv : v ∈ U) :
    cov.positionField p U (cov.exp p v) = cov.mfderivExp p v v := by
  have hvel := cov.curveVelocity_maximalGeodesic
    (h.mem_geodesicInterval hv zero_le_one le_rfl)
  rw [one_smul] at hvel
  rw [CovariantDerivative.positionField_def, h.log_exp hv]
  -- `tangentSpaceCast` is the identity of the model space.
  exact hvel

/-- The position vector field vanishes at the base point. -/
@[simp]
theorem positionField_self (h : cov.IsNormalDomain p U) : cov.positionField p U p = 0 := by
  have hpos := h.positionField_exp h.zero_mem
  rw [map_zero, CovariantDerivative.exp_zero] at hpos
  exact hpos

end IsNormalDomain

end CovariantDerivative

end
