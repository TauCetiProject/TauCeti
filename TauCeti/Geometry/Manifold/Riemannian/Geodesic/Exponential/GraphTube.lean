/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase

/-!
# The exponential map along a smooth map

Let `u : M → N` be a smooth map into a Riemannian manifold without boundary. Vectors tangent to `N`
at the points of `u`, the elements of the total space of the pullback bundle `u^* TN`, are sent by
the exponential map to points of `M × N` by `(x, v) ↦ (x, exp_{u x} v)`. This file shows that this
map is a diffeomorphism from the tube of radius `r` around the zero section onto an open
neighbourhood of the graph of `u`, if the tangent balls of radius `r` are normal domains at all
points of a neighbourhood of `u(M)`. When `M` is compact such radii exist, by
`IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`.

## Main definitions

* `TauCeti.Manifold.riemannianExpGraphTube`: this diffeomorphism.

## Main results

* `TauCeti.Manifold.riemannianExpGraphTube_apply`: its values.
* `TauCeti.Manifold.mem_riemannianExpGraphTube_source`,
  `TauCeti.Manifold.mem_riemannianExpGraphTube_target`: membership criteria for its source and
  target, with simpler forms `TauCeti.Manifold.mem_riemannianExpGraphTube_source_of_forall_mem` and
  `TauCeti.Manifold.mem_riemannianExpGraphTube_target_of_forall_mem` when `u(M) ⊆ U`.
* `TauCeti.Manifold.prodMk_mem_riemannianExpGraphTube_target`: the graph of `u` lies in its target.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]

open scoped Classical in
/-- The fibre component of `p` at the point `b`: the vector of `p` when `p` lies over `b`, and `0`
otherwise. -/
private def fibreAt (b : N) (p : TangentBundle J N) : TangentSpace J b :=
  if h : p.proj = b then h ▸ p.snd else 0

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)] in
private theorem fibreAt_mk (b : N) (v : TangentSpace J b) :
    fibreAt b (⟨b, v⟩ : TangentBundle J N) = v := by
  simp [fibreAt]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)] in
private theorem mk_fibreAt {b : N} {p : TangentBundle J N} (h : p.proj = b) :
    (⟨b, fibreAt b p⟩ : TangentBundle J N) = p := by
  subst h
  rw [fibreAt_mk]

/-- The tube of tangent vectors of norm less than `r` over `U`. -/
private def tube (J : ModelWithCorners ℝ E' H') [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (U : Set N) (r : ℝ) : Set (TangentBundle J N) :=
  {z | z.proj ∈ U ∧ ‖z.snd‖ < r}

/-- The map `(q, v) ↦ (q, exp_q v)`. -/
private def tubeMap (z : TangentBundle J N) : N × N := (z.proj, riemannianExp J N z.proj z.snd)

variable {U : Set N} {r : ℝ} (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r))

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] in
private theorem isOpen_tube (hU : IsOpen U) : IsOpen (tube J U r) := by
  have : IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  exact hU.norm_lt_bundle r

include hr in
private theorem isLocalDiffeomorphOn_tubeMap :
    IsLocalDiffeomorphOn J.tangent (J.prod J) ∞ tubeMap (tube J U r) :=
  isLocalDiffeomorphOn_prodMk_proj_riemannianExp (I := J) (W := U)
    (fun q hq ↦ (hr q hq).subset_expDomain) fun q hq ↦ (hr q hq).isLocalDiffeomorphOn

/-- The map `(q, v) ↦ (q, exp_q v)` as a diffeomorphism from the tube onto its image. -/
private def tubeDiffeo [Nonempty (TangentBundle J N)] (hU : IsOpen U) :
    PartialDiffeomorph J.tangent (J.prod J) (TangentBundle J N) (N × N) ∞ :=
  (isLocalDiffeomorphOn_tubeMap hr).partialDiffeomorphOfInjOn (isOpen_tube hU)
    (injOn_prodMk_proj_riemannianExp fun q hq ↦ (hr q hq).injOn)

private theorem tubeDiffeo_source [Nonempty (TangentBundle J N)] (hU : IsOpen U) :
    (tubeDiffeo hr hU).source = tube J U r :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source ..

private theorem tubeDiffeo_target [Nonempty (TangentBundle J N)] (hU : IsOpen U) :
    (tubeDiffeo hr hU).target = tubeMap '' tube J U r :=
  IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target ..

private theorem coe_tubeDiffeo [Nonempty (TangentBundle J N)] (hU : IsOpen U) :
    ⇑(tubeDiffeo hr hU) = tubeMap :=
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn ..

private theorem tubeDiffeo_symm_mem [Nonempty (TangentBundle J N)] (hU : IsOpen U) {y : N × N}
    (hy : y ∈ tubeMap '' tube J U r) : (tubeDiffeo hr hU).symm y ∈ tube J U r := by
  rw [← tubeDiffeo_target hr hU] at hy
  rw [← tubeDiffeo_source hr hU]
  exact (tubeDiffeo hr hU).toPartialEquiv.map_target hy

private theorem tubeDiffeo_symm_tubeMap [Nonempty (TangentBundle J N)] (hU : IsOpen U)
    {z : TangentBundle J N} (hz : z ∈ tube J U r) : (tubeDiffeo hr hU).symm (tubeMap z) = z := by
  rw [← tubeDiffeo_source hr hU] at hz
  rw [← coe_tubeDiffeo hr hU]
  exact (tubeDiffeo hr hU).toPartialEquiv.left_inv hz

private theorem tubeMap_tubeDiffeo_symm [Nonempty (TangentBundle J N)] (hU : IsOpen U) {y : N × N}
    (hy : y ∈ tubeMap '' tube J U r) : tubeMap ((tubeDiffeo hr hU).symm y) = y := by
  rw [← tubeDiffeo_target hr hU] at hy
  rw [← coe_tubeDiffeo hr hU]
  exact (tubeDiffeo hr hU).toPartialEquiv.right_inv hy

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)] [TopologicalSpace M] in
private theorem mem_lift_preimage_tube {u : M → N}
    {z : TotalSpace E' (u *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ Pullback.lift u ⁻¹' tube J U r ↔
      u z.proj ∈ U ∧ ‖(z.snd : TangentSpace J (u z.proj))‖ < r := by
  obtain ⟨x, v⟩ := z
  rw [mem_preimage, Pullback.lift_mk (E := (TangentSpace J : N → Type _)) u x v, tube,
    mem_ofPred_eq]
  exact Iff.rfl

omit [J.Boundaryless] [T2Space N] [TopologicalSpace M] in
private theorem tubeMap_lift {u : M → N}
    (z : TotalSpace E' (u *ᵖ (TangentSpace J : N → Type _))) :
    tubeMap (Pullback.lift u z) = (u z.proj, riemannianExp J N (u z.proj) z.snd) := by
  rw [tubeMap, Pullback.lift_proj, Pullback.lift_snd]

omit [TopologicalSpace M] in
private theorem lift_mk_fibreAt_tubeDiffeo_symm [Nonempty (TangentBundle J N)] (hU : IsOpen U)
    {u : M → N} {y : M × N} (hy : (u y.1, y.2) ∈ tubeMap '' tube J U r) :
    Pullback.lift u (⟨y.1, fibreAt (u y.1) ((tubeDiffeo hr hU).symm (u y.1, y.2))⟩ :
      TotalSpace E' (u *ᵖ (TangentSpace J : N → Type _))) =
        (tubeDiffeo hr hU).symm (u y.1, y.2) :=
  (Pullback.lift_mk _ _ _).trans
    (mk_fibreAt (congrArg Prod.fst (tubeMap_tubeDiffeo_symm hr hU hy)))

include hr in
private theorem isOpen_image_tubeMap (hU : IsOpen U) :
    IsOpen (tubeMap '' tube J U r : Set (N × N)) := by
  rcases isEmpty_or_nonempty (TangentBundle J N) with hN | hN
  · rw [eq_empty_of_isEmpty (tube J U r), image_empty]
    exact isOpen_empty
  · rw [← tubeDiffeo_target hr hU]
    exact (tubeDiffeo hr hU).open_target

/-- **The exponential map along a smooth map.** Let `u : M → N` be smooth and let the tangent balls
of radius `r` at the points of an open set `U` be normal domains. The map
`(x, v) ↦ (x, exp_{u x} v)` is a diffeomorphism from the set of the `(x, v)` in the total space of
the pullback bundle `u^* TN` with `u x ∈ U` and `‖v‖ < r` onto an open subset of `M × N`. When
`u(M) ⊆ U`, its source is the whole tube of radius `r`
(`mem_riemannianExpGraphTube_source_of_forall_mem`). -/
def riemannianExpGraphTube {u : C(M, N)} (hu : ContMDiff I J ∞ u) (hU : IsOpen U)
    (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r)) :
    PartialDiffeomorph (I.prod 𝓘(ℝ, E')) (I.prod J)
      (TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) (M × N) ∞ where
  toFun z := (z.proj, riemannianExp J N (u z.proj) z.snd)
  invFun y :=
    have : Nonempty (TangentBundle J N) := ⟨⟨u y.1, 0⟩⟩
    ⟨y.1, fibreAt (u y.1) ((tubeDiffeo hr hU).symm (u y.1, y.2))⟩
  source := Pullback.lift u ⁻¹' tube J U r
  target := (fun y : M × N ↦ (u y.1, y.2)) ⁻¹' (tubeMap '' tube J U r)
  map_source' z hz := ⟨Pullback.lift u z, hz, tubeMap_lift z⟩
  map_target' y hy := by
    have : Nonempty (TangentBundle J N) := ⟨⟨u y.1, 0⟩⟩
    rw [mem_preimage, lift_mk_fibreAt_tubeDiffeo_symm hr hU hy]
    exact tubeDiffeo_symm_mem hr hU hy
  left_inv' z hz := by
    have : Nonempty (TangentBundle J N) := ⟨⟨u z.proj, 0⟩⟩
    have h := tubeDiffeo_symm_tubeMap hr hU hz
    rw [tubeMap_lift] at h
    simp only [h]
    exact congrArg (TotalSpace.mk z.proj) (fibreAt_mk (u z.proj) z.snd)
  right_inv' y hy := by
    have : Nonempty (TangentBundle J N) := ⟨⟨u y.1, 0⟩⟩
    have hq := congrArg Prod.fst (tubeMap_tubeDiffeo_symm hr hU hy)
    have h := congrArg Prod.snd (tubeMap_tubeDiffeo_symm hr hU hy)
    rw [← mk_fibreAt hq, tubeMap] at h
    exact Prod.ext rfl h
  open_source := (isOpen_tube hU).preimage (Bundle.Pullback.contMDiff_lift u hu).continuous
  open_target := (isOpen_image_tubeMap hr hU).preimage
    ((u.continuous.comp continuous_fst).prodMk continuous_snd)
  contMDiffOn_toFun := by
    have h : ContMDiffOn (I.prod 𝓘(ℝ, E')) (J.prod J) ∞ (tubeMap ∘ Pullback.lift u)
        (Pullback.lift u ⁻¹' tube J U r) :=
      (isLocalDiffeomorphOn_tubeMap hr).contMDiffOn.comp
        (Bundle.Pullback.contMDiff_lift u hu).contMDiffOn fun _ hz ↦ hz
    exact (contMDiff_proj _).contMDiffOn.prodMk ((contMDiff_snd.comp_contMDiffOn h).congr
      fun z _ ↦ (congrArg Prod.snd (tubeMap_lift z)).symm)
  contMDiffOn_invFun y hy := by
    have : Nonempty (TangentBundle J N) := ⟨⟨u y.1, 0⟩⟩
    refine (Bundle.Pullback.contMDiffWithinAt_iff u hu.contMDiffAt).2
      ⟨contMDiff_fst.contMDiffAt.contMDiffWithinAt, ?_⟩
    have h : ContMDiffOn (I.prod J) J.tangent ∞
        (fun y : M × N ↦ (tubeDiffeo hr hU).symm (u y.1, y.2))
        ((fun y : M × N ↦ (u y.1, y.2)) ⁻¹' (tubeMap '' tube J U r)) := by
      rw [← tubeDiffeo_target hr hU]
      exact (tubeDiffeo hr hU).contMDiffOn_invFun.comp
        ((hu.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hy ↦ hy
    exact (h y hy).congr (fun _ hy' ↦ lift_mk_fibreAt_tubeDiffeo_symm hr hU hy')
      (lift_mk_fibreAt_tubeDiffeo_symm hr hU hy)

variable {u : C(M, N)} (hu : ContMDiff I J ∞ u) (hU : IsOpen U)

/-- The value of the exponential map along `u` at `(x, v)` is `(x, exp_{u x} v)`. -/
@[simp]
theorem riemannianExpGraphTube_apply
    (z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) :
    riemannianExpGraphTube hu hU hr z = (z.proj, riemannianExp J N (u z.proj) z.snd) := (rfl)

/-- The source of the exponential map along `u` consists of the vectors of norm less than `r` at the
points `x` with `u x ∈ U`. -/
theorem mem_riemannianExpGraphTube_source
    {z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ (riemannianExpGraphTube hu hU hr).source ↔
      u z.proj ∈ U ∧ ‖(z.snd : TangentSpace J (u z.proj))‖ < r :=
  mem_lift_preimage_tube

/-- If `u(M) ⊆ U`, then the source of the exponential map along `u` is the tube of vectors of norm
less than `r`. -/
theorem mem_riemannianExpGraphTube_source_of_forall_mem (huU : ∀ x, u x ∈ U)
    {z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ (riemannianExpGraphTube hu hU hr).source ↔ ‖(z.snd : TangentSpace J (u z.proj))‖ < r :=
  (mem_riemannianExpGraphTube_source hr hu hU).trans (and_iff_right (huU _))

/-- The target of the exponential map along `u` consists of the pairs `(x, y)` such that `u x ∈ U`
and `y` lies in the image of the ball of radius `r` under `exp_{u x}`. -/
theorem mem_riemannianExpGraphTube_target {y : M × N} :
    y ∈ (riemannianExpGraphTube hu hU hr).target ↔
      u y.1 ∈ U ∧ y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r :=
  Set.ext_iff.1 (image_prodMk_proj_riemannianExp_setOf_norm_lt (I := J) (W := U) (r := r))
    (u y.1, y.2)

/-- If `u(M) ⊆ U`, then the target of the exponential map along `u` consists of the pairs `(x, y)`
such that `y` lies in the image of the ball of radius `r` under `exp_{u x}`. -/
theorem mem_riemannianExpGraphTube_target_of_forall_mem (huU : ∀ x, u x ∈ U) {y : M × N} :
    y ∈ (riemannianExpGraphTube hu hU hr).target ↔
      y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r :=
  (mem_riemannianExpGraphTube_target hr hu hU).trans (and_iff_right (huU _))

/-- The target of the exponential map along `u` contains the graph of `u`. -/
theorem prodMk_mem_riemannianExpGraphTube_target (huU : ∀ x, u x ∈ U) (hr₀ : 0 < r) (x : M) :
    (x, u x) ∈ (riemannianExpGraphTube hu hU hr).target :=
  (mem_riemannianExpGraphTube_target_of_forall_mem hr hu hU huU).2
    ⟨0, Metric.mem_ball_self hr₀, riemannianExp_zero _⟩

end TauCeti.Manifold
