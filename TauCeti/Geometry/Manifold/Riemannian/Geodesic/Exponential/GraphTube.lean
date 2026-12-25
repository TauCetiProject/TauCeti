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

* `TauCeti.Manifold.riemannianExpGraphTube_apply`, `TauCeti.Manifold.riemannianExpGraphTube_source`,
  `TauCeti.Manifold.riemannianExpGraphTube_target`: its values, source and target.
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

/-- The inverse of `tubeMap` on a tube. -/
private def tubeInv (U : Set N) (r : ℝ) (y : N × N) : TangentBundle J N :=
  have : Nonempty (TangentBundle J N) := ⟨⟨y.1, 0⟩⟩
  invFunOn tubeMap (tube J U r) y

variable {U : Set N} {r : ℝ} (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r))

include hr in
omit [J.Boundaryless] [T2Space N] in
private theorem tubeInv_tubeMap {z : TangentBundle J N} (hz : z ∈ tube J U r) :
    tubeInv U r (tubeMap z) = z := by
  have : Nonempty (TangentBundle J N) := ⟨z⟩
  exact (injOn_prodMk_proj_riemannianExp fun q hq ↦ (hr q hq).injOn).leftInvOn_invFunOn hz

omit [J.Boundaryless] [T2Space N] in
private theorem tubeInv_mem {y : N × N} (hy : y ∈ tubeMap '' tube J U r) :
    tubeInv U r y ∈ tube J U r := by
  have : Nonempty (TangentBundle J N) := ⟨⟨y.1, 0⟩⟩
  exact invFunOn_mem hy

omit [J.Boundaryless] [T2Space N] in
private theorem tubeMap_tubeInv {y : N × N} (hy : y ∈ tubeMap '' tube J U r) :
    tubeMap (tubeInv U r y : TangentBundle J N) = y := by
  have : Nonempty (TangentBundle J N) := ⟨⟨y.1, 0⟩⟩
  exact invFunOn_eq hy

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

include hr in
private theorem contMDiffOn_tubeInv (hU : IsOpen U) :
    ContMDiffOn (J.prod J) J.tangent ∞ (tubeInv U r : N × N → TangentBundle J N)
      (tubeMap '' tube J U r) := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨y₀⟩⟩
  · exact fun y _ ↦ (hN.false y.1).elim
  have : Nonempty (TangentBundle J N) := ⟨⟨y₀, 0⟩⟩
  exact (isLocalDiffeomorphOn_tubeMap hr).contMDiffOn_invFunOn (isOpen_tube hU)
    (injOn_prodMk_proj_riemannianExp fun q hq ↦ (hr q hq).injOn)

/-- **The exponential map along a smooth map.** Let `u : M → N` be smooth and let the tangent balls
of radius `r` at the points of an open set `U` containing `u(M)` be normal domains. The map
`(x, v) ↦ (x, exp_{u x} v)` is a diffeomorphism from the tube of radius `r` in the total space of
the pullback bundle `u^* TN` onto an open subset of `M × N`. -/
def riemannianExpGraphTube {u : C(M, N)} (hu : ContMDiff I J ∞ u) (hU : IsOpen U)
    (hr : ∀ q ∈ U, IsNormalDomain J N q (Metric.ball 0 r)) :
    PartialDiffeomorph (I.prod 𝓘(ℝ, E')) (I.prod J)
      (TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) (M × N) ∞ where
  toFun z := (z.proj, riemannianExp J N (u z.proj) z.snd)
  invFun y := ⟨y.1, fibreAt (u y.1) (tubeInv U r (u y.1, y.2))⟩
  source := Pullback.lift u ⁻¹' tube J U r
  target := (fun y : M × N ↦ (u y.1, y.2)) ⁻¹' (tubeMap '' tube J U r)
  map_source' z hz := ⟨Pullback.lift u z, hz, rfl⟩
  map_target' y hy := by
    have hq := congrArg Prod.fst (tubeMap_tubeInv (J := J) hy)
    have h : (⟨u y.1, fibreAt (u y.1) (tubeInv U r (u y.1, y.2))⟩ : TangentBundle J N) ∈
        tube J U r := by
      rw [mk_fibreAt hq]
      exact tubeInv_mem hy
    exact h
  left_inv' z hz := by
    have h : tubeInv U r (u z.proj, riemannianExp J N (u z.proj) z.snd) = Pullback.lift u z :=
      tubeInv_tubeMap hr hz
    simp only [h]
    exact congrArg (TotalSpace.mk z.proj) (fibreAt_mk (u z.proj) z.snd)
  right_inv' y hy := by
    have hq := congrArg Prod.fst (tubeMap_tubeInv (J := J) hy)
    refine Prod.ext rfl ?_
    have h := congrArg Prod.snd (tubeMap_tubeInv (J := J) hy)
    rw [← mk_fibreAt hq] at h
    exact h
  open_source := (isOpen_tube hU).preimage (Bundle.Pullback.contMDiff_lift u hu).continuous
  open_target := ((isLocalDiffeomorphOn_tubeMap hr).isLocalHomeomorphOn.isOpen_image
    (isOpen_tube hU)).preimage ((u.continuous.comp continuous_fst).prodMk continuous_snd)
  contMDiffOn_toFun := by
    have h : ContMDiffOn (I.prod 𝓘(ℝ, E')) (J.prod J) ∞ (tubeMap ∘ Pullback.lift u)
        (Pullback.lift u ⁻¹' tube J U r) :=
      (isLocalDiffeomorphOn_tubeMap hr).contMDiffOn.comp
        (Bundle.Pullback.contMDiff_lift u hu).contMDiffOn fun _ hz ↦ hz
    exact (contMDiff_proj _).contMDiffOn.prodMk (contMDiff_snd.comp_contMDiffOn h)
  contMDiffOn_invFun y hy := by
    refine (Bundle.Pullback.contMDiffWithinAt_iff u hu.contMDiffAt).2
      ⟨contMDiff_fst.contMDiffAt.contMDiffWithinAt, ?_⟩
    have h : ContMDiffOn (I.prod J) J.tangent ∞
        (fun y : M × N ↦ (tubeInv U r (u y.1, y.2) : TangentBundle J N))
        ((fun y : M × N ↦ (u y.1, y.2)) ⁻¹' (tubeMap '' tube J U r)) :=
      (contMDiffOn_tubeInv hr hU).comp
        ((hu.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ hy ↦ hy
    exact (h y hy).congr (fun y' hy' ↦ mk_fibreAt (congrArg Prod.fst (tubeMap_tubeInv hy')))
      (mk_fibreAt (congrArg Prod.fst (tubeMap_tubeInv (J := J) hy)))

variable {u : C(M, N)} (hu : ContMDiff I J ∞ u) (hU : IsOpen U)

/-- The value of the exponential map along `u` at `(x, v)` is `(x, exp_{u x} v)`. -/
@[simp]
theorem riemannianExpGraphTube_apply
    (z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))) :
    riemannianExpGraphTube hu hU hr z = (z.proj, riemannianExp J N (u z.proj) z.snd) := (rfl)

/-- The source of the exponential map along `u` is the tube of vectors of norm less than `r`. -/
theorem mem_riemannianExpGraphTube_source (huU : ∀ x, u x ∈ U)
    {z : TotalSpace E' ((u : M → N) *ᵖ (TangentSpace J : N → Type _))} :
    z ∈ (riemannianExpGraphTube hu hU hr).source ↔ ‖(z.snd : TangentSpace J (u z.proj))‖ < r :=
  ⟨fun hz ↦ hz.2, fun hz ↦ ⟨huU _, hz⟩⟩

/-- The target of the exponential map along `u` consists of the pairs `(x, y)` such that `y` lies in
the image of the ball of radius `r` under `exp_{u x}`. -/
theorem mem_riemannianExpGraphTube_target (huU : ∀ x, u x ∈ U) {y : M × N} :
    y ∈ (riemannianExpGraphTube hu hU hr).target ↔
      y.2 ∈ riemannianExp J N (u y.1) '' Metric.ball 0 r := by
  have h := Set.ext_iff.1 (image_prodMk_proj_riemannianExp_setOf_norm_lt (I := J) (W := U) (r := r))
    (u y.1, y.2)
  exact h.trans (and_iff_right (huU y.1))

/-- The target of the exponential map along `u` contains the graph of `u`. -/
theorem prodMk_mem_riemannianExpGraphTube_target (huU : ∀ x, u x ∈ U) (hr₀ : 0 < r) (x : M) :
    (x, u x) ∈ (riemannianExpGraphTube hu hU hr).target :=
  (mem_riemannianExpGraphTube_target hr hu hU huU).2
    ⟨0, Metric.mem_ball_self hr₀, riemannianExp_zero _⟩

end TauCeti.Manifold
