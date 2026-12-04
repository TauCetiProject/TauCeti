/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Riemannian
import TauCeti.Topology.Order.Interval.Basic

/-!
# Quantitative ball coverage by local diffeomorphisms

The image of an open source ball of radius `R` under a partial diffeomorphism covers the
open target ball of radius `r` centered at the image of the source center, provided the
open source ball is contained in the domain and the closure of its image is contained
in the inverse domain. The inverse differential must have positive norm bound `C`
on the image of the open source ball, with `C * r ≤ R`.

The same constant controls radial distances of the inverse inside the target ball. For an
ordinary map that is locally diffeomorphic and injective on a compact closed source ball,
the forward bound `‖v‖ ≤ C * ‖df v‖` on the open source ball gives a preimage in that
open ball with the same radial distance bound.

A `C¹` map with differential norm bounded by a positive constant `C` on the open
source ball maps that ball into the open target ball of radius `C * R`.

This is the local coverage argument used in pointed geometric convergence, adapted from
[frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture), with
[frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) as a
supporting formalization reference.
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology NNReal

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]

omit [IsRiemannianManifold J N] in
private theorem inverse_edist_le_mul_pathELength
    (e : PartialDiffeomorph I J M N 1) {p : M} {R : ℝ≥0∞}
    (hp : p ∈ e.source) {C : ℝ≥0}
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace J (e x),
      ‖mfderiv J I e.symm (e x) v‖ ≤ C * ‖v‖)
    {γ : ℝ → N} {t : ℝ} (ht : 0 ≤ t)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ (Icc 0 t))
    (h0 : γ 0 = e p)
    (htarget : MapsTo γ (Icc 0 t) e.target)
    (hinterior : MapsTo γ (Ioo 0 t) (e '' Metric.eball p R)) :
    edist p (e.symm (γ t)) ≤ C * pathELength J γ 0 t := by
  have hlength := TauCeti.Manifold.pathELength_comp_le_mul_of_norm_mfderiv_le
    ((hγ.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    (fun s hs ↦ e.symm.mdifferentiableAt one_ne_zero (htarget ⟨hs.1.le, hs.2.le⟩))
    (C := C) (fun s hs ↦ by
      obtain ⟨x, hx, hxe⟩ := hinterior hs
      rw [← hxe]
      exact hbound x hx _)
  have hd : edist (e.symm (γ 0)) (e.symm (γ t)) ≤ C * pathELength J γ 0 t :=
    (TauCeti.IsRiemannianManifold.edist_le_pathELength
      (e.symm.contMDiffOn.comp hγ htarget) ht).trans hlength
  have hstart : e.symm (γ 0) = p := h0.symm ▸ e.toPartialEquiv.left_inv hp
  rwa [hstart] at hd

/-- The image of the open source ball of radius `R` contains the open ball of radius `r`
centered at `e p` when the inverse differential has positive norm bound `C` on the
image of the open source ball and `C * r ≤ R`, assuming the open source ball lies
in `e.source` and the closure of its image lies in `e.target`. -/
theorem eball_subset_image_eball_of_norm_mfderiv_symm_le
    (e : PartialDiffeomorph I J M N 1) {p : M} {R r : ℝ≥0∞} {C : ℝ≥0}
    (hC : C ≠ 0) (hsource : Metric.eball p R ⊆ e.source)
    (hclosure : closure (e '' Metric.eball p R) ⊆ e.target) (hr : (C : ℝ≥0∞) * r ≤ R)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace J (e x),
      ‖mfderiv J I e.symm (e x) v‖ ≤ C * ‖v‖) :
    Metric.eball (e p) r ⊆ e '' Metric.eball p R := by
  intro y hy
  have hrpos : 0 < r := Metric.pos_of_mem_eball hy
  have hRpos : 0 < R := (ENNReal.mul_pos (by exact_mod_cast hC) hrpos.ne').trans_le hr
  have hp := hsource (Metric.mem_eball_self hRpos)
  have hV : IsOpen (e '' Metric.eball p R) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_eball hsource
  by_contra hyimage
  rw [Metric.mem_eball', IsRiemannianManifold.out (I := J)] at hy
  obtain ⟨γ, h0, h1, hγ, hlength⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨t, ht, htpos, htnot, htclosure, hbefore⟩ := hV.exists_first_exit hγ.continuousOn
    (by rw [h0]; exact mem_image_of_mem e (Metric.mem_eball_self hRpos))
    ⟨1, by norm_num, by simpa only [h1] using hyimage⟩
  have httarget := hclosure htclosure
  have htarget : MapsTo γ (Icc 0 t) e.target := by
    intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · simpa only [hst] using httarget
    · exact hclosure (subset_closure (hbefore s ⟨hs.1, hst⟩))
  have hdist := e.inverse_edist_le_mul_pathELength hp hbound htpos.le
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 htarget
    (fun s hs ↦ hbefore s ⟨hs.1.le, hs.2⟩)
  have hsmall : e.symm (γ t) ∈ Metric.eball p R := by
    rw [Metric.mem_eball']
    refine hdist.trans_lt (lt_of_lt_of_le ?_ hr)
    simpa only [mul_comm] using
      ENNReal.mul_lt_mul_left (by exact_mod_cast hC) ENNReal.coe_ne_top
        ((Manifold.pathELength_mono le_rfl ht.2).trans_lt hlength)
  apply htnot
  rw [e.toPartialEquiv.image_eq_target_inter_inv_preimage hsource]
  exact ⟨httarget, hsmall⟩

/-- On the covered open ball centered at the image of the source center, the inverse expands
radial extended distances from that center by at most the positive differential bound `C`.
This assumes the open source ball lies in `e.source`, the closure of its image lies
in `e.target`, and `C * r ≤ R`. -/
theorem edist_symm_le_mul_of_norm_mfderiv_symm_le
    (e : PartialDiffeomorph I J M N 1) {p : M} {R r : ℝ≥0∞} {C : ℝ≥0}
    (hC : C ≠ 0) (hsource : Metric.eball p R ⊆ e.source)
    (hclosure : closure (e '' Metric.eball p R) ⊆ e.target) (hr : (C : ℝ≥0∞) * r ≤ R)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace J (e x),
      ‖mfderiv J I e.symm (e x) v‖ ≤ C * ‖v‖) {y : N}
    (hy : y ∈ Metric.eball (e p) r) :
    edist p (e.symm y) ≤ C * edist (e p) y := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  have hRpos := (ENNReal.mul_pos hC0 (Metric.pos_of_mem_eball hy).ne').trans_le hr
  have hp := hsource (Metric.mem_eball_self hRpos)
  have hcover := e.eball_subset_image_eball_of_norm_mfderiv_symm_le
    hC hsource hclosure hr hbound
  rw [← ENNReal.div_le_iff' hC0 ENNReal.coe_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hnear : Manifold.riemannianEDist J (e p) y < min c r := by
    rw [← IsRiemannianManifold.out (I := J)]
    exact lt_min hc (Metric.mem_eball'.1 hy)
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hnear
  have hmaps : MapsTo γ (Icc 0 1) (e '' Metric.eball p R) := by
    intro t ht
    exact hcover (TauCeti.Manifold.mem_eball_of_pathELength_lt hγ h0
      (hlen.trans_le (min_le_right _ _)) ht)
  have hd := e.inverse_edist_le_mul_pathELength hp hbound zero_le_one hγ h0
    (hmaps.mono_right (subset_closure.trans hclosure))
    (hmaps.mono_left Ioo_subset_Icc_self)
  rw [h1] at hd
  have hmul : edist p (e.symm y) ≤ (C : ℝ≥0∞) * c :=
    hd.trans (by gcongr; exact hlen.le.trans (min_le_left _ _))
  exact (ENNReal.div_le_iff' hC0 ENNReal.coe_ne_top).2 hmul

end PartialDiffeomorph

namespace IsLocalDiffeomorphOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]

/-- For a map locally diffeomorphic and injective on a compact closed source ball of radius
`R`, each point `y` in the open target ball of radius `r` centered at `f p` has a preimage
`x` in the open source ball with `edist p x ≤ C * edist (f p) y`. The forward differential
satisfies `‖v‖ ≤ C * ‖df v‖` on the open source ball, `C` is positive, and `C * r ≤ R`. -/
theorem exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv {f : M → N}
    {p : M} {R r : ℝ≥0∞} {C : ℝ≥0}
    (hf : IsLocalDiffeomorphOn I J 1 f (Metric.closedEBall p R))
    (hinj : InjOn f (Metric.closedEBall p R)) (hC : C ≠ 0)
    (hcompact : IsCompact (Metric.closedEBall p R)) (hr : (C : ℝ≥0∞) * r ≤ R)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖v‖ ≤ C * ‖mfderiv I J f x v‖) {y : N} (hy : y ∈ Metric.eball (f p) r) :
    ∃ x ∈ Metric.eball p R, f x = y ∧ edist p x ≤ C * edist (f p) y := by
  have : Nonempty M := ⟨p⟩
  -- Native manifold separation turns compact image sets into closed sets.
  let : T1Space N := J.t1Space N
  let : EMetricSpace N := .ofT0PseudoEMetricSpace N
  obtain ⟨U, hU, hKU, hInj, hLoc⟩ :=
    hinj.exists_isOpen_superset_isLocalDiffeomorphOn hcompact (fun x hx ↦ hf ⟨x, hx⟩)
  let e := hLoc.partialDiffeomorphOfInjOn hU hInj
  have he : (e : M → N) = f := hLoc.coe_partialDiffeomorphOfInjOn hU hInj
  have hs : Metric.closedEBall p R ⊆ e.source := by
    simpa only [e, partialDiffeomorphOfInjOn_source] using hKU
  have hclosed : IsClosed (e '' Metric.closedEBall p R) :=
    (hcompact.image_of_continuousOn (e.contMDiffOn.continuousOn.mono hs)).isClosed
  have hsource := (Metric.eball_subset_closedEBall (x := p) (ε := R)).trans hs
  have hclosure : closure (e '' Metric.eball p R) ⊆ e.target :=
    (hclosed.closure_subset_iff.2 (image_mono Metric.eball_subset_closedEBall)).trans
      (e.toPartialEquiv.mapsTo.mono_left hs).image_subset
  have hb (x) (hx : x ∈ Metric.eball p R) (v : TangentSpace J (e x)) :
      ‖mfderiv J I e.symm (e x) v‖ ≤ C * ‖v‖ := by
    have hxs := hsource hx
    have he' (w : TangentSpace I x) : ‖w‖ ≤ C * ‖mfderiv I J e x w‖ := by
      rw [he]
      exact hbound x hx w
    exact (e.toOpenPartialHomeomorph.norm_mfderiv_symm_le_iff hxs
      (e.mdifferentiableAt one_ne_zero hxs)
      (e.symm.mdifferentiableAt one_ne_zero (e.map_source hxs))).mpr he' v
  have hy' : y ∈ Metric.eball (e p) r := by simpa only [he] using hy
  obtain ⟨x, hx, hxy⟩ :=
    e.eball_subset_image_eball_of_norm_mfderiv_symm_le hC hsource hclosure hr hb hy'
  have hinverse : e.symm y = x := hxy ▸ e.toPartialEquiv.left_inv (hsource hx)
  refine ⟨x, hx, by simpa only [← he] using hxy, ?_⟩
  simpa only [hinverse, he] using
    e.edist_symm_le_mul_of_norm_mfderiv_symm_le hC hsource hclosure hr hb hy'

/-- A map locally diffeomorphic and injective on a compact closed source ball of radius
`R` maps the open source ball onto a set containing the open target ball of radius `r`
centered at `f p` when `‖v‖ ≤ C * ‖df v‖` on the open source ball, `C` is positive,
and `C * r ≤ R`. -/
theorem eball_subset_image_eball_of_norm_le_mul_norm_mfderiv {f : M → N}
    {p : M} {R r : ℝ≥0∞} {C : ℝ≥0}
    (hf : IsLocalDiffeomorphOn I J 1 f (Metric.closedEBall p R))
    (hinj : InjOn f (Metric.closedEBall p R)) (hC : C ≠ 0)
    (hcompact : IsCompact (Metric.closedEBall p R)) (hr : (C : ℝ≥0∞) * r ≤ R)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖v‖ ≤ C * ‖mfderiv I J f x v‖) :
    Metric.eball (f p) r ⊆ f '' Metric.eball p R := by
  intro y hy
  obtain ⟨x, hx, hxy, _⟩ :=
    hf.exists_preimage_eball_edist_le_mul_of_norm_le_mul_norm_mfderiv hinj hC hcompact hr hbound hy
  exact ⟨x, hx, hxy⟩

end IsLocalDiffeomorphOn

namespace ContMDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]

/-- A `C¹` map on the open source ball of radius `R` whose differential has positive
norm bound `C` there sends that ball into the open ball of radius `C * R` centered at
the image of the source center. -/
theorem image_eball_subset_of_norm_mfderiv_le {f : M → N} {p : M} {R : ℝ≥0∞} {C : ℝ≥0}
    (hf : ContMDiffOn I J 1 f (Metric.eball p R)) (hC : C ≠ 0)
    (hbound : ∀ x ∈ Metric.eball p R, ∀ v : TangentSpace I x,
      ‖mfderiv I J f x v‖ ≤ C * ‖v‖) :
    f '' Metric.eball p R ⊆ Metric.eball (f p) ((C : ℝ≥0∞) * R) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_eball', IsRiemannianManifold.out (I := I)] at hx
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hx
  have hmaps : MapsTo γ (Icc 0 1) (Metric.eball p R) := fun _ ht ↦
    TauCeti.Manifold.mem_eball_of_pathELength_lt hγ h0 hlen ht
  have hlength := TauCeti.Manifold.pathELength_comp_le_mul_of_norm_mfderiv_le
    ((hγ.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    (fun t ht ↦ (hf.mdifferentiableOn one_ne_zero).mdifferentiableAt
      (Metric.isOpen_eball.mem_nhds (hmaps (Ioo_subset_Icc_self ht))))
    (C := C) (fun t ht ↦ hbound (γ t) (hmaps (Ioo_subset_Icc_self ht)) _)
  have hd := (TauCeti.IsRiemannianManifold.edist_le_pathELength
    (hf.comp hγ hmaps) zero_le_one).trans hlength
  rw [Metric.mem_eball']
  simp only [Function.comp_apply, h0, h1] at hd
  exact hd.trans_lt (ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 hC) ENNReal.coe_ne_top hlen)

end ContMDiffOn
