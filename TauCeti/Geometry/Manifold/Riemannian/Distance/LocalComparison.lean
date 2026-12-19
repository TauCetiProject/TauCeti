/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Topology.Order.Interval.Basic

/-!
# Distance comparison from a local differential bound

An almost minimizing curve stays in a controlled ball when the distance from the
center to its start, plus the distance to its endpoint, is less than the ball radius.
A differential bound on that ball then controls the distance between the images
of the endpoints.

When the differential bound holds on the preimage of a target ball, a first-exit argument
gives the distance comparison if the distance from the target center to the starting image
plus the scaled source distance is smaller than the target radius
(`riemannianEDist_le_mul_of_norm_mfderiv_le_on_target_ball`).

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 3.15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A curve beginning at `x` stays in the ball about `p` when the sum of its length and
the distance from `p` to `x` is smaller than the radius. -/
theorem riemannianEDist_lt_of_add_pathELength_lt {γ : ℝ → M} {p x : M} {r : ℝ≥0∞}
    (hγ : CMDiff[Icc 0 1] 1 γ) (hγ0 : γ 0 = x)
    (hlen : riemannianEDist I p x + pathELength I γ 0 1 < r)
    {t : ℝ} (ht : t ∈ Icc 0 1) : riemannianEDist I p (γ t) < r := by
  have hpref := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
  exact setOfPred_riemannianEDist_le_subset_setOfPred_riemannianEDist_lt hlen
    (hpref.trans (pathELength_mono le_rfl ht.2))

/-- A differential bound on an intrinsic ball controls distance between two points if the
ball has room for an almost minimizing path between them. -/
theorem riemannianEDist_le_mul_of_norm_mfderiv_le_on_ball {f : M → N}
    (hf : ContMDiff I J 1 f) {C : ℝ≥0} {p x y : M} {r : ℝ≥0∞}
    (hball : riemannianEDist I p x + riemannianEDist I x y < r)
    (hbound : ∀ z : M, riemannianEDist I p z < r → ∀ v : TangentSpace I z,
      ‖mfderiv I J f z v‖ ≤ C * ‖v‖) :
    riemannianEDist J (f x) (f y) ≤ C * riemannianEDist I x y := by
  let d := riemannianEDist I p x
  have hd : d ≠ ⊤ := ((le_add_right le_rfl).trans_lt hball).ne_top
  have hcancel : AddLECancellable d := WithTop.addLECancellable_of_ne_top hd
  have hroom := hcancel.lt_tsub_of_add_lt_left hball
  have hpath {γ : ℝ → M} (h0 : γ 0 = x) (h1 : γ 1 = y) (hγ : CMDiff[Icc 0 1] 1 γ)
      (hlen : pathELength I γ 0 1 < r - d) :
      riemannianEDist J (f x) (f y) ≤ C * pathELength I γ 0 1 := by
    have hinside (t : ℝ) (ht : t ∈ Icc 0 1) : riemannianEDist I p (γ t) < r :=
      riemannianEDist_lt_of_add_pathELength_lt hγ h0
        (hcancel.lt_tsub_iff_left.mp hlen) ht
    have himage := riemannianEDist_le_pathELength (hf.comp_contMDiffOn hγ)
      (congrArg f h0) (congrArg f h1) zero_le_one
    have hline := pathELength_comp_le_mul_of_norm_mfderiv_le
      ((hγ.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
      (fun t _ ↦ (hf (γ t)).mdifferentiableAt one_ne_zero)
      (fun t ht ↦ hbound (γ t) (hinside t (Ioo_subset_Icc_self ht)) _)
    exact himage.trans hline
  exact le_mul_riemannianEDist_of_forall_short_paths hroom fun _ ↦ hpath

section TargetBall

variable [IsManifold J 1 N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

private theorem riemannianEDist_image_le_mul_pathELength_of_target_ball {f : M → N}
    {C : ℝ≥0} {p : N} {r : ℝ≥0∞}
    (hf : Continuous f) (hsmooth : ContMDiffOn I J 1 f (f ⁻¹' {w | riemannianEDist J p w < r}))
    {γ : ℝ → M} (hγ : CMDiff[Icc 0 1] 1 γ)
    (hroom : riemannianEDist J p (f (γ 0)) + C * pathELength I γ 0 1 < r)
    (hbound : ∀ z : M, riemannianEDist J p (f z) < r → ∀ v : TangentSpace I z,
      ‖mfderiv I J f z v‖ ≤ C * ‖v‖) :
    riemannianEDist J (f (γ 0)) (f (γ 1)) ≤ C * pathELength I γ 0 1 := by
  let U : Set N := {w | riemannianEDist J p w < r}
  have hopen : IsOpen U := isOpen_setOfPred_riemannianEDist_lt J p r
  have hcont := hf.comp_continuousOn hγ.continuousOn
  have hprefix {t : ℝ} (ht : t ∈ Icc 0 1) (hinside : MapsTo (f ∘ γ) (Icc 0 t) U) :
      riemannianEDist J (f (γ 0)) (f (γ t)) ≤ C * pathELength I γ 0 1 := by
    have hγt := hγ.mono (Icc_subset_Icc le_rfl ht.2)
    have himage := hsmooth.comp hγt hinside
    refine (riemannianEDist_le_pathELength himage rfl rfl ht.1).trans ?_
    refine (pathELength_comp_le_mul_of_norm_mfderiv_le
      ((hγt.mdifferentiableOn one_ne_zero).mono Ioo_subset_Icc_self) ?_ ?_).trans
        (mul_le_mul_right (pathELength_mono le_rfl ht.2) _)
    · intro s hs
      have hs' := hinside (Ioo_subset_Icc_self hs)
      exact ((hsmooth (γ s) hs').contMDiffAt ((hopen.preimage hf).mem_nhds hs')).mdifferentiableAt
        one_ne_zero
    · exact fun s hs ↦ hbound (γ s) (hinside (Ioo_subset_Icc_self hs)) _
  by_cases hex : ∃ t ∈ Icc (0 : ℝ) 1, (f ∘ γ) t ∉ U
  · obtain ⟨T, hT, hTpos, hout, _, hbefore⟩ := hopen.exists_first_exit hcont
      ((le_add_right le_rfl).trans_lt hroom) hex
    have := right_nhdsWithin_Ioo_neBot hTpos
    have hlim := ((hcont T hT).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hT.2))).tendsto
    have hle := (isClosed_setOfPred_riemannianEDist_le J (f (γ 0))
      (C * pathELength I γ 0 1)).mem_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun t ht ↦
          hprefix ⟨ht.1.le, ht.2.le.trans hT.2⟩ fun s hs ↦ hbefore s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    exact (hout (setOfPred_riemannianEDist_le_subset_setOfPred_riemannianEDist_lt hroom hle)).elim
  exact hprefix (right_mem_Icc.mpr zero_le_one) fun t ht ↦ not_not.mp fun h ↦ hex ⟨t, ht, h⟩

/-- A bound on the differential over the preimage of a target ball controls the distance of the
images when the starting image and scaled source distance fit in that ball. -/
theorem riemannianEDist_le_mul_of_norm_mfderiv_le_on_target_ball {f : M → N}
    {C : ℝ≥0} {x y : M} {p : N} {r : ℝ≥0∞} (hf : Continuous f)
    (hsmooth : ContMDiffOn I J 1 f (f ⁻¹' {w | riemannianEDist J p w < r})) (hC : C ≠ 0)
    (hroom : riemannianEDist J p (f x) + C * riemannianEDist I x y < r)
    (hbound : ∀ z : M, riemannianEDist J p (f z) < r → ∀ v : TangentSpace I z,
      ‖mfderiv I J f z v‖ ≤ C * ‖v‖) :
    riemannianEDist J (f x) (f y) ≤ C * riemannianEDist I x y := by
  let d := riemannianEDist J p (f x)
  have hd : d ≠ ⊤ := ((le_add_right le_rfl).trans_lt hroom).ne_top
  have hc := ENNReal.coe_ne_zero.2 hC
  have hcancel : AddLECancellable d := WithTop.addLECancellable_of_ne_top hd
  have hmargin : riemannianEDist I x y < (r - d) / C :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc) (Or.inl ENNReal.coe_ne_top)).2 <|
      by simpa only [mul_comm] using hcancel.lt_tsub_of_add_lt_left hroom
  refine le_mul_riemannianEDist_of_forall_short_paths hmargin ?_
  intro γ h0 h1 hγ hlen
  have hscaled := (ENNReal.lt_div_iff_mul_lt (Or.inl hc) (Or.inl ENNReal.coe_ne_top)).mp hlen
  have hpathroom : riemannianEDist J p (f (γ 0)) + C * pathELength I γ 0 1 < r := by
    rw [h0]
    exact hcancel.lt_tsub_iff_left.mp (by simpa only [mul_comm] using hscaled)
  simpa only [h0, h1] using
    riemannianEDist_image_le_mul_pathELength_of_target_ball hf hsmooth hγ hpathroom hbound

end TargetBall

end TauCeti.Manifold
