/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.NullCovector
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.LipschitzOneSided
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Material

/-!
# Causal curves ending on a sound-null hypersurface

Let `C = {φ = 0}` be a hypersurface in the half-space `t₀ ≤ t` whose conormal `dφ` is future null
for a cone field `κ = (c, v)`, and let the field be given on a subset `D` of the wedge, the
half-space `t₀ ≤ t` with `{φ < 0}` removed. Let `D` be relatively open in the wedge at the points of
`C`: near such a point after the time `t₀`, it is the whole side `0 ≤ φ`. In particular `D` contains
`C`. Let `N` be the wave normal of `dφ`. Then `C` is ruled by the integral curves of the null
velocity `v - c N`, its *null generators*.

Suppose that `φ` is `C²` and `κ` is `C¹`. A past causal curve in `D` which ends at a point of `C`
cannot leave `C`: since `dφ (1, w) ≥ -K φ` near `C` for all velocities `w` in the cones, the
function `exp (K t) φ` is nondecreasing along the curve, and it vanishes at the end. On `C` the
velocity satisfies `dφ (1, w) = 0`, which leaves only `w = v - c N`. The null velocity is Lipschitz
on `D` near the points of `C` after the time `t₀`, so two such curves with the same end point agree:
into the past, causal curves do not branch on `C`. Consequently, if each point of `C` is the end of
a causal curve in `C` from the initial slice, then the causal pasts in `D` of the points of `C` lie
in `C`, and every past-inextendible causal curve in `D` which ends on `C` is one of these curves,
and reaches the initial slice.

For `φ` of class `C¹` only, the null velocity is merely continuous, and the null generators can
branch.

## Main results

* `TauCeti.CompressibleEuler.IsPastCausalCurve.exists_eqOn_of_mem_characteristicHypersurface`: two
  past causal curves in `D` with the same end point on `C` agree near the end point.
* `TauCeti.CompressibleEuler.IsPastCausalCurve.eqOn_of_characteristicHypersurface`: a past causal
  curve in `D` and one in `C` with the same end point agree at their common times.
* `TauCeti.CompressibleEuler.causalPast_subset_characteristicHypersurface`: causal pasts in `D` of
  points of `C` lie in `C`.
* `TauCeti.CompressibleEuler.characteristicHypersurface_subset_futureDomainOfDependence`: the
  points of `C` depend on the initial slice.

## References

* Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, Surveys of
  Modern Mathematics 9, 2014 (arXiv:1212.2867): null hypersurfaces of the acoustical metric and
  their generators.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*, 1973,
  §4.2 and §4.5: null hypersurfaces and causal curves.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : ℝ × E → ℝ × E} {t₀ : ℝ} {W D : Set (ℝ × E)} {φ : ℝ × E → ℝ} {q : ℝ × E}

/-- The null velocity `v - c N` of the cone field `κ = (c, v)` and the function `φ`, where `N` is
the wave normal of `dφ`. -/
private noncomputable def nullVelocity (κ : ℝ × E → ℝ × E) (φ : ℝ × E → ℝ) (q : ℝ × E) : E :=
  (κ q).2 - (κ q).1 • waveNormal (fderiv ℝ φ q)

/-- What is used of the hypersurface `{φ = 0}` near one of its points: the set `N` is open, `φ` is
`C¹` on `N`, and on `D ∩ N` one has `0 ≤ φ`, the null velocity `V` is `K`-Lipschitz,
`dφ (1, V) ≥ -K φ`, with `dφ (1, V) = 0` where `φ = 0`, and the spatial part of `dφ` is nonzero. The
velocities `w` in the cones then satisfy `dφ (1, w) ≥ -K φ` as well, by
`apply_sub_smul_waveNormal_le`, and where `φ = 0` only `w = V` has `dφ (1, w) ≤ 0`, by
`eq_sub_smul_waveNormal_of_apply_le`. -/
private structure IsNullNeighborhood (κ : ℝ × E → ℝ × E) (D : Set (ℝ × E)) (φ : ℝ × E → ℝ)
    (K : ℝ≥0) (N : Set (ℝ × E)) : Prop where
  isOpen : IsOpen N
  contDiffOn : ContDiffOn ℝ 1 φ N
  nonneg : ∀ y ∈ D ∩ N, 0 ≤ φ y
  lipschitzOnWith : LipschitzOnWith K (nullVelocity κ φ) (D ∩ N)
  neg_mul_le : ∀ y ∈ D ∩ N, -(K * φ y) ≤ fderiv ℝ φ y (1, nullVelocity κ φ y)
  eq_zero : ∀ y ∈ D ∩ N, φ y = 0 → fderiv ℝ φ y (1, nullVelocity κ φ y) = 0
  comp_inr_ne_zero : ∀ y ∈ D ∩ N, (fderiv ℝ φ y).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0

/-- The points of a sound-null hypersurface after the time `t₀` have neighbourhoods `N` as in
`IsNullNeighborhood`. -/
private theorem exists_isNullNeighborhood (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W)
    (hnull : ∀ p ∈ characteristicHypersurface t₀ W φ, IsFutureNullCovector (κ p) (fderiv ℝ φ p))
    (hD : D ⊆ characteristicWedge t₀ W φ) (hq : q ∈ characteristicHypersurface t₀ W φ)
    (hqt : t₀ < q.1) (hDq : D ∈ 𝓝[characteristicWedge t₀ W φ] q) (hκ : ContDiffWithinAt ℝ 1 κ D q) :
    ∃ K N, q ∈ N ∧ IsNullNeighborhood κ D φ K N := by
  obtain ⟨hqW, -, hq₀⟩ := mem_characteristicHypersurface.1 hq
  have hφq : ContDiffAt ℝ 2 φ q := hφ.contDiffAt (hW.mem_nhds hqW)
  have hdφ : ContDiffAt ℝ 1 (fderiv ℝ φ) q := hφq.fderiv_right (by norm_num)
  have hne := (hnull q hq).comp_inr_ne_zero
  have hV : ContDiffWithinAt ℝ 1 (nullVelocity κ φ) D q :=
    hκ.snd.sub (hκ.fst.smul ((contDiffAt_waveNormal hne).comp q hdφ).contDiffWithinAt)
  have hstrict := hφq.hasStrictFDerivAt_fderiv two_ne_zero
  have hside : ∀ᶠ y in 𝓝 q, y ∈ D ↔ 0 ≤ φ y := by
    filter_upwards [hW.mem_nhds hqW, continuous_fst.continuousAt.eventually_const_lt hqt,
      eventually_nhdsWithin_iff.1 (eventually_mem_set.2 hDq)] with y hyW hyt hy
    exact ⟨fun h ↦ (mem_characteristicWedge.1 (hD h)).2 hyW,
      fun h ↦ hy (mem_characteristicWedge.2 ⟨le_of_lt hyt, fun _ ↦ h⟩)⟩
  have hzero : ∀ᶠ y in 𝓝 q, φ y = 0 → fderiv ℝ φ y (1, nullVelocity κ φ y) = 0 := by
    filter_upwards [hW.mem_nhds hqW, continuous_fst.continuousAt.eventually_const_lt hqt]
      with y hyW hyt hy
    exact (hnull y (mem_characteristicHypersurface.2
      ⟨hyW, le_of_lt hyt, hy⟩)).apply_nullGenerator_eq_zero
  obtain ⟨K₁, U, hU, hK₁⟩ :=
    hV.exists_lipschitzOnWith_of_nonneg hstrict (hnull q hq).ne_zero hside
  obtain ⟨K₂, hK₂⟩ := (hdφ.contDiffWithinAt.clm_apply
    (contDiffWithinAt_const.prodMk hV)).exists_eventually_neg_mul_le hstrict (hnull q hq).ne_zero
      hq₀ hside (hzero.mono fun y hy hy₀ ↦ (hy hy₀).ge)
  have hne' : ∀ᶠ y in 𝓝 q, (fderiv ℝ φ y).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0 :=
    (hdφ.continuousAt.clm_comp continuousAt_const).eventually_ne hne
  obtain ⟨N, hN, hNo, hqN⟩ := eventually_nhds_iff.1 ((eventually_mem_set.2 hU).and
    (hside.and (hzero.and ((eventually_nhdsWithin_iff.1 hK₂).and
      (hne'.and (eventually_mem_set.2 (hW.mem_nhds hqW)))))))
  refine ⟨max K₁ K₂, N, hqN, hNo, (hφ.of_le one_le_two).mono fun y hy ↦ (hN y hy).2.2.2.2.2,
    fun y hy ↦ (hN y hy.2).2.1.1 hy.1,
    (hK₁.weaken (le_max_left _ _)).mono fun y hy ↦ ⟨hy.1, (hN y hy.2).1⟩,
    fun y hy ↦ ?_, fun y hy ↦ (hN y hy.2).2.2.1, fun y hy ↦ (hN y hy.2).2.2.2.2.1⟩
  refine le_trans (neg_le_neg ?_) ((hN y hy.2).2.2.2.1 hy.1)
  have h₀ : 0 ≤ φ y := (hN y hy.2).2.1.1 hy.1
  gcongr
  exact le_max_right _ _

namespace IsNullNeighborhood

variable {K : ℝ≥0} {N : Set (ℝ × E)} {x z : ℝ → E} {a b : ℝ}

/-- **Causal curves ending on the hypersurface stay on it.** If the curve ends at a zero of `φ`,
then `φ` vanishes along it. -/
private theorem apply_eq_zero (h : IsNullNeighborhood κ D φ K N)
    (hx : IsCausalCurve κ (D ∩ N) (Icc a b) x) (hb : φ (b, x b) = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    φ (t, x t) = 0 := by
  have hφ : ∀ y ∈ N, HasFDerivAt φ (fderiv ℝ φ y) y := fun y hy ↦
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hu : ContDiffOn ℝ 1 (fun y : ℝ × E ↦ Real.exp (K * y.1) * φ y) N :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn.mul h.contDiffOn
  have hmono := (hx.of_mem fun s hs ↦ (hx.mem s hs).2).monotoneOn_of_fderivWithin_nonneg hu
    h.isOpen.uniqueDiffOn fun s hs w hw ↦ by
      have hy := hx.mem s hs
      have hd : HasFDerivAt (fun y : ℝ × E ↦ Real.exp (K * y.1) * φ y) _ (s, x s) :=
        ((hasFDerivAt_fst.const_mul (K : ℝ)).exp).mul (hφ _ hy.2)
      rw [fderivWithin_of_isOpen h.isOpen hy.2, hd.fderiv]
      have hle := (h.neg_mul_le _ hy).trans (apply_sub_smul_waveNormal_le _ hw)
      have hexp := Real.exp_pos (K * s)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
      nlinarith
  have hle := hmono ht (right_mem_Icc.2 (ht.1.trans ht.2)) ht.2
  simp only [hb, mul_zero] at hle
  exact (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)).antisymm (h.nonneg _ (hx.mem t ht))

/-- Causal curves ending on the hypersurface are integral curves of the null velocity. -/
private theorem hasDerivWithinAt (h : IsNullNeighborhood κ D φ K N)
    (hx : IsCausalCurve κ (D ∩ N) (Icc a b) x) (hb : φ (b, x b) = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt x (nullVelocity κ φ (t, x t)) (Icc a b) t := by
  have hcausal : IsCausalCurve (fun y ↦ (0, nullVelocity κ φ y)) (D ∩ N) (Icc a b) x := by
    refine ⟨hx.ordConnected, hx.mem, hx.locallyLipschitzOn, ?_⟩
    filter_upwards [hx.ae_norm_sub_le, hx.ae_hasDerivAt Subset.rfl,
      MeasureTheory.Measure.ae_ne MeasureTheory.volume a,
      MeasureTheory.Measure.ae_ne MeasureTheory.volume b] with s hs hs' hsa hsb hsI
    obtain ⟨w, hw, hwκ⟩ := hs' hsI
    have hI : Icc a b ∈ 𝓝 s :=
      Icc_mem_nhds (lt_of_le_of_ne hsI.1 hsa.symm) (lt_of_le_of_ne hsI.2 hsb)
    have hy := hx.mem s hsI
    -- The function `φ` vanishes along the curve, so `dφ (1, x') = 0`.
    have hd : HasDerivAt (fun r ↦ φ (r, x r)) (fderiv ℝ φ (s, x s) (1, w)) s :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy.2)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hw)
    have hd₀ : HasDerivAt (fun r ↦ φ (r, x r)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (mem_of_superset hI fun r hr ↦ h.apply_eq_zero hx hb hr)
    have hwV : w = nullVelocity κ φ (s, x s) :=
      eq_sub_smul_waveNormal_of_apply_le (h.comp_inr_ne_zero _ hy) hwκ
        ((hd.unique hd₀).trans (h.eq_zero _ hy (h.apply_eq_zero hx hb hsI)).symm).le
    refine ⟨(hs hsI).1, ?_⟩
    rw [derivWithin_of_mem_nhds hI, hw.deriv, hwV, sub_self, norm_zero]
  exact hcausal.hasDerivWithinAt_of_zero h.lipschitzOnWith.continuousOn ht

/-- Two causal curves with the same end point on the hypersurface agree. -/
private theorem eqOn (h : IsNullNeighborhood κ D φ K N) (hx : IsCausalCurve κ (D ∩ N) (Icc a b) x)
    (hz : IsCausalCurve κ (D ∩ N) (Icc a b) z) (hb : φ (b, x b) = 0) (hxz : x b = z b) :
    EqOn x z (Icc a b) := by
  have hderiv {y : ℝ → E} (hy : IsCausalCurve κ (D ∩ N) (Icc a b) y) (hyb : φ (b, y b) = 0) :
      ∀ t ∈ Ioc a b, HasDerivWithinAt y (nullVelocity κ φ (t, y t)) (Iic t) t := fun t ht ↦
    (h.hasDerivWithinAt hy hyb (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin <|
      mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2)
  exact ODE_solution_unique_of_mem_Icc_left (v := fun t y ↦ nullVelocity κ φ (t, y)) (K := K)
    (s := fun t ↦ {y | (t, y) ∈ D ∩ N})
    (fun t _ ↦ LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ by
      simpa [Prod.dist_eq] using h.lipschitzOnWith.dist_le_mul _ hy _ hy')
    hx.continuousOn (hderiv hx hb) (fun t ht ↦ hx.mem t (Ioc_subset_Icc_self ht))
    hz.continuousOn (hderiv hz (hxz ▸ hb)) (fun t ht ↦ hz.mem t (Ioc_subset_Icc_self ht)) hxz

end IsNullNeighborhood

/-- **Causal curves do not branch on a sound-null hypersurface.** Let the hypersurface `C = {φ =
0}`, with `φ` of class `C²`, have a future null conormal for the cone field `κ`, which is given on a
subset `D` of the wedge. Let `D` be relatively open in the wedge at the point `q ∈ C` after the time
`t₀`, and let `κ` be `C¹` within `D` at `q`. Then two past causal curves in `D` which end at `q`,
and start earlier, agree on some interval `[b, q.1]` with `b < q.1`. -/
theorem IsPastCausalCurve.exists_eqOn_of_mem_characteristicHypersurface (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 2 φ W)
    (hnull : ∀ p ∈ characteristicHypersurface t₀ W φ, IsFutureNullCovector (κ p) (fderiv ℝ φ p))
    (hD : D ⊆ characteristicWedge t₀ W φ) (hq : q ∈ characteristicHypersurface t₀ W φ)
    (hqt : t₀ < q.1) (hDq : D ∈ 𝓝[characteristicWedge t₀ W φ] q)
    (hκ : ContDiffWithinAt ℝ 1 κ D q) {a : ℝ} (ha : a < q.1) {x z : ℝ → E}
    (hx : IsPastCausalCurve κ D q (Icc a q.1) x) (hz : IsPastCausalCurve κ D q (Icc a q.1) z) :
    ∃ b ∈ Ico a q.1, EqOn x z (Icc b q.1) := by
  obtain ⟨K, N, hqN, h⟩ := exists_isNullNeighborhood hW hφ hnull hD hq hqt hDq hκ
  have hnear {y : ℝ → E} (hy : IsPastCausalCurve κ D q (Icc a q.1) y) :
      ∀ᶠ t in 𝓝[Icc a q.1] q.1, (t, y t) ∈ N := by
    have hcont : ContinuousWithinAt (fun t ↦ (t, y t)) (Icc a q.1) q.1 :=
      continuousWithinAt_id.prodMk (hy.continuousOn _ hy.isGreatest.1)
    refine hcont.eventually (h.isOpen.mem_nhds ?_)
    simpa only [hy.apply_fst] using hqN
  rw [nhdsWithin_Icc_eq_nhdsLE ha] at hnear
  obtain ⟨b', hb', hbN⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ha).1 ((hnear hx).and (hnear hz))
  obtain ⟨b, hb'b, hb⟩ := exists_between (show b' < q.1 from hb')
  replace hbN := (Icc_subset_Ioc_iff hb.le).2 ⟨hb'b, le_rfl⟩ |>.trans hbN
  have hres {y : ℝ → E} (hy : IsPastCausalCurve κ D q (Icc a q.1) y)
      (hyN : ∀ t ∈ Icc (max a b) q.1, (t, y t) ∈ N) :
      IsCausalCurve κ (D ∩ N) (Icc (max a b) q.1) y :=
    hy.toIsCausalCurve.restrict ordConnected_Icc (Icc_subset_Icc_left (le_max_left _ _))
      (fun t ht ↦ ⟨hy.mem t (Icc_subset_Icc_left (le_max_left _ _) ht), hyN t ht⟩) fun _ _ ↦ rfl
  refine ⟨max a b, ⟨le_max_left _ _, max_lt ha hb⟩, h.eqOn
    (hres hx fun t ht ↦ (hbN (Icc_subset_Icc_left (le_max_right _ _) ht)).1)
    (hres hz fun t ht ↦ (hbN (Icc_subset_Icc_left (le_max_right _ _) ht)).2) ?_
    (hx.apply_fst.trans hz.apply_fst.symm)⟩
  rw [hx.apply_fst]
  exact (mem_characteristicHypersurface.1 hq).2.2

/-- **Causal curves ending on a sound-null hypersurface are its null generators.** Let the
hypersurface `C = {φ = 0}`, with `φ` of class `C²`, have a future null conormal for the `C¹` cone
field `κ` on a subset `D` of the wedge which is relatively open in it at the points of `C`. A past
causal curve in `D` and one in `C` with the same end point agree at their common times. -/
theorem IsPastCausalCurve.eqOn_of_characteristicHypersurface (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 2 φ W)
    (hnull : ∀ p ∈ characteristicHypersurface t₀ W φ, IsFutureNullCovector (κ p) (fderiv ℝ φ p))
    (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hκ : ContDiffOn ℝ 1 κ D) {p : ℝ × E} {J J' : Set ℝ} {x z : ℝ → E}
    (hx : IsPastCausalCurve κ D p J x)
    (hz : IsPastCausalCurve κ (characteristicHypersurface t₀ W φ) p J' z) :
    EqOn x z (J ∩ J') := by
  have hCD : characteristicHypersurface t₀ W φ ⊆ D := fun q hq ↦
    mem_of_mem_nhdsWithin (characteristicHypersurface_subset_characteristicWedge hq) (hDC q hq)
  -- Continuation into the past.
  rintro t ⟨ht, ht'⟩
  have hsub : Icc t p.1 ⊆ J := hx.ordConnected.out ht hx.isGreatest.1
  have hsub' : Icc t p.1 ⊆ J' := hz.ordConnected.out ht' hz.isGreatest.1
  have hclosed : IsClosed ({r | x r = z r} ∩ Icc t p.1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (hx.continuousOn.mono hsub) (hz.continuousOn.mono hsub')
  refine hclosed.Icc_subset_of_forall_exists_lt (hx.apply_fst.trans hz.apply_fst.symm)
    (fun r hr s hs ↦ ?_) ⟨le_rfl, hx.isGreatest.2 ht⟩
  have hrI : r ∈ Icc t p.1 := Ioc_subset_Icc_self hr.2
  have hrC := hz.mem r (hsub' hrI)
  have hrt : t₀ < r := (mem_characteristicHypersurface.1 (hz.mem t ht')).2.1.trans_lt hr.2.1
  have hxr := hx.toIsCausalCurve.isPastCausalCurve (hsub hrI)
  have hzr := hz.toIsCausalCurve.isPastCausalCurve (hsub' hrI)
  have hxz : x r = z r := hr.1
  rw [hxz] at hxr
  have hstr : max t s < r := max_lt hr.2.1 hs
  have hI : Icc (max t s) r ⊆ Icc t p.1 := Icc_subset_Icc (le_max_left _ _) hrI.2
  obtain ⟨b, hb, hbeq⟩ := IsPastCausalCurve.exists_eqOn_of_mem_characteristicHypersurface hW hφ
    hnull hD hrC hrt (hDC _ hrC) (hκ _ (hCD hrC)) hstr
    (hxr.restrict ordConnected_Icc (fun y hy ↦ ⟨hsub (hI hy), hy.2⟩) (right_mem_Icc.2 hstr.le)
      (fun y hy ↦ hx.mem y (hsub (hI hy))) fun _ _ ↦ rfl)
    (hzr.restrict ordConnected_Icc (fun y hy ↦ ⟨hsub' (hI hy), hy.2⟩) (right_mem_Icc.2 hstr.le)
      (fun y hy ↦ hCD (hz.mem y (hsub' (hI hy)))) fun _ _ ↦ rfl)
  exact ⟨b, hbeq (left_mem_Icc.2 hb.2.le), (le_max_right _ _).trans hb.1, hb.2⟩

/-- **Causal pasts of points of a sound-null hypersurface stay in it.** In the setting of
`IsPastCausalCurve.eqOn_of_characteristicHypersurface`, let the point `p ∈ C` be the end of a causal
curve in `C` which starts at the time `t₀`. Then the causal past of `p` in `D` lies in `C`. -/
theorem causalPast_subset_characteristicHypersurface (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W)
    (hnull : ∀ p ∈ characteristicHypersurface t₀ W φ, IsFutureNullCovector (κ p) (fderiv ℝ φ p))
    (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hκ : ContDiffOn ℝ 1 κ D) {p : ℝ × E}
    (hgen : ∃ J x, t₀ ∈ J ∧ IsPastCausalCurve κ (characteristicHypersurface t₀ W φ) p J x) :
    causalPast κ D p ⊆ characteristicHypersurface t₀ W φ := by
  intro q hq
  obtain ⟨J, x, hx, ht, hxq⟩ := mem_causalPast.1 hq
  obtain ⟨J', z, ht₀, hz⟩ := hgen
  have ht' : q.1 ∈ J' := hz.ordConnected.out ht₀ hz.isGreatest.1
    ⟨(mem_characteristicWedge.1 (hD (hx.mem _ ht))).1, hx.isGreatest.2 ht⟩
  have hmem := hz.mem _ ht'
  rwa [← hx.eqOn_of_characteristicHypersurface hW hφ hnull hD hDC hκ hz ⟨ht, ht'⟩, hxq] at hmem

/-- **The points of a sound-null hypersurface depend on the initial slice.** Let the hypersurface
`C = {φ = 0}`, with `φ` of class `C²`, have a future null conormal for the `C¹` cone field `κ` on
`D`. Here `D` lies in the wedge and is relatively open in it at the points of `C`. If every point of
`C` is the end of a causal curve in `C` which starts at the time `t₀`, then all past-inextendible
causal curves in `D` which end on `C` meet the initial slice. -/
theorem characteristicHypersurface_subset_futureDomainOfDependence (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 2 φ W)
    (hnull : ∀ p ∈ characteristicHypersurface t₀ W φ, IsFutureNullCovector (κ p) (fderiv ℝ φ p))
    (hgen : ∀ p ∈ characteristicHypersurface t₀ W φ, ∃ J x, t₀ ∈ J ∧
      IsPastCausalCurve κ (characteristicHypersurface t₀ W φ) p J x)
    (hD : D ⊆ characteristicWedge t₀ W φ)
    (hDC : ∀ p ∈ characteristicHypersurface t₀ W φ, D ∈ 𝓝[characteristicWedge t₀ W φ] p)
    (hκ : ContDiffOn ℝ 1 κ D) :
    characteristicHypersurface t₀ W φ ⊆ futureDomainOfDependence κ D ({t₀} ×ˢ univ) := by
  have hCD : characteristicHypersurface t₀ W φ ⊆ D := fun q hq ↦
    mem_of_mem_nhdsWithin (characteristicHypersurface_subset_characteristicWedge hq) (hDC q hq)
  intro p hp
  refine mem_futureDomainOfDependence.2 ⟨hCD hp, fun J x hx hinext ↦ ?_⟩
  obtain ⟨J', z, ht₀, hz⟩ := hgen p hp
  have hpt : t₀ ≤ p.1 := hz.isGreatest.2 ht₀
  have hJ' : Icc t₀ p.1 ⊆ J' := hz.ordConnected.out ht₀ hz.isGreatest.1
  have hJ : J ⊆ Icc t₀ p.1 := fun t ht ↦
    ⟨(mem_characteristicWedge.1 (hD (hx.mem t ht))).1, hx.isGreatest.2 ht⟩
  -- The curves `x` and `z` agree on `J`, so `z` extends `x` to the time `t₀`.
  have hJeq := isPastInextendible_iff.1 hinext _ z
    (hz.restrict ordConnected_Icc hJ' (right_mem_Icc.2 hpt) (fun t ht ↦ hCD (hz.mem t (hJ' ht)))
      fun _ _ ↦ rfl) hJ fun t ht ↦ (hx.eqOn_of_characteristicHypersurface hW hφ hnull hD hDC hκ hz
        ⟨ht, hJ' (hJ ht)⟩).symm
  exact ⟨t₀, hJeq.subset (left_mem_Icc.2 hpt), rfl, mem_univ _⟩

end TauCeti.CompressibleEuler
