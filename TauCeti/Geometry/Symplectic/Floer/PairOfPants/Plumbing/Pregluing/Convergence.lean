/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Congr
import TauCeti.Analysis.Calculus.FDeriv.UniformConvergence
import TauCeti.Analysis.Sobolev.Conformal.Homothety
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Convergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Near two pairs of pants broken at an orbit, the jets of `w_k - w_{R_k}` tend to zero

Let `u` and `u'` be maps on the pair of pants `S = ℂ ∖ {0, 1}`, the end `q ≠ ∞` of `u` and the
output end of `u'` converging to the same loop `x`. Their pre-glued composition
`w_R = TauCeti.Floer.preglueComposition q x u u' R` is a map on the plumbed sphere
`ℂ ∖ {c_q, ψ_R(1), c_r}` of neck length `2R`, with the cylindrical weight
`ρ_R = TauCeti.Floer.movingEndsWeight ![c_q, ψ_R(1), c_r]`, where `ψ_R` is the plumbing map
(`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap`) which inserts the second pair of pants into
the end `q`. The gluing theorem describes the Floer solutions on the plumbed sphere within an
`R`-independent distance of `w_R` in `W^{1,p}_0(ρ_R)` as glued solutions. To apply it to a sequence
of solutions converging to the broken configuration one needs an a priori estimate placing them
within that distance. This file proves the analytic core of that estimate.

Let `w_k` be `C¹` maps on the plumbed spheres of neck lengths `2R_k`, `R_k → ∞`, such that `w_k → u`
and `w_k ∘ ψ_{R_k} → u'` in `C¹`, locally uniformly on `S`, and such that, with constants
independent of `k`, `w_k` is exponentially close to the stationary cylinders over `x` on the neck
and over the end loops of `u` and `u'` on the four ends. Then for `1 ≤ p < ∞` the orthonormal jets
of `w_k - w_{R_k}` eventually lie in `Lᵖ(ρ_{R_k} ds dt)` and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition`).

The plumbed sphere is cut at the height `2R_k - 4` of the end `q`, near the far end of the neck.

* **The receiving half.** Below this height the plumbed sphere lies in the receiving pair of pants,
  whose cylindrical weight is comparable to `ρ_{R_k}` with the factor `9`. There `w_{R_k}` is the
  pre-glued pair of pants `TauCeti.Floer.preglueEnd q x u v R_k` with the cylinder `v = u' ∘ φ_∞`.
  Cutting `w_k` and `v` off beyond this height gives maps on all of `S` and on the whole cylinder,
  to which the statement for a cylinder broken off a pair of pants
  (`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`) applies,
  with the constant loop `0` at the far end of the cut-off cylinder.
* **The inserted half.** Above this height, `ψ_{R_k}` reads the plumbed sphere on the part of the
  inserted pair of pants below the height `4` of its output end, where `w_{R_k} ∘ ψ_{R_k} = u'`. The
  plumbing map is affine, so the orthonormal jets and the weights read through it are again
  comparable with the factor `9`
  (`TauCeti.ConformalSobolev.eLpNorm_indicator_orthonormalJet_le_of_homothety`). Cutting
  `w_k ∘ ψ_{R_k}` and `u'` off beyond the height `4` reduces the claim to convergence on a fixed
  pair of pants without breaking
  (`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub`).

The exponential bounds are assumed here. For Floer solutions they are derived in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.ThinNeck`. The target is a normed
space.

## Main results

* `TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition`: the
  orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(ρ_{R_k} ds dt)`, and their norms tend to
  zero.

The parts of the two pairs of pants which lie in the plumbed sphere are described in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of pairs of pants along a common orbit.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)
open scoped ENNReal

namespace TauCeti.Floer

variable {q r : Puncture}

/-! ### Cutting off maps on a pair of pants -/

section Cutoff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `f` cut off in the height of the end `e` by `TauCeti.Floer.truncationCutoffFactor`: it
is `f` up to the height `a - 1` and `0` from the height `a` on. -/
private noncomputable def cutEnd (e : Puncture) (a : ℝ) (f : ℝ × ℝ → V) : ℝ × ℝ → V :=
  fun z ↦ truncationCutoffFactor e (a - 1) z • f z

private theorem cutEnd_def (e : Puncture) (a : ℝ) (f : ℝ × ℝ → V) :
    cutEnd e a f = fun z ↦ truncationCutoffFactor e (a - 1) z • f z :=
  rfl

/-- A map which is `C¹` below the height `a + 2` of an end is `C¹` on the whole pair of pants once
it is cut off at the height `a`. -/
private theorem contDiffOn_cutEnd (e : Puncture) (a : ℝ) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord e z).1) ⁻¹' Iio (a + 2))) :
    ContDiffOn ℝ 1 (cutEnd e a f) thricePuncturedSphereReal :=
  contDiffOn_smul_of_eventuallyEq_zero (isOpen_fst_positiveEndCoord_lt e (a + 2))
    (fun z hz ↦ contDiffAt_truncationCutoffFactor
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) e)) hf fun z hz hzW ↦
    truncationCutoffFactor_eventuallyEq_zero
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) e) (by
        have : a + 2 ≤ (positiveEndCoord e z).1 := not_lt.1 fun h ↦ hzW ⟨hz, h⟩
        linarith)

/-- Below the height `a - 1`, cutting off at the height `a` does not change a map. -/
private theorem cutEnd_eventuallyEq (e : Puncture) {a : ℝ} (f : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord e z).1 < a - 1) :
    cutEnd e a f =ᶠ[𝓝 z] f := by
  filter_upwards [truncationCutoffFactor_eventuallyEq_one
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) e) h] with y hy
  rw [cutEnd, hy, one_smul]

/-- Beyond the height `a + 1` of the end, the map cut off at the height `a` vanishes. -/
private theorem cutEnd_comp_positiveEndChart_eventuallyEq_zero (e : Puncture) {a : ℝ}
    (f : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : a + 1 < ζ.1) :
    cutEnd e a f ∘ positiveEndChart e =ᶠ[𝓝 ζ] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' (h : _ < ζ'.1)
  rw [comp_apply, cutEnd, truncationCutoffFactor_eq_zero_of_le (by
    rw [fst_positiveEndCoord_positiveEndChart]; linarith), zero_smul, Pi.zero_apply]

/-- Along the part of an end below the height `a - 1` of `e`, cutting off at the height `a` of `e`
does not change a map. -/
private theorem cutEnd_comp_positiveEndChart_eventuallyEq (e : Puncture) {a : ℝ} (f : ℝ × ℝ → V)
    {e' : Puncture} {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (h : (positiveEndCoord e (positiveEndChart e' ζ)).1 < a - 1) :
    cutEnd e a f ∘ positiveEndChart e' =ᶠ[𝓝 ζ] f ∘ positiveEndChart e' :=
  (contDiff_positiveEndChart e' 1).continuous.continuousAt.eventually
    (cutEnd_eventuallyEq e f (positiveEndChart_mem_thricePuncturedSphereReal hζ) h)

/-- As the neck lengths tend to infinity, `C¹` maps on the plumbed spheres read through the plumbing
maps are eventually differentiable near each point of the inserted pair of pants. -/
private theorem eventually_differentiableAt_comp_realChart_plumbingMap (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop)
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ∀ᶠ p : ι × (ℝ × ℝ) in l ×ˢ 𝓝 z,
      DifferentiableAt ℝ (w p.1 ∘ realChart (q.plumbingMap (2 * R p.1))) p.2 :=
  ((eventually_contDiffOn_comp_realChart_plumbingMap hq hrq hr hR (.of_forall hw) _).mono
    fun _ hk ↦ hk.differentiableOn one_ne_zero).eventually_prod_nhds_differentiableAt
    (isOpen_fst_positiveEndCoord_lt inf ((positiveEndCoord inf z).1 + 1)) z ⟨hz, lt_add_one _⟩

end Cutoff

/-! ### The orthonormal jets on the two halves of the plumbed sphere -/

section Halves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {l : Filter ι}
  {x : ℝ → V} {u u' : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ} {p : ℝ≥0∞}

/-- The inserted map `u'`, read in the end chart `φ_∞`, cut off at the height `-2`, with the profile
of the cutoff `TauCeti.Floer.truncationCutoffFactor` of `cutEnd`. -/
private noncomputable def cutCylinder (u' : ℝ × ℝ → V) : ℝ × ℝ → V :=
  fun ζ ↦ (1 - smoothTransition (ζ.1 + 3)) • (u' ∘ endChart inf) ζ

private theorem cutCylinder_def (u' : ℝ × ℝ → V) :
    cutCylinder u' = fun ζ ↦ (1 - smoothTransition (ζ.1 + 3)) • (u' ∘ endChart inf) ζ :=
  rfl

private theorem cutCylinder_eventuallyEq (u' : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : ζ.1 < -3) :
    cutCylinder u' =ᶠ[𝓝 ζ] u' ∘ endChart inf := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hζ] with ζ' (h : ζ'.1 < -3)
  rw [cutCylinder, smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_smul]

private theorem cutCylinder_eventuallyEq_zero (u' : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : -1 < ζ.1) :
    cutCylinder u' =ᶠ[𝓝 ζ] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' (h : -1 < ζ'.1)
  rw [cutCylinder, smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul,
    Pi.zero_apply]

private theorem isOpen_fst_lt_zero : IsOpen {ζ : ℝ × ℝ | ζ.1 < 0} :=
  isOpen_lt continuous_fst continuous_const

private theorem isOpen_neg_one_lt_fst : IsOpen {ζ : ℝ × ℝ | -1 < ζ.1} :=
  isOpen_lt continuous_const continuous_fst

private theorem setOf_fst_lt_zero_union : {ζ : ℝ × ℝ | ζ.1 < 0} ∪ {ζ : ℝ × ℝ | -1 < ζ.1} = univ :=
  eq_univ_of_forall fun ζ ↦ (lt_or_ge ζ.1 0).imp id fun h ↦ (by simp only [mem_ofPred_eq]; linarith)

private theorem mapsTo_endChart_inf :
    MapsTo (endChart inf) {ζ : ℝ × ℝ | ζ.1 < 0} thricePuncturedSphereReal :=
  fun ζ (hζ : ζ.1 < 0) ↦ endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hζ.le ζ.2

private theorem contDiff_one_sub_smoothTransition_fst_add_three :
    ContDiff ℝ 1 fun ζ : ℝ × ℝ ↦ 1 - smoothTransition (ζ.1 + 3) :=
  contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_fst.add contDiff_const))

private theorem contDiff_cutCylinder (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal) :
    ContDiff ℝ 1 (cutCylinder u') :=
  contDiffOn_univ.1 <| contDiffOn_smul_of_eqOn_zero
    contDiff_one_sub_smoothTransition_fst_add_three.contDiffOn
    (hu'.comp (contDiff_endChart inf 1).contDiffOn mapsTo_endChart_inf) isOpen_neg_one_lt_fst
    isOpen_fst_lt_zero (fun ζ (h : -1 < ζ.1) ↦ by
      rw [smoothTransition.one_of_one_le (by linarith), sub_self, Pi.zero_apply])
    inter_subset_right (by rw [union_comm, setOf_fst_lt_zero_union])

private theorem periodic_cutCylinder (u' : ℝ × ℝ → V) (s : ℝ) :
    Periodic (fun t ↦ cutCylinder u' (s, t)) 1 := fun t ↦ by
  simp only [cutCylinder, periodic_comp_endChart inf u' s t]

/-- Cutting the maps `w_k` off near the far end of the neck does not change their limit on the
receiving pair of pants. -/
private theorem tendstoLocallyUniformlyOn_cutEnd (hR : Tendsto R l atTop)
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal) :
    TendstoLocallyUniformlyOn (fun k ↦ cutEnd q (2 * R k - 2) (w k)) u l
        thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (cutEnd q (2 * R k - 2) (w k))) (fderiv ℝ u) l
        thricePuncturedSphereReal :=
  hwu.and_fderiv_congr_of_eventually_eq hdwu fun z hz ↦ by
    filter_upwards [(hR.eventually (eventually_gt_atTop
      (((positiveEndCoord q z).1 + 4) / 2))).prod_mk ((isOpen_fst_positiveEndCoord_lt q
        ((positiveEndCoord q z).1 + 1)).mem_nhds ⟨hz, lt_add_one _⟩)] with p hp
    have h₂ : (positiveEndCoord q p.2).1 < (positiveEndCoord q z).1 + 1 := hp.2.2
    exact (cutEnd_eventuallyEq q (w p.1) hp.2.1 (by linarith [hp.1])).eq_of_nhds

/-- The maps `w_k`, cut off near the far end of the neck and translated along the end `q`, converge
to the cut-off inserted cylinder. -/
private theorem tendstoLocallyUniformly_cutEnd_comp_positiveEndChart_add
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) (hR : Tendsto R l atTop)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    TendstoLocallyUniformly (fun k ζ ↦
        (cutEnd q (2 * R k - 2) (w k) ∘ positiveEndChart q) (ζ + (2 * R k, 0))) (cutCylinder u') l ∧
      TendstoLocallyUniformly (fun k ζ ↦
        fderiv ℝ (cutEnd q (2 * R k - 2) (w k) ∘ positiveEndChart q) (ζ + (2 * R k, 0)))
        (fderiv ℝ (cutCylinder u')) l := by
  have hψ (k : ι) : (fun ζ ↦
      (cutEnd q (2 * R k - 2) (w k) ∘ positiveEndChart q) (ζ + (2 * R k, 0))) =
        cutCylinder (w k ∘ realChart (q.plumbingMap (2 * R k))) := by
    funext ζ
    have h : positiveEndChart q (ζ + (2 * R k, 0)) =
        realChart (q.plumbingMap (2 * R k)) (endChart inf ζ) := by
      rw [positiveEndChart_of_endSign_eq_one (endSign_eq_one hq),
        endChart_add_eq_realChart_plumbingMap]
    rw [comp_apply, cutEnd, truncationCutoffFactor_apply, fst_positiveEndCoord_positiveEndChart, h,
      Prod.fst_add, cutCylinder]
    congr 3
    ring
  have hdψ (k : ι) : (fun ζ ↦
      fderiv ℝ (cutEnd q (2 * R k - 2) (w k) ∘ positiveEndChart q) (ζ + (2 * R k, 0))) =
        fderiv ℝ (cutCylinder (w k ∘ realChart (q.plumbingMap (2 * R k)))) := by
    rw [← hψ]
    funext ζ
    exact (fderiv_comp_add_right _).symm
  have hdiff {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :=
    eventually_differentiableAt_comp_realChart_plumbingMap hq hrq hr hR hw hz
  obtain ⟨h₀, h₁⟩ := hwu'.comp_and_fderiv_comp_of_contDiffOn hdwu'
    isOpen_thricePuncturedSphereReal isOpen_fst_lt_zero mapsTo_endChart_inf
    (contDiff_endChart inf 1).contDiffOn (hu'.differentiableOn one_ne_zero) fun z hz ↦ hdiff hz
  have h := h₀.smul_and_fderiv_smul_of_eqOn_zero h₁ isOpen_fst_lt_zero isOpen_neg_one_lt_fst
    contDiff_one_sub_smoothTransition_fst_add_three.contDiffOn
    (fun ζ (hζ : -1 < ζ.1) ↦ by
      rw [smoothTransition.one_of_one_le (by linarith), sub_self, Pi.zero_apply])
    ((hu'.comp (contDiff_endChart inf 1).contDiffOn mapsTo_endChart_inf).differentiableOn
      one_ne_zero) fun ζ hζ ↦
      ((tendsto_fst.prodMk (((contDiff_endChart inf 1).continuous.tendsto ζ).comp
        tendsto_snd)).eventually (hdiff (mapsTo_endChart_inf hζ))).mono fun p hp ↦
          hp.comp p.2 ((contDiff_endChart inf 1).differentiable one_ne_zero _)
  rw [setOf_fst_lt_zero_union, tendstoLocallyUniformlyOn_univ, tendstoLocallyUniformlyOn_univ] at h
  rw [funext hψ, funext hdψ]
  simp only [cutCylinder_def]
  exact h

/-- **The receiving half, compared with the receiving pair of pants.** Below the height `2R - 4` of
the end `q`, the cutoffs are `1` and the weights of the plumbed sphere and of the receiving pair of
pants differ by at most the factor `9`. -/
private theorem eLpNorm_indicator_orthonormalJet_sub_preglueComposition_receiving_le
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) [Fact (1 ≤ p)] {w : ℝ × ℝ → V} {R : ℝ} (hR : 1 ≤ R)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ContDiffOn ℝ 1 (cutEnd q (2 * R - 2) w) thricePuncturedSphereReal)
    (hfc : ContDiffOn ℝ 1 (w - preglueComposition q x u u' R)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) :
    eLpNorm ({z | (positiveEndCoord q z).1 ≤ 2 * R - 4}.indicator
      (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (w - preglueComposition q x u u' R))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) ≤
    ENNReal.ofReal (3 ^ 3) * eLpNorm (orthonormalJet cylindricalWeight
      (cutEnd q (2 * R - 2) w - preglueEnd q x u (cutCylinder u') R)) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hg := hw.sub (contDiffOn_preglueEnd (q := q) hx hxp hu (contDiff_cutCylinder hu')
    (periodic_cutCylinder u') hR)
  have hS {z : ℝ × ℝ} (hz : z ∈ movingEndsDomain
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter]) :=
    ((forall_ne_endCenter_plumbingMap_endCenter_iff hq hrq hr).1 hz).1
  refine ConformalSobolev.eLpNorm_indicator_orthonormalJet_le_of_homothety (b := 1) (d := 0)
    (isOpen_movingEndsDomain _).measurableSet one_ne_zero (by norm_num)
    (measurableSet_le (measurable_positiveEndCoord q).fst measurable_const)
    isWeight_cylindricalWeight.pos (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet (isWeight_movingEndsWeight _) hfc)
  all_goals have hz₂ : (positiveEndCoord q z).1 ≤ 2 * R - 4 := hz.2
  · rw [one_smul, add_zero]
    refine ⟨hS hz.1, ?_⟩
    linarith [movingEndsWeight_plumbingMap_le_mul_cylindricalWeight hq hrq hr (L := 2 * R)
      (hS hz.1) (by linarith), cylindricalWeight_nonneg z]
  · rw [one_smul, add_zero]
    linarith [cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr (2 * R) z,
      cylindricalWeight_nonneg z]
  · simp only [one_smul, add_zero]
    -- Near `z` both cutoffs are `1`.
    refine EventuallyEq.sub (cutEnd_eventuallyEq q w (hS hz.1) (by linarith)).symm ?_
    filter_upwards [(isOpen_fst_positiveEndCoord_lt q (2 * R - 3)).mem_nhds
      ⟨hS hz.1, by simp only [mem_preimage, mem_Iio]; linarith⟩] with z' hz'
    have h' : (positiveEndCoord q z').1 < 2 * R - 3 := hz'.2
    rw [preglueComposition_def]
    exact preglueEnd_apply_eq_of_apply_eq_right (cutCylinder_eventuallyEq u' (by
      rw [Prod.fst_sub]; linarith)).eq_of_nhds.symm
  · rw [one_smul, add_zero]
    exact (hg.differentiableOn one_ne_zero).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hS hz.1))

/-- **The receiving half.** The orthonormal jets of `w_k - w_{R_k}` below the height `2R_k - 4` of
the end `q` tend to zero in `Lᵖ`: there `w_k` and `w_{R_k}` are the restrictions of a map on the
receiving pair of pants and of a pre-glued pair of pants, obtained by cutting off `w_k` and `u'`. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueComposition_receiving
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {y : Puncture → ℝ → V} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueComposition q x u u' (R k))
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ e ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u' ∘ endChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (κ * s))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwy : ∀ e ≠ q, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({z | (positiveEndCoord q z).1 ≤ 2 * R k - 4}.indicator
      (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (w k - preglueComposition q x u u' (R k)))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0) := by
  -- Cut `w_k` off near the end of the neck, and the inserted cylinder at the corresponding heights.
  have hW (k : ι) : ContDiffOn ℝ 1 (cutEnd q (2 * R k - 2) (w k)) thricePuncturedSphereReal :=
    contDiffOn_cutEnd q (2 * R k - 2)
      (contDiffOn_fst_positiveEndCoord_lt_of_movingEndsDomain_plumbingMap hq hrq hr (hw k)
        (by linarith))
  obtain ⟨hWu, hdWu⟩ := tendstoLocallyUniformlyOn_cutEnd hR hwu hdwu
  obtain ⟨hWv, hdWv⟩ :=
    tendstoLocallyUniformly_cutEnd_comp_positiveEndChart_add hq hrq hr hR hu' hw hwu' hdwu'
  have key := (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd (q := q) (x := x)
    (xp := 0) (C := C) (κ := κ) (T₁ := max T₁ 4) (p := p) hp hκ hR hx hxp hu
    (contDiff_cutCylinder hu') (periodic_cutCylinder u') hW hWu hdWu hWv hdWv hux huy ?_ ?_ ?_ ?_
    ?_).2
  · have key' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 ^ 3)) key
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at key'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key'
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hfc, hR.eventually (eventually_ge_atTop 1)] with k hk hRk
    exact eLpNorm_indicator_orthonormalJet_sub_preglueComposition_receiving_le hq hrq hr hRk hx hxp
      hu hu' (hW k) hk
  · filter_upwards [hu'x, eventually_lt_atBot (-3)] with s hs hs₃ t ht
    rw [(cutCylinder_eventuallyEq u' (ζ := (s, t)) hs₃).norm_sub_add_norm_fderiv_sub_eq]
    exact hs t ht
  · filter_upwards [eventually_gt_atTop (-1)] with s hs t _
    rw [EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm
      (cutCylinder_eventuallyEq_zero u' (ζ := (s, t)) hs)]
    simp only [Pi.zero_apply, norm_zero, deriv_zero, smulRight_zero, add_zero]
    positivity
  · filter_upwards [hwx] with k hk s hs t ht
    have hs' := abs_le.1 hs
    have h₁ := le_max_left T₁ 4
    have h₂ := le_max_right T₁ 4
    rw [EventuallyEq.norm_sub_add_norm_fderiv_sub_eq
      (cutEnd_comp_positiveEndChart_eventuallyEq q (w k) (ζ := (s, t)) (show 0 < s by linarith)
        (by rw [fst_positiveEndCoord_positiveEndChart]; simp only; linarith))]
    exact hk s (by linarith) t ht
  · refine .of_forall fun k s hs t _ ↦ ?_
    rw [EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm
      (cutEnd_comp_positiveEndChart_eventuallyEq_zero q (w k) (ζ := (s, t))
        (by simp only; linarith [le_max_right T₁ 4]))]
    simp only [Pi.zero_apply, norm_zero, deriv_zero, smulRight_zero, add_zero]
    positivity
  · intro e he
    filter_upwards [hwy e he, hR.eventually (eventually_gt_atTop 2)] with k hk hRk s hs t ht
    have h₂ := le_max_right T₁ 4
    have hs₀ : 0 < s := by linarith
    rw [EventuallyEq.norm_sub_add_norm_fderiv_sub_eq
      (cutEnd_comp_positiveEndChart_eventuallyEq q (w k) (ζ := (s, t)) hs₀
        ((positiveEndChart_mem_and_fst_positiveEndCoord_nonpos he hs₀).2.trans_lt (by linarith)))]
    exact hk s ((le_max_left _ _).trans hs) t ht

/-- Above the height `2R - 4` of the end `q`, the difference `w - w_R` is, read through the plumbing
map, the difference of the maps on the inserted pair of pants, cut off or not. -/
private theorem sub_preglueComposition_eventuallyEq_inserted (hq : q ≠ inf) {w : ℝ × ℝ → V} {R : ℝ}
    (hR : 5 ≤ R) {z : ℝ × ℝ}
    (hS : realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z ∈
      thricePuncturedSphereReal)
    (hh : (positiveEndCoord inf
      (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z)).1 < 4) :
    w - preglueComposition q x u u' R =ᶠ[𝓝 z] fun z ↦
      (cutEnd inf 5 (w ∘ realChart (q.plumbingMap (2 * R))) - cutEnd inf 5 u')
        (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z) := by
  set g := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)
  have hgz : realChart (q.plumbingMap (2 * R)) (g z) = z :=
    rightInverse_realChart_plumbingMap q _ z
  have hgc : ContinuousAt g z :=
    (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.continuousAt
  -- Near `z` the cutoff is `1`, and the pre-glued composition is `u' ∘ ψ⁻¹`.
  have hcomp := preglueComposition_eventuallyEq_comp_realChart (x := x) (u := u) (u' := u')
    (w := g z) hq (by linarith : 0 ≤ R) (mem_thricePuncturedSphereReal_iff.1 hS).1 (by
      rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at hh
      linarith)
  rw [hgz] at hcomp
  filter_upwards [hcomp, hgc.eventually ((cutEnd_eventuallyEq inf (a := 5) u' hS
    (by linarith)).and (cutEnd_eventuallyEq inf (a := 5)
      (w ∘ realChart (q.plumbingMap (2 * R))) hS (by linarith)))] with z' h₁ h₂
  have hgz' : realChart (q.plumbingMap (2 * R)) (g z') = z' :=
    rightInverse_realChart_plumbingMap q _ z'
  rw [Pi.sub_apply, Pi.sub_apply, h₁]
  refine congrArg₂ _ ?_ h₂.1.symm
  exact (congrArg (w) hgz').symm.trans h₂.2.symm

/-- **The inserted half, compared with the inserted pair of pants.** Above the height `2R - 4` of
the end `q`, read through the plumbing map, the cutoffs are `1` and the weights of the plumbed
sphere and of the inserted pair of pants differ by at most the factor `9`. -/
private theorem eLpNorm_indicator_orthonormalJet_sub_preglueComposition_inserted_le
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) [Fact (1 ≤ p)] {w : ℝ × ℝ → V} {R : ℝ} (hRk : 5 < R)
    (hg : ContDiffOn ℝ 1 (cutEnd inf 5 (w ∘ realChart (q.plumbingMap (2 * R))) - cutEnd inf 5 u')
      thricePuncturedSphereReal)
    (hfc : ContDiffOn ℝ 1 (w - preglueComposition q x u u' R)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) :
    eLpNorm ({z | (positiveEndCoord q z).1 ≤ 2 * R - 4}ᶜ.indicator
      (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (w - preglueComposition q x u u' R))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter])) ≤
    ENNReal.ofReal (3 ^ 3) * eLpNorm (orthonormalJet cylindricalWeight
      (cutEnd inf 5 (w ∘ realChart (q.plumbingMap (2 * R))) - cutEnd inf 5 u')) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hf : 0 < ‖q.plumbingFactor (2 * R)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (q.plumbingFactor_ne_zero _)) 2
  have hb : (q.plumbingFactor (2 * R)).re⁻¹ ^ 2 = (‖q.plumbingFactor (2 * R)‖ ^ 2)⁻¹ := by
    rw [← abs_re_plumbingFactor, sq_abs, inv_pow]
  refine ConformalSobolev.eLpNorm_indicator_orthonormalJet_le_of_homothety
    (b := (q.plumbingFactor (2 * R)).re⁻¹)
    (d := -((q.plumbingFactor (2 * R)).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
    (isOpen_movingEndsDomain _).measurableSet (inv_ne_zero (q.re_plumbingFactor_ne_zero _))
    (by norm_num)
    (measurableSet_le (measurable_positiveEndCoord q).fst measurable_const).compl
    isWeight_cylindricalWeight.pos (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_)
    (ConformalSobolev.aestronglyMeasurable_orthonormalJet (isWeight_movingEndsWeight _) hfc)
  all_goals
    have hz₂ : 2 * R - 4 < (positiveEndCoord q z).1 := not_le.1 hz.2
    have hc := mem_movingEndsDomain.1 hz.1
    have hq₀ : Complex.equivRealProdCLM.symm z ≠ q.endCenter := by simpa using hc 0
    have hS := (realChart_sub_endCenter_div_mem_thricePuncturedSphereReal_iff q (2 * R) z).2
      ⟨hq₀, by simpa using hc 1⟩
    have hh := fst_positiveEndCoord_inf_realChart_sub_endCenter_div_plumbingFactor hq
      (L := 2 * R) hq₀
  · rw [inv_re_plumbingFactor_smul_add]
    refine ⟨hS, ?_⟩
    have h := movingEndsWeight_le_mul_cylindricalWeight_realChart_sub_endCenter_div hq hrq hr
      (2 * R) hq₀ (by linarith)
    rw [hb]
    linarith [mul_nonneg (inv_nonneg.2 hf.le) (cylindricalWeight_nonneg
      (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor (2 * R)) z))]
  · rw [inv_re_plumbingFactor_smul_add, hb, ← div_eq_inv_mul, div_le_iff₀ hf]
    have h := cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight q (2 * R) r z
    have h₀ := mul_nonneg hf.le (movingEndsWeight_nonneg
      ![q.endCenter, q.plumbingMap (2 * R) 1, r.endCenter] z)
    linarith
  · simp only [inv_re_plumbingFactor_smul_add]
    exact sub_preglueComposition_eventuallyEq_inserted hq hRk.le hS (by linarith)
  · rw [inv_re_plumbingFactor_smul_add]
    exact (hg.differentiableOn one_ne_zero).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hS)

/-- The maps `w_k ∘ ψ_k`, cut off at the height `5` of the end at `∞`, converge to `u'` cut off
there. As `w_k ∘ ψ_k` is only regular below the height `2R_k`, the finitely many `w_k` with a short
neck are replaced by `u'`. -/
private theorem exists_cutEnd_inserted (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    (hR : Tendsto R l atTop) (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal) :
    ∃ W : ι → ℝ × ℝ → V, (∀ k, ContDiffOn ℝ 1 (W k) thricePuncturedSphereReal) ∧
      (∀ k, ∃ f, W k = cutEnd inf 5 f) ∧
      (∀ᶠ k in l, W k = cutEnd inf 5 (w k ∘ realChart (q.plumbingMap (2 * R k)))) ∧
      TendstoLocallyUniformlyOn W (cutEnd inf 5 u') l thricePuncturedSphereReal ∧
      TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (W k)) (fderiv ℝ (cutEnd inf 5 u')) l
        thricePuncturedSphereReal := by
  classical
  -- Cut `u'` and the maps `w_k ∘ ψ_k` off at the height `5` of the end at `∞`.
  set W : ι → ℝ × ℝ → V := fun k ↦
    cutEnd inf 5 (if 7 ≤ 2 * R k then w k ∘ realChart (q.plumbingMap (2 * R k)) else u') with hWdef
  have hU' : ContDiffOn ℝ 1 (cutEnd inf 5 u') thricePuncturedSphereReal :=
    contDiffOn_cutEnd inf 5 (hu'.mono inter_subset_left)
  have hW (k : ι) : ContDiffOn ℝ 1 (W k) thricePuncturedSphereReal := by
    by_cases hk : 7 ≤ 2 * R k
    · simp only [hWdef, ite_eq_left hk]
      exact contDiffOn_cutEnd inf 5
        (contDiffOn_comp_realChart_plumbingMap hq hrq hr (hw k) (by linarith))
    · simpa only [hWdef, ite_eq_right hk] using hU'
  have hWev : ∀ᶠ k in l, W k = cutEnd inf 5 (w k ∘ realChart (q.plumbingMap (2 * R k))) :=
    (hR.eventually (eventually_ge_atTop (7 / 2))).mono fun k hk ↦ by
      simp only [hWdef, ite_eq_left (show 7 ≤ 2 * R k by linarith)]
  refine ⟨W, hW, fun k ↦ ⟨_, rfl⟩, hWev, ?_⟩
  obtain ⟨hWu, hdWu⟩ := hwu'.smul_and_fderiv_smul_of_eqOn_zero
    (c := truncationCutoffFactor inf (5 - 1))
    (U' := thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Ioi 6) hdwu'
    isOpen_thricePuncturedSphereReal (isOpen_lt_fst_positiveEndCoord inf 6)
    (fun z hz ↦ (contDiffAt_truncationCutoffFactor
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf)).contDiffWithinAt)
    (fun z hz ↦ truncationCutoffFactor_eq_zero_of_le (by
      linarith [show 6 < (positiveEndCoord inf z).1 from hz.2]))
    (hu'.differentiableOn one_ne_zero) fun z hz ↦
      eventually_differentiableAt_comp_realChart_plumbingMap hq hrq hr hR hw hz
  rw [union_eq_left.2 inter_subset_left] at hWu hdWu
  -- These are the maps cut off at the height `5`.
  replace hWu : TendstoLocallyUniformlyOn
      (fun k ↦ cutEnd inf 5 (w k ∘ realChart (q.plumbingMap (2 * R k)))) (cutEnd inf 5 u') l
      thricePuncturedSphereReal := by
    simpa only [cutEnd_def] using hWu
  replace hdWu : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (cutEnd inf 5 (w k ∘ realChart (q.plumbingMap (2 * R k)))))
      (fderiv ℝ (cutEnd inf 5 u')) l thricePuncturedSphereReal := by
    simpa only [cutEnd_def] using hdWu
  exact ⟨hWu.congr_inseparable (hWev.mono fun k hk z _ ↦ .of_eq (by rw [hk])),
    hdWu.congr_inseparable (hWev.mono fun k hk z _ ↦ .of_eq (by rw [hk]))⟩

/-- **The inserted half.** The orthonormal jets of `w_k - w_{R_k}` above the height `2R_k - 4` of
the end `q` tend to zero in `Lᵖ`: there `w_k` and `w_{R_k}`, read through the plumbing maps, are the
restrictions of maps on the inserted pair of pants, obtained by cutting off `w_k` and `u'` near the
end at `∞`, along which nothing breaks any more. -/
private theorem tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueComposition_inserted
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {y : Puncture → ℝ → V} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hR : Tendsto R l atTop)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueComposition q x u u' (R k))
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal)
    (hu'y : ∀ e ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u' ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hwy : ∀ e ≠ inf, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤ C * exp (-(κ * s))) :
    Tendsto (fun k ↦ eLpNorm ({z | (positiveEndCoord q z).1 ≤ 2 * R k - 4}ᶜ.indicator
      (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (w k - preglueComposition q x u u' (R k)))) p
      (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
        (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0) := by
  have hU' : ContDiffOn ℝ 1 (cutEnd inf 5 u') thricePuncturedSphereReal :=
    contDiffOn_cutEnd inf 5 (hu'.mono inter_subset_left)
  obtain ⟨W, hW, hWc, hWev, hWu, hdWu⟩ :=
    exists_cutEnd_inserted hq hrq hr hR hu' hw hwu' hdwu'
  -- The cutoff does not affect the ends other than the one at `∞`.
  have hother (f : ℝ × ℝ → V) {e : Puncture} (he : e ≠ inf) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
      cutEnd inf 5 f ∘ positiveEndChart e =ᶠ[𝓝 ζ] f ∘ positiveEndChart e :=
    cutEnd_comp_positiveEndChart_eventuallyEq inf f hζ
      ((positiveEndChart_mem_and_fst_positiveEndCoord_nonpos he hζ).2.trans_lt (by norm_num))
  have key := (eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub (l := l)
    (y := Function.update y inf 0) (u := cutEnd inf 5 u') (w := W) (C := C) (κ := κ)
    (T₁ := max T₁ 7) (p := p) hp hκ hU' hW
    hWu hdWu ?_ ?_).2
  · have key' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 ^ 3)) key
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at key'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key'
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hfc, hWev, hR.eventually (eventually_gt_atTop 5)] with k hk hWk hRk
    have hg := (hW k).sub hU'
    rw [hWk] at hg ⊢
    exact eLpNorm_indicator_orthonormalJet_sub_preglueComposition_inserted_le hq hrq hr hRk hg hk
  · intro e
    rcases eq_or_ne e inf with rfl | he
    · filter_upwards [eventually_gt_atTop 6] with s hs t _
      rw [Function.update_self, EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm
        (cutEnd_comp_positiveEndChart_eventuallyEq_zero inf u' (ζ := (s, t))
          (by simp only; linarith))]
      simp only [Pi.zero_apply, norm_zero, deriv_zero, smulRight_zero, add_zero]
      positivity
    · filter_upwards [hu'y e he, eventually_gt_atTop 0] with s hs hs₀ t ht
      rw [EventuallyEq.norm_sub_add_norm_fderiv_sub_eq (hother u' he (ζ := (s, t)) hs₀),
        Function.update_of_ne he]
      exact hs t ht
  · intro e
    rcases eq_or_ne e inf with rfl | he
    · refine .of_forall fun k s hs t _ ↦ ?_
      obtain ⟨f, hf⟩ := hWc k
      rw [Function.update_self, hf, EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm
        (cutEnd_comp_positiveEndChart_eventuallyEq_zero inf _ (ζ := (s, t))
          (by simp only; linarith [le_max_right T₁ 7]))]
      simp only [Pi.zero_apply, norm_zero, deriv_zero, smulRight_zero, add_zero]
      positivity
    · filter_upwards [hWev, hwy e he] with k hWk hk s hs t ht
      have h₂ := le_max_right T₁ 7
      rw [hWk, EventuallyEq.norm_sub_add_norm_fderiv_sub_eq (hother _ he (ζ := (s, t)) (by
        simp only; linarith)), Function.update_of_ne he]
      exact hk s ((le_max_left _ _).trans hs) t ht

/-- **The jets of `w_k - w_{R_k}` tend to zero near two pairs of pants broken at a loop.** Let `u`,
`u'` be `C¹` maps on the pair of pants `S` which converge exponentially in `C¹` along their ends:
`u` to the `C¹` loop `x` of period one along the end `q ≠ ∞` and to `y_e` along every other end `e`,
and `u'` to `x` along the end at `∞`, read in the end chart `φ_∞` as `s → -∞`, and to `y'_e` along
every other end `e`. Let `R_k → ∞` and let `w_k` be `C¹` maps on the plumbed spheres
`ℂ ∖ {c_q, ψ_k(1), c_r}` of neck lengths `2R_k`, with `ψ_k` the plumbing maps, such that `w_k → u`
and `w_k ∘ ψ_k → u'` in `C¹`, locally uniformly on `S`. Suppose that for large `k` the distance of
`w_k`, in values and derivatives, to the stationary cylinders is at most

* `C e^{-κ (R_k - |s - R_k|)}` over `x` on the neck `|s - R_k| ≤ R_k - T₁` of the end `q`;
* `C e^{-κ s}` over `y_e` for `s ≥ T₁` on every end `e ≠ q`;
* `C e^{-κ s}` over `y'_e` for `s ≥ T₁` on every end `e ≠ ∞` of the inserted pair of pants, read
  through `ψ_k`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the pre-glued compositions
`w_{R_k} = preglueComposition q x u u' R_k`, eventually lie in `Lᵖ(ρ_{R_k} ds dt)` for the
cylindrical weights `ρ_{R_k}` of the plumbed spheres, and their `Lᵖ` norms tend to zero. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueComposition
    (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf) {y y' : Puncture → ℝ → V} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hu' : ContDiffOn ℝ 1 u' thricePuncturedSphereReal)
    (hw : ∀ k, ContDiffOn ℝ 1 (w k)
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwu' : TendstoLocallyUniformlyOn (fun k ↦ w k ∘ realChart (q.plumbingMap (2 * R k))) u' l
      thricePuncturedSphereReal)
    (hdwu' : TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (w k ∘ realChart (q.plumbingMap (2 * R k)))) (fderiv ℝ u') l
      thricePuncturedSphereReal)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart q) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (-(κ * s)))
    (huy : ∀ e ≠ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (u ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hu'x : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u' ∘ endChart inf) (s, t) - x t‖ +
      ‖fderiv ℝ (u' ∘ endChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * exp (κ * s))
    (hu'y : ∀ e ≠ inf, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u' ∘ positiveEndChart e) (s, t) - y' e t‖ +
        ‖fderiv ℝ (u' ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y' e) t)‖ ≤
          C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart q) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
          C * exp (-(κ * (R k - |s - R k|))))
    (hwy : ∀ e ≠ q, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ positiveEndChart e) (s, t) - y e t‖ +
        ‖fderiv ℝ (w k ∘ positiveEndChart e) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv (y e) t)‖ ≤
          C * exp (-(κ * s)))
    (hwy' : ∀ e ≠ inf, ∀ᶠ k in l, ∀ s, T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) - y' e t‖ +
        ‖fderiv ℝ ((w k ∘ realChart (q.plumbingMap (2 * R k))) ∘ positiveEndChart e) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv (y' e) t)‖ ≤ C * exp (-(κ * s))) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k))) p
        (areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))) l (𝓝 0) := by
  have hp₁ : 1 ≤ p := Fact.out
  have hC : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hux.exists
    exact nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans
      (hs 0 ⟨le_rfl, zero_le_one⟩)) (exp_pos _)
  -- The differences are eventually `C¹` on the plumbed spheres.
  have hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (w k - preglueComposition q x u u' (R k))
      (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]) :=
    (hR.eventually (eventually_contDiffOn_preglueComposition (n := 1) hq hrq hr hx hxp hu hu')).mono
      fun k hk ↦ (hw k).sub hk
  have h₁ := tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueComposition_receiving hq hrq hr hp
    hκ hC hR hx hxp hu hu' hw hfc hwu hdwu hwu' hdwu' hux huy hu'x hwx hwy
  have h₂ := tendsto_eLpNorm_indicator_orthonormalJet_sub_preglueComposition_inserted (x := x)
    (u := u) hq hrq hr hp hκ hC hR hu' hw hfc hwu' hdwu' hu'y hwy'
  have h := h₁.add h₂
  rw [add_zero] at h
  have htend := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ bot_le) (.of_forall fun k ↦ by
      simpa only [inter_univ] using eLpNorm_le_indicator_add_indicator_compl_inter hp₁
        (μ := areaMeasure (movingEndsDomain ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter]))
        (orthonormalJet (movingEndsWeight ![q.endCenter, q.plumbingMap (2 * R k) 1, r.endCenter])
          (w k - preglueComposition q x u u' (R k)))
        {z | (positiveEndCoord q z).1 ≤ 2 * R k - 4} (U := univ) (.of_forall fun _ ↦ mem_univ _))
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp₁).ne').2
    (hk.trans ENNReal.one_lt_top)

end Halves

end TauCeti.Floer
