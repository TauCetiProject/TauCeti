/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Surface.CriticalPoints
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Sublevel
import TauCeti.Geometry.RicciFlow.Soliton.Regularity
import TauCeti.Geometry.RicciFlow.Soliton.Surface.PotentialVolume

/-!
# Rigidity of compact gradient shrinking surfaces

For a compact preconnected boundaryless gradient Ricci soliton surface with a `C²`
potential and positive shrinking rate `ρ`, the following results give the compact
rigidity step in the classification of two-dimensional shrinkers.

## Main results

* `exists_const_potential_of_compact_surface_soliton` proves that the soliton potential is constant.
* `scalarCurvature_eq_two_mul_of_compact_surface_soliton` gives scalar curvature `2 * ρ`.
* `hasSectionalCurvatureAt_of_compact_surface_soliton` gives sectional curvature `ρ` at every point.

## Proof sketch

On the regular interval between the two extrema of a nonconstant soliton potential, the
pushforward of the Riemannian area has constant density. The small-sublevel asymptotics
at the minimum of the potential and of its negative determine the same density. This
forces the two Hessian magnitudes to agree, contradicting the strict scalar-curvature
inequality at distinct critical levels.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 9.50.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {f : M → ℝ} {ρ : ℝ}

local notation "∇" => leviCivitaConnection I M

local instance instContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

section SublevelVolume

variable [MeasurableSpace M] [BorelSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem toReal_volume_preimage_Ioo_of_density (hf : Continuous f)
    {a b s t : ℝ} {c : ℝ≥0∞}
    (hmap : ((riemannianVolume I M).map f).restrict (Ioo a b) = c • volume.restrict (Ioo a b))
    (hsub : Ioo s t ⊆ Ioo a b) (hst : s ≤ t) :
    (riemannianVolume I M (f ⁻¹' Ioo s t)).toReal = c.toReal * (t - s) := by
  have he := congrArg (fun μ : Measure ℝ ↦ μ (Ioo s t)) hmap
  simp only [smul_apply, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hsub, Measure.map_apply hf.measurable measurableSet_Ioo, smul_eq_mul] at he
  rw [he, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

private theorem density_eq_at_min (hn : Module.finrank ℝ E = 2)
    (hf : Continuous f) {p q : M} (hfp : ContMDiffAt I 𝓘(ℝ) 2 f p)
    {a : ℝ} (ha : 0 < a) (hpq : f p < f q)
    (hp : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p)
    (hhess : ∀ v : TangentSpace I p, hessian I f p v v = a * ‖v‖ ^ 2) {c : ℝ≥0∞}
    (hmap : ((riemannianVolume I M).map f).restrict (Ioo (f p) (f q)) =
      c • volume.restrict (Ioo (f p) (f q))) :
    c.toReal = 2 * Real.pi / a := by
  have hlim := tendsto_riemannianVolume_preimage_Ioo_div_sub_of_finrank_eq_two
    hn hf hfp hp huniq ha hhess
  have he : (fun t : ℝ ↦ (riemannianVolume I M (f ⁻¹' Ioo (f p) t)).toReal / (t - f p))
      =ᶠ[𝓝[>] f p] fun _ ↦ c.toReal := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpq)] with t ht htq
    have ht' : f p < t := ht
    rw [toReal_volume_preimage_Ioo_of_density hf hmap
      (Ioo_subset_Ioo_right htq.le) ht'.le, mul_div_cancel_right₀ _ (sub_pos.mpr ht').ne']
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim

private theorem density_eq_at_max (hn : Module.finrank ℝ E = 2)
    (hf : Continuous f) {p q : M} (hfq : ContMDiffAt I 𝓘(ℝ) 2 f q)
    {b : ℝ} (hb : 0 < b) (hpq : f p < f q)
    (hq : ∀ x, f x ≤ f q) (huniq : ∀ x, f x = f q → x = q)
    (hhess : ∀ v : TangentSpace I q, hessian I (-f) q v v = b * ‖v‖ ^ 2) {c : ℝ≥0∞}
    (hmap : ((riemannianVolume I M).map f).restrict (Ioo (f p) (f q)) =
      c • volume.restrict (Ioo (f p) (f q))) :
    c.toReal = 2 * Real.pi / b := by
  have hlim := tendsto_riemannianVolume_preimage_Ioo_div_sub_of_finrank_eq_two
    hn hf.neg hfq.neg (fun x ↦ neg_le_neg (hq x))
      (fun x hx ↦ huniq x (neg_inj.mp hx)) hb hhess
  have hpre (t : ℝ) : (-f) ⁻¹' Ioo (-f q) t = f ⁻¹' Ioo (-t) (f q) := by
    ext x
    simp only [mem_preimage, Pi.neg_apply, mem_Ioo, neg_lt_neg_iff, neg_lt]
    exact and_comm
  have he : (fun t : ℝ ↦ (riemannianVolume I M ((-f) ⁻¹' Ioo (-f q) t)).toReal / (t - -f q))
      =ᶠ[𝓝[>] (-f q)] fun _ ↦ c.toReal := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_lt_neg hpq))] with t ht htp
    have ht' : -f q < t := ht
    have htp' : f p ≤ -t := by linarith
    have hqt : -t ≤ f q := by linarith
    rw [hpre, toReal_volume_preimage_Ioo_of_density hf hmap
      (Ioo_subset_Ioo_left htp') hqt, sub_neg_eq_add, sub_neg_eq_add, add_comm (f q),
      mul_div_cancel_right₀ _ (by linarith)]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim

end SublevelVolume

variable [PreconnectedSpace M]

/-- A compact preconnected gradient shrinking surface has constant soliton potential. -/
theorem exists_const_potential_of_compact_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ) : ∃ c, ∀ x, f x = c := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  by_contra hnc
  have hM : Nonempty M := by
    by_contra hempty
    exact hnc ⟨0, fun x ↦ (hempty ⟨x⟩).elim⟩
  have : ConnectedSpace M := { toNonempty := hM }
  obtain ⟨p, q, hp, hq, hpq, hcrit⟩ :=
    exists_criticalPoints_eq_pair_of_nonconstant_surface_soliton hn hρ hf hsol hnc
  have hpcrit := mem_criticalPoints.mp
    (hp.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hqcrit := mem_criticalPoints.mp
    (hq.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hpair (x : M) (hx : x ∈ criticalPoints I f) : x = p ∨ x = q := by
    simpa only [hcrit, mem_insert_iff, mem_singleton_iff] using hx
  have hfs := hsol.contMDiff hf
  have hpR : ∇.scalarCurvature p < 2 * ρ := lt_of_not_ge fun h ↦
    hpq.not_ge (isMaxOn_of_surface_soliton_critical_of_le_scalarCurvature hn hρ hfs hsol
      hpcrit h (mem_univ q))
  have hqR : 2 * ρ < ∇.scalarCurvature q := lt_of_not_ge fun h ↦
    hpq.not_ge (isMinOn_of_surface_soliton_critical_of_scalarCurvature_le hn hρ hfs hsol
      hqcrit h (mem_univ p))
  have hreg (t : ℝ) (ht : t ∈ Ioo (f p) (f q)) : ∃ x, f x = t ∧ mgradient I f x ≠ 0 := by
    obtain ⟨x, hx⟩ := intermediate_value_univ p q hf.continuous ⟨ht.1.le, ht.2.le⟩
    refine ⟨x, hx, fun hz ↦ ?_⟩
    have hm := mem_criticalPoints.mpr (mgradient_eq_zero_iff.mp hz)
    rcases hpair x hm with rfl | rfl
    · exact ht.1.ne hx
    · exact ht.2.ne hx.symm
  obtain ⟨c, _, hmap⟩ := exists_restrict_map_riemannianVolume_eq_smul_volume_of_surface_soliton
    hn hfs hsol hpq (fun _ _ hK ↦ (hK.isClosed.preimage hf.continuous).isCompact) hreg
  have hsol' := satisfiesGradientRicciSolitonEquation_iff.mp hsol
  have ha : 0 < ρ - ∇.scalarCurvature p / 2 := by linarith only [hpR]
  have hb : 0 < ∇.scalarCurvature q / 2 - ρ := by linarith only [hqR]
  have hmin := density_eq_at_min hn hf.continuous (hf p) ha hpq
    (fun x ↦ hp (mem_univ x)) (fun _ hx ↦ hp.eq_of_le_of_two_criticalPoints hpq hpair hx.le)
    (fun v ↦ by
      rw [hessian_eq_of_surface_soliton hn (hsol' p) v v, real_inner_self_eq_norm_sq]) hmap
  have hmax := density_eq_at_max hn hf.continuous (hf q) hb hpq
    (fun x ↦ hq (mem_univ x)) (fun _ hx ↦ hq.eq_of_le_of_two_criticalPoints hpq hpair hx.ge)
    (fun v ↦ by
      rw [I.hessian_neg_of_mdifferentiableAt_mgradient (mdifferentiableAt_mgradient (hf q)),
        hessian_eq_of_surface_soliton hn (hsol' q) v v, real_inner_self_eq_norm_sq]
      ring) hmap
  have he := hmin.symm.trans hmax
  have hstrict := four_mul_lt_scalarCurvature_add_of_surface_soliton_critical
    hn hρ hfs hsol hpcrit hqcrit hpq.ne
  field_simp [ha.ne', hb.ne'] at he
  linarith only [he, hstrict]

/-- The scalar curvature of a compact preconnected gradient shrinking surface is twice its
shrinking rate. -/
theorem scalarCurvature_eq_two_mul_of_compact_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ) (x : M) :
    ∇.scalarCurvature x = 2 * ρ := by
  obtain ⟨c, hc⟩ := exists_const_potential_of_compact_surface_soliton hn hρ hf hsol
  have he : f = fun _ ↦ c := funext hc
  have h := hsol.scalarCurvature_add_laplaceBeltrami x
  rw [he, laplaceBeltrami_const, add_zero, hn] at h
  exact_mod_cast h

/-- A compact preconnected gradient shrinking surface has constant positive sectional
curvature equal to its shrinking rate. -/
theorem hasSectionalCurvatureAt_of_compact_surface_soliton
    (hn : Module.finrank ℝ E = 2) (hρ : 0 < ρ) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f ρ) (x : M) :
    ∇.HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection I) x ρ := by
  have h := ∇.hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I) (x := x) (by rw [TauCeti.finrank_tangentSpace, hn])
  rw [scalarCurvature_eq_two_mul_of_compact_surface_soliton hn hρ hf hsol x,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

end TauCeti.Manifold
