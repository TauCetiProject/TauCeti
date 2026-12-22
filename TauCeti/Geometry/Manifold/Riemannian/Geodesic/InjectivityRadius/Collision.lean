/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Injectivity radius bounds from geodesic collisions

Two distinct geodesic segments with common endpoints bound the injectivity radius at either
endpoint by the average of their lengths. For equal lengths this follows from injectivity of the
exponential map below the injectivity radius. For unequal lengths, a point on the longer segment
admits a shortcut along the shorter segment and the remaining tail.

## References

* E. Mäder-Baumdicker and J. Seidel, arXiv:2310.03369v3, Corollary 4.12.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Two radial segments of unequal lengths with the same endpoints bound the injectivity
radius at their basepoint by the average of their lengths. -/
private theorem injectivityRadiusAt_le_ofReal_norm_add_norm_div_two_of_riemannianExp_eq_of_norm_lt
    {p : M}
    {v w : TangentSpace I p} (hv : v ∈ expDomain I M p) (hw : w ∈ expDomain I M p)
    (he : riemannianExp I M p v = riemannianExp I M p w) (hvw : ‖w‖ < ‖v‖) :
    injectivityRadiusAt I M p ≤ ENNReal.ofReal ((‖v‖ + ‖w‖) / 2) := by
  by_contra! h
  have hvpos := (norm_nonneg w).trans_lt hvw
  have havg : 0 ≤ (‖v‖ + ‖w‖) / 2 := by positivity
  obtain ⟨s, -, hr, hrad⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min h ((ENNReal.ofReal_lt_ofReal_iff hvpos).2 (by linarith)))
  have hs : (‖v‖ + ‖w‖) / 2 < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg havg).mp hr
  have hsv : s < ‖v‖ := (ENNReal.ofReal_lt_ofReal_iff hvpos).mp
    (hrad.trans_le (min_le_right _ _))
  have ht : 0 < s / ‖v‖ := div_pos (havg.trans_lt hs) hvpos
  have ht1 : s / ‖v‖ < 1 := (div_lt_one hvpos).2 hsv
  have hvs := mem_expDomain_iff.mp hv
  have hws := mem_expDomain_iff.mp hw
  have hmem := ordConnected_geodesicInterval.out zero_mem_geodesicInterval hvs ⟨ht.le, ht1.le⟩
  have hnorm : ‖(s / ‖v‖) • v‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hvpos.ne']
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hmin := riemannianEDist_riemannianExp_eq_enorm_of_enorm_lt_injectivityRadiusAt
    (v := (s / ‖v‖) • v)
    (by simpa only [← ofReal_norm, hnorm] using hrad.trans_le (min_le_left _ _))
  have hshort : riemannianEDist I p (riemannianExp I M p v) ≤ ‖w‖ₑ := by
    simpa [he, riemannianExp_zero] using
      riemannianEDist_riemannianExp_smul_le zero_le_one zero_mem_geodesicInterval hws
  have htail : riemannianEDist I (riemannianExp I M p v)
      (riemannianExp I M p ((s / ‖v‖) • v)) ≤ ‖v‖ₑ * ENNReal.ofReal (1 - s / ‖v‖) := by
    rw [riemannianEDist_comm]
    simpa only [one_smul] using riemannianEDist_riemannianExp_smul_le ht1.le hmem hvs
  have htriangle := (riemannianEDist_triangle (I := I) (x := p) (y := riemannianExp I M p v)
    (z := riemannianExp I M p ((s / ‖v‖) • v))).trans
    (add_le_add hshort htail)
  have hreal := ENNReal.toReal_mono (by finiteness) htriangle
  rw [hmin, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le)] at hreal
  simp only [toReal_eNorm, hnorm] at hreal
  have htail_length : ‖v‖ * (1 - s / ‖v‖) = ‖v‖ - s := by field_simp
  linarith

/-- A collision between two distinct vectors in the exponential domain bounds the injectivity
radius at their basepoint by the average of their norms. -/
theorem injectivityRadiusAt_le_enorm_add_enorm_div_two_of_riemannianExp_eq
    {p : M} {v w : TangentSpace I p}
    (hv : v ∈ expDomain I M p) (hw : w ∈ expDomain I M p) (hne : v ≠ w)
    (he : riemannianExp I M p v = riemannianExp I M p w) :
    injectivityRadiusAt I M p ≤ (‖v‖ₑ + ‖w‖ₑ) / 2 := by
  have havg : ENNReal.ofReal ((‖v‖ + ‖w‖) / 2) ≤ (‖v‖ₑ + ‖w‖ₑ) / 2 := by
    simpa only [ENNReal.ofReal_add (norm_nonneg v) (norm_nonneg w), ofReal_norm,
      ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_div_le (x := ‖v‖ + ‖w‖) (by norm_num : (0 : ℝ) ≤ 2))
  refine le_trans ?_ havg
  rcases lt_trichotomy ‖w‖ ‖v‖ with hlt | heq | hgt
  · exact injectivityRadiusAt_le_ofReal_norm_add_norm_div_two_of_riemannianExp_eq_of_norm_lt
      hv hw he hlt
  · have havg : (‖v‖ + ‖w‖) / 2 = ‖v‖ := by linarith
    rw [havg]
    simpa only [← ofReal_norm, heq, max_self] using
      injectivityRadiusAt_le_max_of_riemannianExp_eq hne he
  · simpa only [add_comm] using
      injectivityRadiusAt_le_ofReal_norm_add_norm_div_two_of_riemannianExp_eq_of_norm_lt
        hw hv he.symm hgt

/-- Two geodesic segments on `[a, b]` with common endpoints that differ on the interval bound
the injectivity radius at their initial point by the average of their lengths. -/
theorem IsGeodesicCurveOn.injectivityRadiusAt_le_pathELength_add_pathELength_div_two
    {γ η : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hη : IsGeodesicCurveOn I η (Icc a b)) (hab : a < b)
    (hstart : γ a = η a) (hend : γ b = η b) (hne : ¬ EqOn γ η (Icc a b)) :
    injectivityRadiusAt I M (γ a) ≤ (pathELength I γ a b + pathELength I η a b) / 2 := by
  let v := curveVelocityWithin I γ (Icc a b) a
  let u := curveVelocityWithin I η (Icc a b) a
  let w := tangentSpaceCast I (η a) (γ a) u
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hγdom : (b - a) • v ∈ expDomain I M (γ a) :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mp
      (hγ.sub_mem_geodesicInterval_of_isPreconnected isPreconnected_Icc ha hb)
  have hγe : EqOn γ (fun t : ℝ ↦ riemannianExp I M (γ a) ((t - a) • v)) (Icc a b) :=
    fun t ht ↦ by simpa only [riemannianExp_smul] using
      (hγ.maximalGeodesic_sub_eq_of_isPreconnected isPreconnected_Icc ha ht).symm
  have hηdom : (b - a) • w ∈ expDomain I M (γ a) :=
    (TauCeti.apply_eq_of_tangentSpaceCast (fun p x ↦ (b - a) • x ∈ expDomain I M p)
      hstart.symm rfl).mp (mem_geodesicInterval_iff_smul_mem_expDomain.mp
        (hη.sub_mem_geodesicInterval_of_isPreconnected isPreconnected_Icc ha hb))
  have hηe : EqOn η (fun t : ℝ ↦ riemannianExp I M (γ a) ((t - a) • w)) (Icc a b) :=
    (TauCeti.apply_eq_of_tangentSpaceCast
      (fun p x ↦ EqOn η (fun t : ℝ ↦ riemannianExp I M p ((t - a) • x)) (Icc a b))
      hstart.symm rfl).mp (fun t ht ↦ by simpa only [riemannianExp_smul] using
        (hη.maximalGeodesic_sub_eq_of_isPreconnected isPreconnected_Icc ha ht).symm)
  have hw_norm : ‖curveVelocityWithin I η (Icc a b) a‖ₑ = ‖w‖ₑ :=
    TauCeti.apply_eq_of_tangentSpaceCast (fun _ x ↦ ‖x‖ₑ) hstart.symm rfl
  have hne' : (b - a) • v ≠ (b - a) • w := by
    intro heq
    have hvw := smul_right_injective (TangentSpace I (γ a)) (sub_ne_zero.mpr hab.ne') heq
    rw [hvw] at hγe
    exact hne (hγe.trans hηe.symm)
  have norm_duration (x : TangentSpace I (γ a)) :
      ‖(b - a) • x‖ₑ = ‖x‖ₑ * ENNReal.ofReal (b - a) := by
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab.le),
      ENNReal.ofReal_mul (sub_nonneg.mpr hab.le), ofReal_norm, mul_comm]
  simpa [norm_duration, hγ.pathELength_eq isPreconnected_Icc ha hb ha,
    hη.pathELength_eq isPreconnected_Icc ha hb ha, hw_norm] using
    injectivityRadiusAt_le_enorm_add_enorm_div_two_of_riemannianExp_eq hγdom hηdom hne'
      ((hγe hb).symm.trans (hend.trans (hηe hb)))

/-- Two geodesic segments on `[a, b]` with common endpoints that differ on the interval bound
the injectivity radius at their terminal point by the average of their lengths. -/
theorem IsGeodesicCurveOn.injectivityRadiusAt_end_le_pathELength_add_pathELength_div_two
    {γ η : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hη : IsGeodesicCurveOn I η (Icc a b)) (hab : a < b)
    (hstart : γ a = η a) (hend : γ b = η b) (hne : ¬ EqOn γ η (Icc a b)) :
    injectivityRadiusAt I M (γ b) ≤ (pathELength I γ a b + pathELength I η a b) / 2 := by
  have hne' : ¬ EqOn (γ ∘ fun t : ℝ ↦ a + b - t) (η ∘ fun t : ℝ ↦ a + b - t) (Icc a b) := by
    intro he
    apply hne
    intro t ht
    have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using he ht'
  have h := (hγ.comp_add_sub hab).injectivityRadiusAt_le_pathELength_add_pathELength_div_two
    (hη.comp_add_sub hab) hab (by simpa using hend) (by simpa using hstart) hne'
  simpa [hab.le, hγ.mdifferentiableOn, hη.mdifferentiableOn] using h

/-- When distinct radial segments from the same basepoint meet, the injectivity radius at
their common endpoint is bounded by the average of their lengths. -/
theorem injectivityRadiusAt_riemannianExp_le_enorm_add_enorm_div_two_of_riemannianExp_eq {p : M}
    {v w : TangentSpace I p} (hv : v ∈ expDomain I M p) (hw : w ∈ expDomain I M p)
    (hne : v ≠ w) (he : riemannianExp I M p v = riemannianExp I M p w) :
    injectivityRadiusAt I M (riemannianExp I M p v) ≤ (‖v‖ₑ + ‖w‖ₑ) / 2 := by
  have h1v := mem_expDomain_iff.mp hv
  have h1w := mem_expDomain_iff.mp hw
  have hγ := isGeodesicCurveOn_riemannianExp_smul_Icc zero_lt_one zero_mem_geodesicInterval h1v
  have hη := isGeodesicCurveOn_riemannianExp_smul_Icc zero_lt_one zero_mem_geodesicInterval h1w
  have hne' : ¬ EqOn (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (fun t : ℝ ↦ riemannianExp I M p (t • w)) (Icc 0 1) := by
    intro heq
    have hs := uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one)
    exact hne (hs.eq_of_eqOn_riemannianExp_smul heq)
  have h := hγ.injectivityRadiusAt_end_le_pathELength_add_pathELength_div_two
    hη zero_lt_one (by simp [riemannianExp_zero]) (by simpa using he) hne'
  simpa [pathELength_riemannianExp_smul_of_mem_geodesicInterval zero_mem_geodesicInterval h1v,
    pathELength_riemannianExp_smul_of_mem_geodesicInterval zero_mem_geodesicInterval h1w] using h

end TauCeti.Manifold
