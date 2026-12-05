/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.GeodesicAnnulus
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Stability of filling area under geodesic collars

For a uniform normal radius and a common Lipschitz bound for the two oriented collars, their
contribution tends to zero as the boundary maps converge uniformly. The resulting convergence
of real filling areas assumes finite area for the limiting sphere map. This implies finite
area for the approximating maps once the short collars exist. The estimate uses the prescribed
sphere parametrizations of the disks.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 19.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace ContinuousMap

variable {E F H M : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] [FiniteDimensional ℝ F]
  [Fact (Module.finrank ℝ F = n + 1)] [MeasurableSpace F] [BorelSpace F]

private theorem fillingArea_ne_top_and_toReal_le_add_of_geodesicAnnulus
    (hn : 1 ≤ n) {r : ℝ}
    {u v : C(sphere (0 : F) 1, M)} (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {d L : ℝ≥0} (hd : ∀ p, edist (u p) (v p) ≤ (d : ℝ≥0∞)) :
    LipschitzOnWith L (geodesicAnnulus I r u v)
      (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) →
    u.fillingArea I ≠ ⊤ →
    v.fillingArea I ≠ ⊤ ∧
      (v.fillingArea I).toReal ≤ (u.fillingArea I).toReal +
        2 * (d : ℝ) * (L : ℝ) ^ n * (volume (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖})).toReal := by
  intro hL hfinite
  let A : Set F := closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}
  have hcompact : IsCompact A := by
    simpa only [A, closedBall_zero_inter_setOf_le_norm, sub_zero] using
      isCompact_setOf_le_norm_sub_le (0 : F) (1 / 2) 1
  have hvol : volume A ≠ ⊤ := hcompact.measure_lt_top.ne
  have hC : (2 * (d : ℝ≥0∞)) * (L : ℝ≥0∞) ^ n * volume A ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hvol
  have hle :=
    (fillingArea_le_add_parametricAreaOn_geodesicAnnulus hn hu hv hnormal hclose).trans
    (add_le_add_right (parametricAreaOn_geodesicAnnulus_le hu hv hnormal hclose hd hL) _)
  have htop := ENNReal.add_ne_top.mpr ⟨hfinite, hC⟩
  refine ⟨(hle.trans_lt (lt_top_iff_ne_top.mpr htop)).ne, ?_⟩
  have hreal := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add hfinite hC] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.coe_toReal, A]
    using hreal

/-- A short geodesic collar between nearby `C¹` sphere maps preserves finiteness of filling area. -/
theorem fillingArea_ne_top_of_edist_lt
    (hn : 1 ≤ n) {r : ℝ} {u v : C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r) :
    u.fillingArea I ≠ ⊤ → v.fillingArea I ≠ ⊤ := by
  intro hfinite
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_geodesicAnnulus hn hu hv hnormal hclose
  have hr : ENNReal.ofReal r = (r.toNNReal : ℝ≥0∞) := rfl
  exact (fillingArea_ne_top_and_toReal_le_add_of_geodesicAnnulus hn hu hv hnormal hclose
    (d := r.toNNReal) (fun p ↦ hr ▸ (hclose p).le) hL hfinite).1

/-- A common Lipschitz bound for both oriented collars gives a quantitative estimate for the
difference of the real filling areas. -/
theorem abs_sub_toReal_fillingArea_le_of_geodesicAnnulus
    (hn : 1 ≤ n) {r : ℝ}
    {u v : C(sphere (0 : F) 1, M)} (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {d L : ℝ≥0} (hd : ∀ p, edist (u p) (v p) ≤ (d : ℝ≥0∞)) :
    LipschitzOnWith L (geodesicAnnulus I r u v)
      (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) →
    LipschitzOnWith L (geodesicAnnulus I r v u)
      (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) →
    u.fillingArea I ≠ ⊤ →
    |(v.fillingArea I).toReal - (u.fillingArea I).toReal| ≤
      2 * (d : ℝ) * (L : ℝ) ^ n * (volume (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖})).toReal := by
  intro hLuv hLvu hufinite
  obtain ⟨hvfinite, huv⟩ :=
    fillingArea_ne_top_and_toReal_le_add_of_geodesicAnnulus hn hu hv hnormal hclose hd hLuv hufinite
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr huv, sub_le_iff_le_add'.mpr ?_⟩
  exact (fillingArea_ne_top_and_toReal_le_add_of_geodesicAnnulus hn hv hu hnormal
    (fun p ↦ (edist_comm (v p) (u p)).symm ▸ hclose p)
    (fun p ↦ (edist_comm (v p) (u p)).symm ▸ hd p) hLvu hvfinite).2

/-- If the limiting sphere map has finite filling area, real filling areas converge for a
uniform normal radius, uniformly vanishing boundary gaps, and a common Lipschitz bound on the
short collars in both directions. -/
theorem tendsto_toReal_fillingArea_of_geodesicAnnulus
    (hn : 1 ≤ n) {ι : Type*} {l : Filter ι} {r : ℝ} (hr : 0 < r)
    (hnormal : ∀ p : M, IsNormalDomain I M p (ball 0 r))
    {u : C(sphere (0 : F) 1, M)} {v : ι → C(sphere (0 : F) 1, M)}
    (hu : ContMDiff (𝓡 n) I 1 u) :
    ∀ (hufinite : u.fillingArea I ≠ ⊤)
      {d : ι → ℝ≥0} (hd : Tendsto (fun i ↦ (d i : ℝ)) l (𝓝 0)) {L : ℝ≥0},
    (∀ᶠ i in l, ContMDiff (𝓡 n) I 1 (v i) ∧
      (∀ p, edist (u p) (v i p) ≤ (d i : ℝ≥0∞)) ∧
      LipschitzOnWith L (geodesicAnnulus I r u (v i))
        (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}) ∧
      LipschitzOnWith L (geodesicAnnulus I r (v i) u)
        (closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖})) →
    Tendsto (fun i ↦ ((v i).fillingArea I).toReal) l (𝓝 (u.fillingArea I).toReal) := by
  intro hufinite d hd L h
  apply tendsto_iff_dist_tendsto_zero.mpr
  let A : Set F := closedBall (0 : F) 1 ∩ {x | 1 / 2 ≤ ‖x‖}
  have hbound : Tendsto (fun i ↦ 2 * (d i : ℝ) * (L : ℝ) ^ n * (volume A).toReal) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds.mul hd).mul
      (tendsto_const_nhds (x := (L : ℝ) ^ n))).mul (tendsto_const_nhds (x := (volume A).toReal))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hbound
  filter_upwards [h, hd.eventually (gt_mem_nhds hr)] with i hi hri
  obtain ⟨hv, hdi, hLuv, hLvu⟩ := hi
  have hc (p : sphere (0 : F) 1) : edist (u p) (v i p) < ENNReal.ofReal r :=
    (hdi p).trans_lt (by
      simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hr).mpr hri)
  rw [Real.dist_eq]
  exact abs_sub_toReal_fillingArea_le_of_geodesicAnnulus hn hu hv hnormal hc hdi
    hLuv hLvu hufinite

end ContinuousMap
