/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.GeodesicCollar
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Stability of filling area under geodesic collars

For a uniform normal radius on an open neighborhood of the limiting boundary and a common
Lipschitz bound for the two oriented collars, their area tends to zero as the boundary maps
converge uniformly. Finite area for the limiting boundary then gives convergent real filling
areas. The estimate uses the prescribed sphere parametrizations of the disks.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 19.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E F H M : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] [FiniteDimensional ℝ F]
  [Fact (Module.finrank ℝ F = n + 1)] [MeasurableSpace F] [BorelSpace F]

/-- A forward geodesic collar carries finite filling area from `u` to `v`. The increase
in real filling area is bounded by twice the boundary gap times the `n`th power of the
collar Lipschitz constant and the volume of the annulus. -/
theorem fillingArea_ne_top_and_toReal_le_add_of_geodesicCollar
    {r : ℝ}
    {u v : sphere (0 : F) 1 → M} (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    {W : Set M} (hWo : IsOpen W) (hnormal : ∀ q ∈ W, IsNormalDomain I M q (ball 0 r))
    (huW : ∀ p, u p ∈ W)
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {d L : ℝ≥0} (hd : ∀ p, edist (u p) (v p) ≤ (d : ℝ≥0∞))
    (hL : LipschitzOnWith L (geodesicCollar I r u v)
      {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hfinite : fillingArea I u ≠ ⊤) :
    fillingArea I v ≠ ⊤ ∧
      (fillingArea I v).toReal ≤ (fillingArea I u).toReal +
        2 * (d : ℝ) * (L : ℝ) ^ n * (volume {x : F | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).toReal := by
  let A : Set F := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hcompact : IsCompact A := by
    simpa only [A, sub_zero] using isCompact_setOf_le_norm_sub_le (0 : F) (1 / 2) 1
  have hvol : volume A ≠ ⊤ := hcompact.measure_lt_top.ne
  have hC : (2 * (d : ℝ≥0∞)) * (L : ℝ≥0∞) ^ n * volume A ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hvol
  have hle :=
    (fillingArea_le_add_parametricAreaOn_geodesicCollar (fun p ↦ hnormal _ (huW p)) hclose hL).trans
      (add_le_add_right (parametricAreaOn_geodesicCollar_le hu hv hWo hnormal huW hclose hd hL) _)
  have htop := ENNReal.add_ne_top.mpr ⟨hfinite, hC⟩
  refine ⟨(hle.trans_lt (lt_top_iff_ne_top.mpr htop)).ne, ?_⟩
  have hreal := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_add hfinite hC] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.coe_toReal, A]
    using hreal

/-- In parameter dimension at least two, a short geodesic collar between nearby `C¹`
sphere maps preserves finiteness of filling area. -/
theorem fillingArea_ne_top_of_edist_lt
    (hn : 1 ≤ n) {r : ℝ} {u v : sphere (0 : F) 1 → M}
    (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    {W : Set M} (hWo : IsOpen W) (hnormal : ∀ q ∈ W, IsNormalDomain I M q (ball 0 r))
    (huW : ∀ p, u p ∈ W)
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    (hfinite : fillingArea I u ≠ ⊤) : fillingArea I v ≠ ⊤ := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_geodesicCollar hn hu hv hWo hnormal huW hclose
  exact (fillingArea_ne_top_and_toReal_le_add_of_geodesicCollar hu hv hWo hnormal huW hclose
    (d := r.toNNReal) (fun p ↦ (hclose p).le.trans_eq (ENNReal.ofNNReal_toNNReal r).symm)
    hL hfinite).1

/-- For nearby `C¹` sphere maps with a common normal radius and finite filling area for `u`,
a common Lipschitz bound for both oriented collars controls the difference of real filling areas. -/
theorem abs_sub_toReal_fillingArea_le_of_geodesicCollar
    {r : ℝ}
    {u v : sphere (0 : F) 1 → M} (hu : ContMDiff (𝓡 n) I 1 u) (hv : ContMDiff (𝓡 n) I 1 v)
    {W : Set M} (hWo : IsOpen W) (hnormal : ∀ q ∈ W, IsNormalDomain I M q (ball 0 r))
    (huW : ∀ p, u p ∈ W) (hvW : ∀ p, v p ∈ W)
    (hclose : ∀ p, edist (u p) (v p) < ENNReal.ofReal r)
    {d L : ℝ≥0} (hd : ∀ p, edist (u p) (v p) ≤ (d : ℝ≥0∞))
    (hLuv : LipschitzOnWith L (geodesicCollar I r u v)
      {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hLvu : LipschitzOnWith L (geodesicCollar I r v u)
      {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (hufinite : fillingArea I u ≠ ⊤) :
    |(fillingArea I v).toReal - (fillingArea I u).toReal| ≤
      2 * (d : ℝ) * (L : ℝ) ^ n * (volume {x : F | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).toReal := by
  obtain ⟨hvfinite, huv⟩ :=
    fillingArea_ne_top_and_toReal_le_add_of_geodesicCollar hu hv hWo hnormal huW hclose hd hLuv
      hufinite
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr huv, sub_le_iff_le_add'.mpr ?_⟩
  exact (fillingArea_ne_top_and_toReal_le_add_of_geodesicCollar hv hu hWo hnormal hvW
    (fun p ↦ (edist_comm (v p) (u p)).symm ▸ hclose p)
    (fun p ↦ (edist_comm (v p) (u p)).symm ▸ hd p) hLvu hvfinite).2

/-- If the limiting sphere map has finite filling area, real filling areas converge for a
uniform normal radius, uniformly vanishing boundary gaps, and a common Lipschitz bound on the
short collars in both directions. -/
theorem tendsto_toReal_fillingArea_of_geodesicCollar
    {ι : Type*} {l : Filter ι} {r : ℝ}
    {W : Set M} (hWo : IsOpen W) (hnormal : ∀ q ∈ W, IsNormalDomain I M q (ball 0 r))
    {u : sphere (0 : F) 1 → M} {v : ι → sphere (0 : F) 1 → M}
    (hu : ContMDiff (𝓡 n) I 1 u) (huW : ∀ p, u p ∈ W) (hufinite : fillingArea I u ≠ ⊤)
    {d : ι → ℝ≥0} (hd : Tendsto (fun i ↦ (d i : ℝ)) l (𝓝 0)) {L : ℝ≥0}
    (h : ∀ᶠ i in l, ContMDiff (𝓡 n) I 1 (v i) ∧
      (∀ p, edist (u p) (v i p) ≤ (d i : ℝ≥0∞)) ∧
      LipschitzOnWith L (geodesicCollar I r u (v i))
        {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ∧
      LipschitzOnWith L (geodesicCollar I r (v i) u)
        {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) :
    Tendsto (fun i ↦ (fillingArea I (v i)).toReal) l (𝓝 (fillingArea I u).toReal) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : F))).mpr zero_le_one
  let x : sphere (0 : F) 1 := ⟨p, hp⟩
  have hr : 0 < r := Metric.pos_of_mem_ball (hnormal (u x) (huW x)).zero_mem
  have hcompact := isCompact_range hu.continuous
  have hKW : range u ⊆ W := range_subset_iff.mpr huW
  obtain ⟨ε, hε, hWε⟩ := hcompact.exists_thickening_subset_open hWo hKW
  let A : Set F := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hbound : Tendsto (fun i ↦ 2 * (d i : ℝ) * (L : ℝ) ^ n * (volume A).toReal) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds.mul hd).mul
      (tendsto_const_nhds (x := (L : ℝ) ^ n))).mul (tendsto_const_nhds (x := (volume A).toReal))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hbound
  filter_upwards [h, hd.eventually (gt_mem_nhds hr), hd.eventually (gt_mem_nhds hε)]
    with i hi hri hεi
  obtain ⟨hv, hdi, hLuv, hLvu⟩ := hi
  have hc (p : sphere (0 : F) 1) : edist (u p) (v i p) < ENNReal.ofReal r :=
    (hdi p).trans_lt (by
      simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hr).mpr hri)
  have hvW (p : sphere (0 : F) 1) : v i p ∈ W := by
    apply hWε
    refine (mem_thickening_iff_exists_edist_lt _ _).2 ⟨u p, mem_range_self p, ?_⟩
    rw [edist_comm]
    exact (hdi p).trans_lt (by
      simpa only [ENNReal.ofReal_coe_nnreal] using (ENNReal.ofReal_lt_ofReal_iff hε).mpr hεi)
  rw [Real.dist_eq]
  exact abs_sub_toReal_fillingArea_le_of_geodesicCollar hu hv hWo hnormal huW hvW hc hdi
    hLuv hLvu hufinite

end TauCeti
