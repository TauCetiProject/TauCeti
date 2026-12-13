/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Quantitative metric bounds on transverse cylindrical levels

A lower bound on the height derivative and an upper bound on the horizontal
differential of a defining function control the differential of its level height.
The differential bounds for the cylinder chart then give a Riemannian distance
bound for the embedded level.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P]
  [RiemannianBundle (fun q : P ↦ TangentSpace I q)]

/-- A height satisfying the level equation near a point has slope bounded by the
horizontal differential bound divided by the lower bound on the axial derivative. -/
theorem abs_mvfderiv_levelHeight_le {F : P × ℝ → ℝ} {h : P → ℝ}
    {q : P} {c m L : ℝ} (hm : 0 < m)
    (hF : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) F (q, h q))
    (hh : MDifferentiableAt I 𝓘(ℝ) h q)
    (hlevel : (fun y ↦ F (y, h y)) =ᶠ[𝓝 q] fun _ ↦ c)
    (haxis : m ≤ |deriv (fun t ↦ F (q, t)) (h q)|)
    (v : TangentSpace I q) (hbase : |mvfderiv I (fun y ↦ F (y, h q)) q v| ≤ L * ‖v‖) :
    |mvfderiv I h q v| ≤ (L / m) * ‖v‖ := by
  have hzero := mvfderiv_comp_prodMk_apply (S := F) (f := id) (g := h) hF
    mdifferentiableAt_id hh v
  simp only [id_eq] at hzero
  rw [hlevel.mvfderiv_eq, mvfderiv_const, zero_apply, mfderiv_id,
    ContinuousLinearMap.id_apply] at hzero
  have hv :
      mvfderiv 𝓘(ℝ) (fun t ↦ F (q, t)) (h q) (mfderiv I 𝓘(ℝ) h q v) =
        mvfderiv I h q v * deriv (fun t ↦ F (q, t)) (h q) := by
    -- The scalar tangent vector is its value times the unit vector.
    rw [mvfderiv_eq_fderiv_apply]
    have hs : (mfderiv I 𝓘(ℝ) h q v : ℝ) = mvfderiv I h q v • (1 : ℝ) := by
      rw [smul_eq_mul, mul_one, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]
    rw [hs, map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv]
  rw [hv] at hzero
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).2
  calc
    |mvfderiv I h q v| * m ≤ |mvfderiv I h q v| * |deriv (fun t ↦ F (q, t)) (h q)| :=
      mul_le_mul_of_nonneg_left haxis (abs_nonneg _)
    _ = |mvfderiv I (fun y ↦ F (y, h q)) q v| := by
      have hrel : mvfderiv I h q v * deriv (fun t ↦ F (q, t)) (h q) =
          -mvfderiv I (fun y ↦ F (y, h q)) q v := by linarith only [hzero]
      rw [← abs_mul, hrel, abs_neg]
    _ ≤ L * ‖v‖ := hbase

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M]
  [RiemannianBundle (fun y : M ↦ TangentSpace J y)]

/-- The differential of a cylindrical graph is controlled by the horizontal and axial
distortions of the coordinate map and the slope of the graph. -/
theorem norm_mfderiv_cylindricalGraph_le {Φ : P × ℝ → M} {h : P → ℝ} {q : P}
    (hΦ : MDifferentiableAt (I.prod 𝓘(ℝ)) J Φ (q, h q))
    (hh : MDifferentiableAt I 𝓘(ℝ) h q) {A B K : ℝ}
    (v : TangentSpace I q)
    (hhor : ‖mfderiv (I.prod 𝓘(ℝ)) J Φ (q, h q) (v, 0)‖ ≤ A * ‖v‖)
    (haxis : ‖mfderiv (I.prod 𝓘(ℝ)) J Φ (q, h q) (0, 1)‖ ≤ B)
    (hhbound : |mvfderiv I h q v| ≤ K * ‖v‖) :
    ‖mfderiv I J (fun y ↦ Φ (y, h y)) q v‖ ≤ (A + B * K) * ‖v‖ := by
  let D : (E × ℝ) →L[ℝ] TangentSpace J (Φ (q, h q)) :=
    mfderiv (I.prod 𝓘(ℝ)) J Φ (q, h q)
  let k := mvfderiv I h q v
  have hgraph :
      ‖mfderiv I J (fun y ↦ Φ (y, h y)) q v‖ = ‖D (v, k)‖ := by
    have hid := mdifferentiableAt_id (I := I) (x := q)
    have hcomp := mfderiv_comp_apply q hΦ (hid.prodMk hh) v
    rw [hid.mfderiv_prodMk_apply hh, mfderiv_id, ContinuousLinearMap.id_apply,
      mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply] at hcomp
    exact congrArg (fun w : TangentSpace J (Φ (q, h q)) ↦ ‖w‖) hcomp
  have hsplit : ((v, k) : E × ℝ) = ((v, 0) : E × ℝ) + k • ((0, 1) : E × ℝ) := by
    apply Prod.ext
    · exact (add_zero (v : E)).symm.trans (congrArg ((v : E) + ·) (smul_zero k).symm)
    · simp
  have hD : D (v, k) = D (v, 0) + k • D (0, 1) := by
    rw [← D.map_smul, ← D.map_add, ← hsplit]
  rw [hgraph, hD]
  calc
    _ ≤ ‖D (v, 0)‖ + ‖k • D (0, 1)‖ := norm_add_le _ _
    _ ≤ A * ‖v‖ + (K * ‖v‖) * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hhor (mul_le_mul hhbound haxis (norm_nonneg _)
        ((abs_nonneg _).trans hhbound))
    _ = _ := by ring

section Embedding

variable {n : ℕ∞ω}

/-- The horizontal and axial coordinate bounds and the horizontal differential
of a defining function at the graph points bound ambient distances along a
cylindrical level graph. The defining function is differentiable and the coordinate
map is smooth at each graph point. -/
theorem riemannianEDist_cylindricalGraph_le_mul
    (Φ : P × ℝ → M) {F : P × ℝ → ℝ} {h : P → ℝ}
    {m c : ℝ} {A B L C : ℝ≥0} (hn : 1 ≤ n) (hm : 0 < m)
    (hΦ : ∀ q, ContMDiffAt (I.prod 𝓘(ℝ)) J n Φ (q, h q))
    (hF : ∀ q, MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) F (q, h q))
    (hh : ContMDiff I 𝓘(ℝ) n h)
    (hlevel : ∀ q, F (q, h q) = c)
    (hderiv : ∀ q, m ≤ |deriv (fun s ↦ F (q, s)) (h q)|)
    (hhor : ∀ q (v : TangentSpace I q),
      ‖mfderiv (I.prod 𝓘(ℝ)) J Φ (q, h q) (v, 0)‖ ≤ A * ‖v‖)
    (haxis : ∀ q, ‖mfderiv (I.prod 𝓘(ℝ)) J Φ (q, h q) (0, 1)‖ ≤ B)
    (hbase : ∀ q (v : TangentSpace I q),
      |mvfderiv I (fun y ↦ F (y, h q)) q v| ≤ L * ‖v‖)
    (hC : (A : ℝ) + B * ((L : ℝ) / m) ≤ C) (hC₀ : C ≠ 0) :
    ∀ q r : P, Manifold.riemannianEDist J (Φ (q, h q)) (Φ (r, h r)) ≤
      C * Manifold.riemannianEDist I q r := by
  have hpair : ContMDiff I (I.prod 𝓘(ℝ)) n (fun q ↦ (q, h q)) :=
    contMDiff_id.prodMk hh
  have hgraph : ContMDiff I J n (fun q ↦ Φ (q, h q)) :=
    fun q ↦ (hΦ q).comp q (hpair q)
  have hn₀ : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  apply TauCeti.Manifold.riemannianEDist_le_mul (hgraph.of_le hn) hC₀
  intro q v
  have hhd := (hh q).mdifferentiableAt hn₀
  have hb := TauCeti.Manifold.abs_mvfderiv_levelHeight_le hm
    (hF q) hhd (Filter.Eventually.of_forall hlevel)
    (hderiv q) v (hbase q v)
  exact (TauCeti.Manifold.norm_mfderiv_cylindricalGraph_le
    ((hΦ q).mdifferentiableAt hn₀) hhd v
    (hhor q v) (haxis q) hb).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg v))

end Embedding

end TauCeti.Manifold
