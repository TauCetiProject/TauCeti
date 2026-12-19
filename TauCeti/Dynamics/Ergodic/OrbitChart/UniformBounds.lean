/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume
import TauCeti.Geometry.Lie.Subgroup.LogProduct
public import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Uniform bounds on exponential charts

Bounds on the frame and its left inverse give a common radius and a common
Lipschitz constant for multiplication in the exponential charts. The
first estimate controls the projection of the logarithm of a product.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3 and §10, pp. 386–387.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory TauCeti
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

open Subgroup

namespace TauCeti

section

variable {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the local logarithm of the product of exponentials is Lipschitz on a ball,
bounded linear changes of coordinates give a norm bound and a Lipschitz bound
for the first coordinate. The common constant is `N * (L * N)`. -/
theorem log_exp_mul_exp_projection_bounds
    {B : E →L[ℝ] R} {P : R →L[ℝ] E}
    {N L : ℝ≥0} {r d : ℝ} (hr : 0 ≤ r) (hb : ‖B‖ ≤ N) (hp : ‖P‖ ≤ N)
    (hL : LipschitzOnWith L (fun p : R × R ↦ log (exp p.1 * exp p.2)) (closedBall 0 r))
    (hm : ∀ {z w}, ‖z‖ ≤ d → ‖w‖ ≤ d → (B z, B w) ∈ closedBall (0 : R × R) r) :
    (∀ {v w}, ‖v‖ ≤ d → ‖w‖ ≤ d →
      ‖P (log (exp (B v) * exp (B w)))‖ ≤ (↑(N * (L * N)) : ℝ) * max ‖v‖ ‖w‖) ∧
    (∀ {w}, ‖w‖ ≤ d →
      LipschitzOnWith (N * (L * N)) (fun v ↦ P (log (exp (B v) * exp (B w))))
        (closedBall 0 d)) := by
  constructor
  · intro v w hv hw
    have hbv : ‖(B v, B w)‖ ≤ N * max ‖v‖ ‖w‖ := by
      rw [Prod.norm_def, mul_max_of_nonneg _ _ N.coe_nonneg]
      exact max_le_max (B.le_of_opNorm_le hb _) (B.le_of_opNorm_le hb _)
    have hh := hL.norm_sub_le (hm hv hw) (mem_closedBall_self hr)
    simp only [Prod.fst_zero, Prod.snd_zero, exp_zero, mul_one, log_one, sub_zero] at hh
    refine (P.le_of_opNorm_le hp _).trans ((mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left hbv L.coe_nonneg)) N.coe_nonneg).trans_eq ?_)
    simp [mul_assoc]
  · intro w hw
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv u hu
    have hh := hL.dist_le_mul _ (hm (mem_closedBall_zero_iff.mp hv) hw)
      _ (hm (mem_closedBall_zero_iff.mp hu) hw)
    simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hh
    rw [dist_eq_norm, ← map_sub]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub] at hh
    refine (P.le_of_opNorm_le hp _).trans ((mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hb _) L.coe_nonneg))
        N.coe_nonneg).trans_eq ?_)
    simp [dist_eq_norm, mul_assoc]

end

variable {k : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [TopologicalSpace G] {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)

include hρ in
/-- For all frames with norms bounded by `N`, there is a common
chart radius and a common expansion bound. The larger charts are
injective and contained in `V`. -/
theorem exists_uniform_chart_bounds {V : Set G} (hv : V ∈ 𝓝 1) {N : ℝ≥0} (hn : 1 ≤ N) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ 1 ≤ K ∧ ∀ {H : Subgroup G}
      {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)},
      IsTangentFrame ρ H B P → ‖B‖ ≤ N → ‖P‖ ≤ N → ∀ s : ℝ, 0 < s → s ≤ r →
      (∃ p, HasChartBounds (fun z ↦ linearExp ρ (B z)) p K s) ∧
      MapsTo (fun z ↦ linearExp ρ (B z)) (closedBall 0 (K * (K * s))) V ∧
      InjOn (fun z ↦ linearExp ρ (B z)) (closedBall 0 (K * (K * s))) := by
  obtain ⟨r, L, hr, hl, he, hL, hprod⟩ := exists_log_exp_mul_exp_bounds R
  obtain ⟨t, ht, ht'⟩ :=
    nhds_basis_closedBall.mem_iff.mp (eventually_forall_mem_of_map_eq_expUnit hρ hv)
  let K := N * (L * N)
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le hn
    (one_le_mul_of_one_le_of_one_le hl hn)
  have kn : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have nn : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have kp : 0 < (K : ℝ) := zero_lt_one.trans_le kn
  have np : 0 < (N : ℝ) := zero_lt_one.trans_le nn
  refine ⟨min r t / N / K / K, K, by positivity, hk, ?_⟩
  intro H B P h hb hp s hs hs'
  have hs'' : (N : ℝ) * (K * (K * s)) ≤ min r t :=
    (le_div_iff₀' np).mp ((le_div_iff₀' kp).mp ((le_div_iff₀' kp).mp hs'))
  have hb' {z : Fin k → ℝ} (hz : ‖z‖ ≤ K * (K * s)) : ‖B z‖ ≤ min r t :=
    (B.le_of_opNorm_le hb z).trans
      ((mul_le_mul_of_nonneg_left hz np.le).trans hs'')
  have hb'' {z : Fin k → ℝ} (hz : ‖z‖ ≤ K * s) : ‖B z‖ ≤ r :=
    (hb' (hz.trans (le_mul_of_one_le_left (by positivity) kn))).trans (min_le_left ..)
  have hm {z w} (hz : ‖z‖ ≤ K * s) (hw : ‖w‖ ≤ K * s) :
      (B z, B w) ∈ closedBall (0 : R × R) r :=
    mem_closedBall_zero_iff.mpr (max_le (hb'' hz) (hb'' hw))
  obtain ⟨bound, lip⟩ := log_exp_mul_exp_projection_bounds hr.le hb hp hL hm
  refine ⟨⟨fun z w ↦ P (log (exp (B z) * exp (B w))),
    le_mul_of_one_le_left hs.le kn, fun {v} _ ↦ h.linearExp_neg hρ v, ?_,
    fun {_ _} hv hw ↦ bound (mem_closedBall_zero_iff.mp hv) (mem_closedBall_zero_iff.mp hw),
    fun {_} hw ↦ lip (mem_closedBall_zero_iff.mp hw)⟩, ?_, ?_⟩
  · intro v w hv hw
    have hpair := hm (mem_closedBall_zero_iff.mp hv) (mem_closedBall_zero_iff.mp hw)
    obtain ⟨hf, hmem⟩ := hprod (B v, B w) (mem_closedBall_zero_iff.mp hpair)
    have hlog : log (exp (B v) * exp (B w)) ∈ linearTangent ρ H :=
      mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
        (hmem _ (hρ.isClosedMap _ h.closed)
          (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem v))
          (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem w)))
    apply hρ.injective
    rw [map_mul, h.map_linearExp hρ, h.map_linearExp hρ, h.map_linearExp hρ, h.right_inv hlog]
    apply Units.ext
    simp only [Units.val_mul, TauCeti.expUnit_coe]
    exact hf
  · intro z hz
    exact ht' (mem_closedBall_zero_iff.mpr
      ((hb' (mem_closedBall_zero_iff.mp hz)).trans (min_le_right ..))) _ (h.map_linearExp hρ z)
  intro v hv w hw h'
  have hh := congrArg (fun g ↦ log (ρ g).val) h'
  simp only [h.map_linearExp hρ, TauCeti.expUnit_coe] at hh
  apply h.left_inv.injective
  rwa [he _ ((hb' (mem_closedBall_zero_iff.mp hv)).trans (min_le_left ..)),
    he _ ((hb' (mem_closedBall_zero_iff.mp hw)).trans (min_le_left ..))] at hh

end TauCeti
