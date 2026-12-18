/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.OrbitChart.Volume
public import TauCeti.Geometry.Lie.Subgroup.LogProduct
import TauCeti.Analysis.Normed.Algebra.BCH.Local

/-!
# Uniform exponential coordinates

A frame for a subgroup consists of a linear map onto its tangent space
and a left inverse. Bounds on both maps give common domains and Lipschitz
constants for multiplication in the exponential charts.
-/

public section

open Set Filter Topology NormedSpace Metric MeasureTheory
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {k : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R]

/-- The exponential in a linear representation. Only values on
tangent vectors to the group are used. -/
noncomputable def linearExp (ρ : G →* Rˣ) (v : R) : G :=
  Function.invFun ρ (TauCeti.expUnit v)

variable {ρ : G →* Rˣ} {H : Subgroup G} {v : R}
  [TopologicalSpace G] (hρ : IsClosedEmbedding ρ)

include hρ in
theorem linearExp_of_eq {g : G} (he : ρ g = TauCeti.expUnit v) : linearExp ρ v = g := by
  rw [linearExp, ← he, Function.leftInverse_invFun hρ.injective g]

include hρ in
theorem linearExp_mem (hH : IsClosed (H : Set G)) (hv : v ∈ linearTangent ρ H) :
    linearExp ρ v ∈ H ∧ ρ (linearExp ρ v) = TauCeti.expUnit v := by
  obtain ⟨g, hg, he⟩ := (mem_linearTangent_iff hρ hH).mp hv 1
  rw [one_smul] at he
  rw [linearExp_of_eq hρ he]
  exact ⟨hg, he⟩

include hρ in
@[simp] theorem linearExp_zero : linearExp ρ 0 = 1 :=
  linearExp_of_eq hρ (by simp)

/-- A frame identifies the tangent space with coordinate space. -/
structure IsTangentFrame (ρ : G →* Rˣ) (H : Subgroup G)
    (B : (Fin k → ℝ) →L[ℝ] R) (P : R →L[ℝ] (Fin k → ℝ)) : Prop where
  closed : IsClosed (H : Set G)
  range_eq : LinearMap.range B.toLinearMap = linearTangent ρ H
  left_inv : Function.LeftInverse P B

namespace IsTangentFrame

variable {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ H B P)

include h

theorem mem (z : Fin k → ℝ) : B z ∈ linearTangent ρ H := by
  rw [← h.range_eq]
  exact ⟨z, rfl⟩

theorem right_inv (hv : v ∈ linearTangent ρ H) : B (P v) = v := by
  rw [← h.range_eq] at hv
  obtain ⟨z, hz⟩ := hv
  change B z = v at hz
  rw [← hz, h.left_inv z]

theorem finrank : Module.finrank ℝ (linearTangent ρ H) = k := by
  rw [← h.range_eq, LinearMap.finrank_range_of_inj h.left_inv.injective,
    Module.finrank_pi, Fintype.card_fin]

include hρ

theorem exp_mem (z : Fin k → ℝ) : linearExp ρ (B z) ∈ H :=
  (linearExp_mem hρ h.closed (h.mem z)).1

theorem map_exp (z : Fin k → ℝ) : ρ (linearExp ρ (B z)) = TauCeti.expUnit (B z) :=
  (linearExp_mem hρ h.closed (h.mem z)).2

theorem continuous_exp : Continuous (fun z ↦ linearExp ρ (B z)) := by
  rw [hρ.isEmbedding.continuous_iff]
  simp only [Function.comp_def, h.map_exp hρ]
  exact TauCeti.continuous_expUnit.comp B.continuous

theorem exp_neg (z : Fin k → ℝ) :
    linearExp ρ (B (-z)) = (linearExp ρ (B z))⁻¹ := by
  apply hρ.injective
  rw [map_inv, h.map_exp hρ, h.map_exp hρ, map_neg, TauCeti.expUnit_neg]

/-- Every exponential chart at the identity contains a neighborhood
in the subgroup. -/
theorem image_mem_nhds_one {r : ℝ} (hr : 0 < r) :
    (fun z ↦ (⟨linearExp ρ (B z), h.exp_mem hρ z⟩ : H)) '' closedBall 0 r ∈ 𝓝 (1 : H) := by
  have ht : Tendsto (fun u : H ↦ (ρ u.val).val) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun u : H ↦ (ρ u.val).val) := by
      exact Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
    simpa using hc.tendsto 1
  have hp : Tendsto (fun u : H ↦ P (log (ρ u.val).val)) (𝓝 1) (𝓝 0) := by
    have hh := (P.continuous.tendsto _).comp ((analyticAt_log_one ℝ R).continuousAt.tendsto.comp ht)
    simpa only [Function.comp_def, log_one, map_zero] using hh
  filter_upwards [eventually_log_mem_linearTangent hρ h.closed, ht.eventually
    (eventually_exp_log R), hp.eventually (closedBall_mem_nhds _ hr)] with u hu he hn
  refine ⟨_, hn, Subtype.ext ?_⟩
  change linearExp ρ (B (P (log (ρ u.val).val))) = u.val
  rw [h.right_inv hu]
  apply linearExp_of_eq hρ
  apply Units.ext
  rw [TauCeti.expUnit_coe]
  exact he.symm

end IsTangentFrame

include hρ in
/-- Small exponentials in a linear representation lie in any prescribed
identity neighborhood. -/
theorem eventually_linearExp_mem {V : Set G} (hv : V ∈ 𝓝 1) :
    ∀ᶠ v : R in 𝓝 0, ∀ g : G, ρ g = TauCeti.expUnit v → g ∈ V := by
  obtain ⟨U, hu, huv⟩ := hρ.isInducing.nhds_eq_comap 1 ▸ hv
  have ht := (TauCeti.continuous_expUnit (R := R)).tendsto 0
  rw [map_one] at hu
  rw [TauCeti.expUnit_zero] at ht
  filter_upwards [ht hu] with v hh
  exact fun g hg ↦ huv (show ρ g ∈ U by rwa [hg])

omit [FiniteDimensional ℝ R] in
private theorem logProduct_projection_estimates
    {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
    {N L : ℝ≥0} {r d : ℝ} (hr : 0 ≤ r) (hb : ‖B‖ ≤ N) (hp : ‖P‖ ≤ N)
    (hL : LipschitzOnWith L (fun p : R × R ↦ log (exp p.1 * exp p.2)) (closedBall 0 r))
    (h0 : log (exp (0 : R) * exp 0) = 0)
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
    simp only [Prod.fst_zero, Prod.snd_zero, h0, sub_zero] at hh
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
  obtain ⟨r, L, hr, hl, he, hL, hprod⟩ := exists_logProduct_bounds R
  obtain ⟨t, ht, ht'⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_linearExp_mem hρ hv)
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
  have h0 := localBCH_value R
  rw [localBCH_def] at h0
  obtain ⟨bound, lip⟩ := logProduct_projection_estimates hr.le hb hp hL h0 hm
  refine ⟨⟨fun z w ↦ P (log (exp (B z) * exp (B w))), hk, hs,
    h.continuous_exp hρ, fun {v} _ ↦ h.exp_neg hρ v, ?_, bound, lip⟩, ?_, ?_⟩
  · intro v w hv hw
    obtain ⟨hf, hmem⟩ := hprod (B v, B w) (mem_closedBall_zero_iff.mp (hm hv hw))
    have hlog : log (exp (B v) * exp (B w)) ∈ linearTangent ρ H :=
      hmem _ (hρ.isClosedMap _ h.closed) (h.mem v) (h.mem w)
    apply hρ.injective
    rw [map_mul, h.map_exp hρ, h.map_exp hρ, h.map_exp hρ, h.right_inv hlog]
    apply Units.ext
    simp only [Units.val_mul, TauCeti.expUnit_coe]
    exact hf
  · intro z hz
    exact ht' (mem_closedBall_zero_iff.mpr
      ((hb' (mem_closedBall_zero_iff.mp hz)).trans (min_le_right ..))) _ (h.map_exp hρ z)
  intro v hv w hw h'
  have hh := congrArg (fun g ↦ log (ρ g).val) h'
  simp only [h.map_exp hρ, TauCeti.expUnit_coe] at hh
  apply h.left_inv.injective
  rwa [he _ ((hb' (mem_closedBall_zero_iff.mp hv)).trans (min_le_left ..)),
    he _ ((hb' (mem_closedBall_zero_iff.mp hw)).trans (min_le_left ..))] at hh

end Subgroup
