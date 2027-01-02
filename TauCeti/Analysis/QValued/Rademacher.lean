/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.QValued.Differentiability
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.QValued.Splitting
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Rademacher's theorem for multiple-valued maps

A `Q`-valued map `u : E → Sym H Q` between finite-dimensional real normed spaces which is Lipschitz
on a set `B` for Almgren's matching distance `Sym.qDist` is strongly differentiable within `B` at
almost every point of `B` (`TauCeti.ae_isQStronglyDifferentiableWithinAt_of_mem`), and strongly
differentiable at almost every point of `B` when `B` is open
(`TauCeti.ae_isQStronglyDifferentiableAt`). As in Mathlib's `LipschitzOnWith` version of
Rademacher's theorem, the set `B` need not be measurable.

The proof is by induction on `Q`, following De Lellis and Spadaro. Near a point of `B` at which `u`
has two distinct values, `u` splits on `B` into maps with fewer values and no common value, to
which the induction hypothesis applies. On the set `S` of the remaining points `u` is `Q` copies
of a single Lipschitz map, which extends to a Lipschitz map `p` on `E`. For `y ∈ B` the matching
distance of `u y` and `Q` copies of `p y` is at most a constant times the distance from `y` to `S`,
and this distance is `o(‖y - x‖)` as `y → x` for almost every `x ∈ S`. So `Q` copies of the
derivative of `p` at `x` approximate `u` to first order.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Theorem 1.13.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Sym
open scoped NNReal Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A `Q`-valued map, Lipschitz on `B`, is strongly differentiable within `B` at almost every point
of `B` at which its `Q` values coincide. -/
private theorem ae_isQStronglyDifferentiableWithinAt_of_eq_replicate {Q : ℕ} {B : Set E}
    {u : E → Sym H Q} {C : ℝ≥0} (hu : ∀ x ∈ B, ∀ y ∈ B, qDist (u x) (u y) ≤ C * dist x y) :
    ∀ᵐ x ∂μ, x ∈ B → (∃ P, u x = replicate Q P) → IsQStronglyDifferentiableWithinAt u B x := by
  obtain rfl | hQ := Q.eq_zero_or_pos
  · refine .of_forall fun x _ _ ↦ isQStronglyDifferentiableWithinAt_iff.2
      ⟨Fin.elim0, Fin.elim0, Subsingleton.elim _ _, fun i ↦ i.elim0, ?_⟩
    have h0 (y) (w : Sym H 0) : qDist (u y) w = 0 := by rw [Subsingleton.elim w (u y), qDist_self]
    simpa only [h0] using isLittleO_zero _ _
  set S := {x ∈ B | ∃ P, u x = replicate Q P}
  choose! p₀ hp₀ using fun x (hx : x ∈ S) ↦ hx.2
  have hQ1 : 1 ≤ √Q := Real.one_le_sqrt.2 (mod_cast hQ)
  have hp₀S : LipschitzOnWith C p₀ S := .of_dist_le_mul fun x hx y hy ↦ by
    have h := hu x hx.1 y hy.1
    rw [hp₀ x hx, hp₀ y hy, qDist_replicate] at h
    exact (le_mul_of_one_le_left dist_nonneg hQ1).trans h
  obtain ⟨p, hp, hpS⟩ := hp₀S.extend_finite_dimension
  set C' := lipschitzExtensionConstant H * C
  filter_upwards [hp.ae_differentiableAt (μ := μ), ae_hasFDerivAt_infDist_zero (μ := μ) S]
    with x hpx hSx hxB hx
  have hxS : x ∈ S := ⟨hxB, hx⟩
  have hdist := (hSx (subset_closure hxS)).isLittleO
  simp only [infDist_zero_of_mem hxS, sub_zero, zero_apply] at hdist
  refine HasQJetWithinAt.isQStronglyDifferentiableWithinAt (J := replicate Q (p x, fderiv ℝ p x))
    (hasQJetWithinAt_iff.2 ⟨?_, ?_⟩) fun q hq q' hq' _ ↦ by
      rw [(mem_replicate.1 hq).2, (mem_replicate.1 hq').2]
  · rw [map_replicate, hp₀ x hxS, hpS hxS]
  simp only [map_replicate]
  have hlin : (fun y ↦ (C + √Q * C') * infDist y S + √Q * ‖p y - p x - fderiv ℝ p x (y - x)‖)
      =o[𝓝[B] x] fun y ↦ y - x :=
    ((hdist.const_mul_left _).add
      (hpx.hasFDerivAt.isLittleO.norm_left.const_mul_left _)).mono nhdsWithin_le_nhds
  refine (IsBigO.of_norm_eventuallyLE ?_).trans_isLittleO hlin
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_of_nonneg (qDist_nonneg _ _)]
  refine (qDist_triangle _ (replicate Q (p y)) _).trans (add_le_add ?_ ?_)
  · -- compare `u y` and `Q` copies of `p y` through the points `z ∈ S`, at which they agree
    refine le_mul_infDist ⟨x, hxS⟩ fun z hz ↦ ?_
    calc qDist (u y) (replicate Q (p y))
        ≤ qDist (u y) (u z) + qDist (replicate Q (p z)) (replicate Q (p y)) := by
          rw [← hpS hz, ← hp₀ z hz]
          exact qDist_triangle _ _ _
      _ ≤ C * dist y z + √Q * (C' * dist z y) := by
          rw [qDist_replicate]
          gcongr
          exacts [hu y hy z hz.1, hp.dist_le_mul z y]
      _ = (C + √Q * C') * dist y z := by rw [dist_comm z y]; ring
  · rw [qDist_replicate, dist_eq_norm, sub_add_eq_sub_sub]

/-- **Rademacher's theorem for `Q`-valued maps**: a `Q`-valued map between finite-dimensional real
normed spaces which is Lipschitz on a set for the matching distance is strongly differentiable
within this set at almost every point of it. -/
theorem ae_isQStronglyDifferentiableWithinAt_of_mem {Q : ℕ} {B : Set E} {u : E → Sym H Q}
    {C : ℝ≥0} (hu : ∀ x ∈ B, ∀ y ∈ B, qDist (u x) (u y) ≤ C * dist x y) :
    ∀ᵐ x ∂μ, x ∈ B → IsQStronglyDifferentiableWithinAt u B x := by
  induction Q using Nat.strong_induction_on generalizing B with
  | _ Q ih =>
  -- it suffices to treat the points with two distinct values, and to do so locally
  suffices h : μ {x ∈ B | (¬∃ P, u x = replicate Q P) ∧
      ¬IsQStronglyDifferentiableWithinAt u B x} = 0 by
    filter_upwards [ae_isQStronglyDifferentiableWithinAt_of_eq_replicate hu,
      measure_eq_zero_iff_ae_notMem.1 h] with x h₁ h₂ hxB
    by_contra hx
    exact hx (h₁ hxB (by_contra fun hP ↦ h₂ ⟨hxB, hP, hx⟩))
  refine measure_null_of_locally_null _ fun x ⟨hxB, hxP, _⟩ ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ u x, ∃ b ∈ u x, 0 < dist a b := by
    by_contra! hcon
    obtain rfl | hQ := Q.eq_zero_or_pos
    · exact hxP ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨P, hP⟩ := Multiset.card_pos_iff_exists_mem.1 ((Sym.card_coe (s := u x)).symm ▸ hQ)
    exact hxP ⟨P, Sym.eq_replicate.2 fun c hc ↦ dist_le_zero.1 (hcon c hc P hP)⟩
  -- on a small ball about `x` the map splits
  obtain ⟨r, hr, hrab⟩ : ∃ r > 0, 3 * ((Q : ℝ) - 1) * (C * (2 * r)) < dist a b := by
    have hlim : Tendsto (fun r : ℝ ↦ 3 * ((Q : ℝ) - 1) * (C * (2 * r))) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hab)).exists).imp fun _ h ↦ h
  set B' := B ∩ ball x r
  have hxB' : x ∈ B' := ⟨hxB, mem_ball_self hr⟩
  have hdiam : diam B' ≤ 2 * r := (diam_mono inter_subset_right isBounded_ball).trans
    (diam_ball hr.le)
  have hQ1 : (1 : ℝ) ≤ Q := by
    exact_mod_cast (Sym.card_coe (s := u x)) ▸ Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩
  obtain ⟨K, L, rfl, g, h, hK, hL, hgh, hne, hg, hh⟩ := exists_pos_eq_append_of_lipschitz
    (isBounded_ball.subset inter_subset_right) (fun y hy z hz ↦ hu y hy.1 z hz.1) hxB' ha hb
    (hrab.trans_le' (by gcongr))
  refine ⟨_ ∩ ball x r, inter_mem_nhdsWithin _ (ball_mem_nhds x hr),
    measure_eq_zero_iff_ae_notMem.2 ?_⟩
  filter_upwards [ih K (by omega) hg, ih L (by omega) hh] with y hyg hyh ⟨⟨hyB, _, hy⟩, hyr⟩
  have hyB' : y ∈ B' := ⟨hyB, hyr⟩
  exact hy ((((hyg hyB').append (hyh hyB') (hne y hyB')).congr
    (fun z hz ↦ by rw [hgh z hz, Sym.cast_rfl]) (by rw [hgh y hyB', Sym.cast_rfl]))
    |>.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin B (isOpen_ball.mem_nhds hyr)))

/-- **Rademacher's theorem for `Q`-valued maps on an open set** (De Lellis–Spadaro, Theorem 1.13):
a `Q`-valued map between finite-dimensional real normed spaces which is Lipschitz on an open set for
the matching distance is strongly differentiable at almost every point of it. -/
theorem ae_isQStronglyDifferentiableAt {Q : ℕ} {Ω : Set E} (hΩ : IsOpen Ω) {u : E → Sym H Q}
    {C : ℝ≥0} (hu : ∀ x ∈ Ω, ∀ y ∈ Ω, qDist (u x) (u y) ≤ C * dist x y) :
    ∀ᵐ x ∂μ, x ∈ Ω → IsQStronglyDifferentiableAt u x := by
  filter_upwards [ae_isQStronglyDifferentiableWithinAt_of_mem hu] with x hx hxΩ
  exact (hx hxΩ).isQStronglyDifferentiableAt (hΩ.mem_nhds hxΩ)

end TauCeti
