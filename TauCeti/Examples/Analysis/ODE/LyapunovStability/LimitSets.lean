/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.CompleteOrbit
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.ODE.LyapunovStability.Linear
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Examples.Analysis.ODE.LyapunovStability.Scalar
import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import TauCeti.Topology.MapClusterPt

/-!
# Complete orbits and ω-limit sets of elementary autonomous systems

The contracting field `x′ = -x` preserves the closed unit interval in forward time, but only
the zero solution stays there for all time. For `x′ = x²` even the whole real line contains
only one complete orbit, despite being invariant. This illustrates the compactness assumption
in the maximality theorem for `TauCeti.completeOrbitSet`.

The ω-limit set of a forward solution can be empty (constant velocity), a singleton
(linear contraction), or a whole circle (harmonic oscillator). In the last case the solution
visits every point of the energy level arbitrarily late, and the level consists entirely
of complete orbits. We use `TauCeti.oscillatorEvolution` for the oscillator flow.
-/

public section

open Filter Set Topology

namespace TauCeti.LyapunovStabilityExample

/-- The contracting field preserves every closed ball about zero in forward time.
For the real line and radius one this is the interval `[-1, 1]`. -/
theorem mapsTo_closedBall_of_mem_forwardSolutions_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} {r : ℝ} {γ : ℝ → E} (hx : x ∈ Metric.closedBall (0 : E) r)
    (hγ : γ ∈ forwardSolutions (fun y ↦ -y) x) :
    MapsTo γ (Ici 0) (Metric.closedBall (0 : E) r) := by
  have hsol : γ ∈ forwardSolutions (fun y ↦ (-1 : ℝ) • y) x := by simpa using hγ
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [norm_eq_exp_mul_of_mem_forwardSolutions hsol ht]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht))).trans hx

/-- A nonzero solution of `x′ = -x` escapes every bounded set in backward time. Thus the
only complete orbit in a bounded set containing the origin is the origin itself. -/
theorem completeOrbitSet_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hb : Bornology.IsBounded S) (h₀ : (0 : E) ∈ S) :
    completeOrbitSet (fun x : E ↦ -x) S = {0} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · intro x hx
    obtain ⟨γ, hγ₀, hγ, hS⟩ := mem_completeOrbitSet_iff.mp hx
    have hrev : IsIntegralCurve (fun t ↦ γ (-t)) (fun _ y ↦ (1 : ℝ) • y) := by
      intro t
      simpa [Function.comp_def] using hγ.comp_mul (-1) t
    have hsol := mem_forwardSolutions_of_isIntegralCurve hrev (by simpa using hγ₀ : γ (-0) = x)
    refine mem_singleton_iff.mpr ?_
    by_contra hne
    obtain ⟨R, -, hR⟩ := hb.exists_pos_norm_le
    have hlim := tendsto_norm_atTop_of_mem_forwardSolutions_const_smul hsol one_pos hne
    obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop R).exists
    exact (hR _ (hS (-t))).not_gt ht
  · exact mem_completeOrbitSet_iff.mpr
      ⟨fun _ ↦ 0, rfl, isIntegralCurve_const (by simp), fun _ ↦ h₀⟩

/-- The ω-limit set of every forward solution of `x′ = -x` is the origin. -/
theorem setOf_mapClusterPt_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {γ : ℝ → E} (hγ : γ ∈ forwardSolutions (fun y ↦ -y) x) :
    {y | MapClusterPt y atTop γ} = {0} := by
  have hsol : γ ∈ forwardSolutions (fun y ↦ (-1 : ℝ) • y) x := by simpa using hγ
  have hlim : Tendsto γ atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        simpa using (eq_exp_smul_of_mem_forwardSolutions hsol ht).symm)
  exact hlim.setOf_mapClusterPt_eq_singleton

/-- Only the origin lies on a complete solution of `x′ = x²`. A negative initial value
becomes a positive one on reversing both time and space. -/
theorem completeOrbitSet_sq_univ :
    completeOrbitSet (fun x : ℝ ↦ x ^ 2) univ = {0} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · intro x hx
    obtain ⟨γ, hγ₀, hγ, -⟩ := mem_completeOrbitSet_iff.mp hx
    refine mem_singleton_iff.mpr (le_antisymm ?_ ?_)
    · by_contra! h
      have hsol := mem_forwardSolutions_of_isIntegralCurve hγ hγ₀
      rw [forwardSolutions_sq_eq_empty h] at hsol
      exact hsol
    · by_contra! h
      have hrev : IsIntegralCurve (fun t ↦ -γ (-t)) (fun _ y ↦ y ^ 2) := by
        intro t
        simpa [Function.comp_def] using (hγ.comp_mul (-1) t).fun_neg
      have hsol := mem_forwardSolutions_of_isIntegralCurve hrev
        (by simp [hγ₀] : -γ (-0) = -x)
      rw [forwardSolutions_sq_eq_empty (neg_pos.mpr h)] at hsol
      exact hsol
  · exact mem_completeOrbitSet_iff.mpr
      ⟨fun _ ↦ 0, rfl, isIntegralCurve_const (by simp), fun _ ↦ mem_univ _⟩

/-- Compactness cannot be omitted from `TauCeti.isGreatest_completeOrbitSet`. The real line
is invariant for `x′ = x²`, yet its complete orbits miss the point `1`. -/
theorem not_isGreatest_completeOrbitSet_sq_univ :
    ¬ IsGreatest {T : Set ℝ | T ⊆ univ ∧ IsInvariantSet (fun x ↦ x ^ 2) T}
      (completeOrbitSet (fun x : ℝ ↦ x ^ 2) univ) := by
  intro h
  have hinv : IsInvariantSet (fun x : ℝ ↦ x ^ 2) univ :=
    isInvariantSet_iff.mpr fun _ _ _ _ _ _ _ _ ↦ mem_univ _
  have hone : (1 : ℝ) ∈ completeOrbitSet (fun x ↦ x ^ 2) univ :=
    (h.2 (show (univ : Set ℝ) ∈ _ from ⟨Subset.rfl, hinv⟩)) (mem_univ _)
  rw [completeOrbitSet_sq_univ] at hone
  exact one_ne_zero (mem_singleton_iff.mp hone)

/-- Boundedness matters for nonemptiness of the ω-limit set. Every solution of `x′ = 1`
escapes to infinity. -/
theorem setOf_mapClusterPt_one {x : ℝ} {γ : ℝ → ℝ}
    (hγ : γ ∈ forwardSolutions (fun _ ↦ 1) x) :
    {y | MapClusterPt y atTop γ} = ∅ := by
  have hline : (fun t ↦ x + t) ∈ forwardSolutions (fun _ ↦ 1) x :=
    mem_forwardSolutions_of_isIntegralCurve (fun t ↦ (hasDerivAt_id' t).const_add x) (add_zero x)
  have heq := eqOn_of_mem_forwardSolutions_of_contDiffAt hγ hline (by fun_prop)
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have hlim : Tendsto γ atTop atTop :=
    (tendsto_atTop_add_const_left atTop x tendsto_id).congr'
      ((eventually_ge_atTop 0).mono fun t ht ↦ (heq ht).symm)
  have h : y + 1 ≤ y := isClosed_Ici.mem_of_mapClusterPt hy (hlim.eventually_ge_atTop (y + 1))
  linarith

private theorem energy_oscillatorEvolution (t : ℝ) (p : ℝ × ℝ) :
    (oscillatorEvolution t p).1 ^ 2 + (oscillatorEvolution t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [oscillatorEvolution_apply]
  dsimp only
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Every energy level of the harmonic oscillator consists of complete orbits. -/
theorem completeOrbitSet_harmonicOscillator (c : ℝ) :
    completeOrbitSet (fun p : ℝ × ℝ ↦ (p.2, -p.1)) {p | p.1 ^ 2 + p.2 ^ 2 = c} =
      {p | p.1 ^ 2 + p.2 ^ 2 = c} := by
  refine Set.Subset.antisymm (completeOrbitSet_subset _ _) fun p hp ↦ ?_
  refine mem_completeOrbitSet_iff.mpr ⟨fun t ↦ oscillatorEvolution t p,
    oscillatorEvolution_zero p, fun t ↦ hasDerivAt_oscillatorEvolution t p, fun t ↦ ?_⟩
  exact (energy_oscillatorEvolution t p).trans hp

/-- A harmonic oscillator visits every point of its energy level after any prescribed time.
The angle of the initial point fixes the time shift of the standard circular orbit. -/
private theorem exists_ge_oscillatorEvolution_eq {p q : ℝ × ℝ}
    (h : q.1 ^ 2 + q.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2) (T : ℝ) :
    ∃ t ≥ T, oscillatorEvolution t p = q := by
  have phase (z : ℝ × ℝ) (a : ℝ) :
      ∃ s ≥ a, oscillatorEvolution s (Real.sqrt (z.1 ^ 2 + z.2 ^ 2), 0) = z := by
    obtain ⟨s, hs, hc, hsin⟩ :=
      Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq a z.1 (-z.2)
    rw [neg_sq] at hc hsin
    refine ⟨s, hs.1, ?_⟩
    simp [oscillatorEvolution_apply, mul_comm (Real.cos s), mul_comm (Real.sin s), hc, hsin]
  obtain ⟨s, -, hs⟩ := phase p 0
  obtain ⟨u, hu, hq⟩ := phase q (T + s)
  rw [h] at hq
  refine ⟨u - s, le_sub_iff_add_le.mpr hu, ?_⟩
  rw [← hs, ← oscillatorEvolution_add, sub_add_cancel]
  exact hq

/-- The ω-limit set of a harmonic oscillator is its entire energy level, including the
degenerate level at the origin. From `(1, 0)` this is the unit circle. -/
theorem setOf_mapClusterPt_harmonicOscillator {p : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : γ ∈ forwardSolutions (fun q ↦ (q.2, -q.1)) p) :
    {q | MapClusterPt q atTop γ} = {q | q.1 ^ 2 + q.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2} := by
  have hsol : (fun t ↦ oscillatorEvolution t p) ∈ forwardSolutions (fun q ↦ (q.2, -q.1)) p :=
    mem_forwardSolutions_of_isIntegralCurve (fun t ↦ hasDerivAt_oscillatorEvolution t p)
      (oscillatorEvolution_zero p)
  have heq := eqOn_of_mem_forwardSolutions_of_contDiffAt hγ hsol (by fun_prop)
  ext q
  rw [mem_ofPred_eq, mapClusterPt_atTop_iff_forall_mem_closure]
  constructor
  · intro h
    have hc : IsClosed {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 = p.1 ^ 2 + p.2 ^ 2} :=
      isClosed_eq (by fun_prop) continuous_const
    refine hc.closure_subset_iff.mpr ?_ (h 0)
    rintro _ ⟨t, ht, rfl⟩
    rw [heq ht]
    exact energy_oscillatorEvolution t p
  · intro h T
    obtain ⟨t, ht, hq⟩ := exists_ge_oscillatorEvolution_eq h (max T 0)
    exact subset_closure ⟨t, (le_max_left _ _).trans ht,
      (heq ((le_max_right _ _).trans ht)).trans hq⟩

end TauCeti.LyapunovStabilityExample
