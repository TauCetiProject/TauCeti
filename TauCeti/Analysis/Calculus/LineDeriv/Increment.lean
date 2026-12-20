/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform bounds on directional increments

Existence of directional derivatives gives a countable cover by sets with a common bound
on difference quotients and a common radius. For a continuous function on an open domain,
these sets are relatively closed, even when some translated points leave the domain.
On a Baire subspace this gives a uniform estimate on a nonempty relatively open patch.

The application to coordinate directions follows the category argument in J. D. Gray and
S. A. Morris, *When Is a Function That Satisfies the Cauchy–Riemann Equations Analytic?*,
Amer. Math. Monthly 85 (1978), Appendix, pp. 252–254.
-/

public section

open Set Filter Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {s U D : Set E} {x v : E}

/-- A directional derivative within a domain bounds the difference quotients for
sufficiently small increments whose endpoints lie in the domain. -/
theorem LineDifferentiableWithinAt.eventually_norm_sub_le_mul
    (h : LineDifferentiableWithinAt 𝕜 f U x v) :
    ∀ᶠ n : ℕ in atTop, ∀ t : 𝕜, ‖t‖ ≤ (n : ℝ)⁻¹ → x + t • v ∈ U →
      ‖f (x + t • v) - f x‖ ≤ n * ‖t‖ := by
  unfold LineDifferentiableWithinAt at h
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    tendsto_inv_atTop_nhds_zero_nat.eventually (eventually_closedBall_subset hW)] with n hn hsmall
  intro t ht hU
  have htW : t ∈ W := hsmall (by simpa [Metric.mem_closedBall] using ht)
  have hb : ‖f (x + t • v) - f x‖ ≤ C * ‖t‖ := by
    simpa using hsub (a := t) ⟨htW, hU⟩
  exact hb.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- Along a differentiable direction, every sufficiently large natural number bounds
the difference quotients for parameter increments of at most its reciprocal in magnitude. -/
theorem LineDifferentiableAt.eventually_norm_sub_le_mul (h : LineDifferentiableAt 𝕜 f x v) :
    ∀ᶠ n : ℕ in atTop, ∀ t : 𝕜, ‖t‖ ≤ (n : ℝ)⁻¹ →
      ‖f (x + t • v) - f x‖ ≤ n * ‖t‖ := by
  exact (lineDifferentiableWithinAt_univ.mpr h).eventually_norm_sub_le_mul.mono
    fun _ hn t ht => hn t ht (mem_univ _)

omit [NormedSpace 𝕜 F] in
/-- The points of a subspace satisfying a uniform directional increment estimate form
a closed set in that subspace. Only increments ending in the open domain are tested. -/
theorem ContinuousOn.isClosed_setOfPred_norm_sub_le_mul_of_mem
    [TopologicalSpace E] [ContinuousAdd E]
    (hf : ContinuousOn f U) (hU : IsOpen U) (hs : s ⊆ U) (D : Set E) (r C : ℝ) :
    IsClosed {x : s | ∀ v ∈ D, ∀ t : 𝕜, ‖t‖ ≤ r → (x : E) + t • v ∈ U →
      ‖f ((x : E) + t • v) - f x‖ ≤ C * ‖t‖} := by
  refine isClosed_iff_frequently.mpr fun x hx v hv t ht hxt => ?_
  have hshift : ContinuousAt (fun y : s => (y : E) + t • v) x :=
    continuous_subtypeVal.continuousAt.add continuousAt_const
  have h₁ := (hf.continuousAt (hU.mem_nhds hxt)).comp
    (f := fun y : s => (y : E) + t • v) hshift
  have h₂ := (hf.continuousAt (hU.mem_nhds (hs x.property))).comp
    (continuous_subtypeVal.continuousAt (x := x))
  apply le_of_tendsto_of_frequently (h₁.sub h₂).norm
  exact (hx.and_eventually (hshift.eventually (hU.eventually_mem hxt))).mono
    fun y hy => hy.1 v hv t ht hy.2

/-- For finitely many directions, the increment bounds with radii reciprocal to their
positive integer constants cover every point where the corresponding derivatives exist. -/
theorem Set.Finite.iUnion_setOfPred_norm_sub_le_mul_eq_univ_of_lineDifferentiableWithinAt
    (hD : D.Finite) (hd : ∀ x ∈ s, ∀ v ∈ D, LineDifferentiableWithinAt 𝕜 f U x v) :
    (⋃ n : ℕ, {x : s | ∀ v ∈ D, ∀ t : 𝕜, ‖t‖ ≤ ((n : ℝ) + 1)⁻¹ →
      (x : E) + t • v ∈ U → ‖f ((x : E) + t • v) - f x‖ ≤ (n + 1 : ℝ) * ‖t‖}) = univ := by
  apply eq_univ_of_forall
  intro x
  have he : ∀ᶠ n : ℕ in atTop, ∀ v ∈ D, ∀ t : 𝕜, ‖t‖ ≤ (n : ℝ)⁻¹ →
      (x : E) + t • v ∈ U → ‖f ((x : E) + t • v) - f x‖ ≤ n * ‖t‖ :=
    hD.eventually_all.mpr fun v hv => (hd x x.property v hv).eventually_norm_sub_le_mul
  obtain ⟨n, hn⟩ := ((tendsto_add_atTop_nat 1).eventually he).exists
  simp only [Nat.cast_add, Nat.cast_one] at hn
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- On a nonempty Baire subspace, a continuous function admitting derivatives along
finitely many directions has a common increment bound near some point of the subspace.
The base points lie in the subspace, but the other endpoints need only lie in the domain. -/
theorem ContinuousOn.exists_open_norm_sub_le_mul_of_lineDifferentiableWithinAt
    [TopologicalSpace E] [ContinuousAdd E]
    [BaireSpace s] (hf : ContinuousOn f U) (hU : IsOpen U) (hs : s ⊆ U)
    (hne : s.Nonempty) (hD : D.Finite)
    (hd : ∀ x ∈ s, ∀ v ∈ D, LineDifferentiableWithinAt 𝕜 f U x v) :
    ∃ (n : ℕ) (V : Set E), 0 < n ∧ IsOpen V ∧ (s ∩ V).Nonempty ∧
      ∀ x ∈ s ∩ V, ∀ v ∈ D, ∀ t : 𝕜, ‖t‖ ≤ (n : ℝ)⁻¹ → x + t • v ∈ U →
        ‖f (x + t • v) - f x‖ ≤ n * ‖t‖ := by
  let : Nonempty s := hne.to_subtype
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n : ℕ => hf.isClosed_setOfPred_norm_sub_le_mul_of_mem (𝕜 := 𝕜) hU hs D
      ((n : ℝ) + 1)⁻¹ (n + 1))
    (hD.iUnion_setOfPred_norm_sub_le_mul_eq_univ_of_lineDifferentiableWithinAt hd)
  rw [mem_interior_iff_mem_nhds, nhds_subtype, mem_comap] at hx
  obtain ⟨W, hW, hsub⟩ := hx
  refine ⟨n + 1, interior W, Nat.succ_pos _, isOpen_interior,
    ⟨x, x.property, mem_interior_iff_mem_nhds.mpr hW⟩, ?_⟩
  rintro y ⟨hys, hyW⟩
  simpa only [Nat.cast_add, Nat.cast_one, mem_ofPred_eq] using
    hsub (a := (⟨y, hys⟩ : s)) (interior_subset hyW : y ∈ W)
