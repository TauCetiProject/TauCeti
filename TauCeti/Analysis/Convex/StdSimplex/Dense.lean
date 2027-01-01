/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import TauCeti.Analysis.Convex.StdSimplex.Boundary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Density of rational points in the standard simplex

The points with coordinates `k i / ∑ j, k j`, for positive natural numbers `k i`, lie in the open
standard simplex, and every point of the standard simplex, boundary points included, is a limit
of such points. An explicit approximating sequence is obtained by rounding positive multiples of
each coordinate upward and then normalizing their sum.

## Main results

* `TauCeti.natCast_div_sum_mem_openStdSimplex`: for positive integers `k i`, the point
  `(k i / ∑ j, k j)ᵢ` lies in the open standard simplex.
* `TauCeti.inv_natCast_mem_openStdSimplex` gives the uniform distribution as the special case
  with all weights equal to one.
* `TauCeti.stdSimplex_subset_closure_natCast_div_sum`: these points are dense in the standard
  simplex.
* `TauCeti.openStdSimplex_subset_closure_natCast_div_sum`: in particular they are dense in the
  open standard simplex.
-/

public section

open Finset Filter
open scoped Topology

namespace TauCeti

/-- For positive integers `k i`, the point `(k i / ∑ j, k j)ᵢ` lies in the open simplex. -/
theorem natCast_div_sum_mem_openStdSimplex {R ι : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] {k : ι → ℕ} (hk : ∀ i, 0 < k i) :
    (fun i ↦ (k i : R) / (∑ j, k j : ℕ)) ∈ openStdSimplex R ι := by
  have hN : (0 : R) < (∑ j, k j : ℕ) :=
    Nat.cast_pos.2 (sum_pos (fun i _ ↦ hk i) univ_nonempty)
  refine mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun i ↦ div_pos (Nat.cast_pos.2 (hk i)) hN, ?_⟩
  rw [← sum_div, ← Nat.cast_sum, div_self hN.ne']

/-- The uniform distribution on a nonempty finite type belongs to the open simplex. -/
theorem inv_natCast_mem_openStdSimplex {R ι : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : R)⁻¹) ∈ openStdSimplex R ι := by
  simpa using natCast_div_sum_mem_openStdSimplex (R := R) (k := fun _ : ι ↦ 1) (fun _ ↦ one_pos)

/-- **The rational points with positive numerators are dense in the standard simplex**: every
weight vector of `Convexity.StdSimplex ℝ ι`, boundary points included, is a limit of points
`(k i / ∑ j, k j)ᵢ` with positive integers `k i`. -/
theorem stdSimplex_subset_closure_natCast_div_sum (ι : Type*) [Fintype ι] :
    (Set.range fun s : Convexity.StdSimplex ℝ ι ↦ ⇑s.weights) ⊆
      closure {p : ι → ℝ | ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧
        p = fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)} := by
  intro p hp
  obtain ⟨hnn, hsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.1 hp
  -- Take `k i = ⌊p i * n⌋₊ + 1`; then `k i / n → p i` and `(∑ j, k j) / n → 1`.
  have hy (i : ι) : Tendsto (fun n : ℕ ↦ ((⌊p i * n⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 (p i)) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop (hnn i)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hs : Tendsto (fun n : ℕ ↦ ∑ j, ((⌊p j * n⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    rw [← hsum]
    exact tendsto_finsetSum _ fun j _ ↦ hy j
  have hx : Tendsto (fun n : ℕ ↦ fun i ↦
      ((⌊p i * n⌋₊ + 1 : ℕ) : ℝ) / (∑ j, (⌊p j * n⌋₊ + 1) : ℕ)) atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have h := (hy i).div hs one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Pi.div_apply]
    rw [← sum_div, div_div_div_cancel_right₀ hn', Nat.cast_sum]
  exact mem_closure_of_tendsto hx
    (Eventually.of_forall fun n : ℕ ↦ ⟨fun i ↦ ⌊p i * n⌋₊ + 1, fun i ↦ Nat.succ_pos _, rfl⟩)

/-- **The rational points with positive numerators are dense in the open simplex**: every point
of the open simplex is a limit of points `(k i / ∑ j, k j)ᵢ` with positive integers `k i`. -/
theorem openStdSimplex_subset_closure_natCast_div_sum (ι : Type*) [Fintype ι] :
    openStdSimplex ℝ ι ⊆ closure {p : ι → ℝ | ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧
      p = fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)} :=
  openStdSimplex_subset.trans (stdSimplex_subset_closure_natCast_div_sum ι)

end TauCeti
