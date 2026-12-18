/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Suprema approximated by finite suprema in Banach lattices

A set `S` in a real Banach lattice has a least upper bound as soon as, for every `δ > 0`, some
finite nonempty subset `F ⊆ S` dominates `S` up to `δ • z` for one fixed vector `z`
(`TauCeti.exists_isLUB_of_forall_exists_finset_le_add_smul`). The suprema of finite subsets for
`δ = 1 / (n + 1)` then form a Cauchy sequence, whose limit is the least upper bound because the
order is closed. The archimedean form of closedness used here is
`TauCeti.le_of_forall_pos_le_add_smul`: `a ≤ u + δ • z` for every `δ > 0` forces `a ≤ u`.

This produces the lattice expressions `(∑ i, |xᵢ| ^ p) ^ (1 / p)` of finitely many vectors as
suprema of their combinations with coefficients in a compact ball, which finite nets of
coefficients approximate in this sense.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Appendix F.1.
-/

public section

open Filter Topology

namespace TauCeti

/-- In an ordered topological module, `a ≤ u + δ • z` for every `δ > 0` forces `a ≤ u`. -/
theorem le_of_forall_pos_le_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [Preorder E]
    [ClosedIciTopology E] {a u z : E} (h : ∀ δ : ℝ, 0 < δ → a ≤ u + δ • z) : a ≤ u := by
  have hlim : Tendsto (fun δ : ℝ ↦ u + δ • z) (𝓝[>] 0) (𝓝 u) := by
    have hcont : Continuous fun δ : ℝ ↦ u + δ • z := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ h δ hδ)

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [IsOrderedModule ℝ E]

/-- In a real Banach lattice, a set that finite subsets dominate up to arbitrarily small
multiples `δ • z` of one vector has a least upper bound. -/
theorem exists_isLUB_of_forall_exists_finset_le_add_smul [CompleteSpace E] {S : Set E} (z : E)
    (hS : ∀ δ : ℝ, 0 < δ → ∃ F : Finset E, F.Nonempty ∧ (F : Set E) ⊆ S ∧
      ∀ v ∈ S, ∃ w ∈ F, v ≤ w + δ • z) :
    ∃ y, IsLUB S y := by
  choose F hFne hFS hF using fun n : ℕ ↦ hS (1 / (n + 1)) Nat.one_div_pos_of_nat
  set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hδ_pos (n : ℕ) : 0 ≤ δ n := Nat.one_div_pos_of_nat.le
  have hδ_anti : Antitone δ := fun m n hmn ↦ Nat.one_div_le_one_div hmn
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  /- `s n` is the finite supremum at scale `δ n`; every element of `S` lies below
  `s n + δ n • |z|`. -/
  let s : ℕ → E := fun n ↦ (F n).sup' (hFne n) id
  have hle (n : ℕ) {v : E} (hv : v ∈ S) : v ≤ s n + δ n • |z| := by
    obtain ⟨w, hw, hvw⟩ := hF n v hv
    exact hvw.trans (add_le_add (Finset.le_sup' id hw)
      (smul_le_smul_of_nonneg_left (le_abs_self z) (hδ_pos n)))
  have hss (m n : ℕ) : s m ≤ s n + δ n • |z| :=
    Finset.sup'_le _ _ fun w hw ↦ hle n (hFS m hw)
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ δ N * ‖z‖) (fun m n N hm hn ↦ ?_)
      (by simpa using hδ_lim.mul_const ‖z‖)
    have hmono {k : ℕ} (hk : N ≤ k) : δ k • |z| ≤ δ N • |z| :=
      smul_le_smul_of_nonneg_right (hδ_anti hk) (abs_nonneg z)
    have habs : |s m - s n| ≤ δ N • |z| := abs_le'.2
      ⟨sub_le_iff_le_add'.2 ((hss m n).trans (add_le_add_right (hmono hn) _)),
        by
          rw [neg_sub]
          exact sub_le_iff_le_add'.2 ((hss n m).trans (add_le_add_right (hmono hm) _))⟩
    rw [dist_eq_norm]
    calc ‖s m - s n‖ ≤ ‖δ N • |z|‖ :=
          norm_le_norm_of_abs_le_abs (habs.trans (le_abs_self _))
      _ = δ N * ‖z‖ := by rw [norm_smul, norm_abs_eq_norm, Real.norm_of_nonneg (hδ_pos N)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have hlim : Tendsto (fun n ↦ s n + δ n • |z|) atTop (𝓝 y) := by
      simpa using hy.add (hδ_lim.smul_const |z|)
    exact ge_of_tendsto' hlim fun n ↦ hle n hv
  · exact le_of_tendsto' hy fun n ↦ Finset.sup'_le _ _ fun w hw ↦ hu (hFS n hw)

end TauCeti
