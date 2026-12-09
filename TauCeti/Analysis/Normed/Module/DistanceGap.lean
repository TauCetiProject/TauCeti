/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Module.Submodule.InfDist

/-!
# The distance gap between two subspaces

For submodules `U` and `W` of a seminormed space, the *directed gap* from `U` to `W` is
`δ(U, W) = sup {dist(u, W) : u ∈ U, ‖u‖ = 1}`, and the *gap* is the larger of `δ(U, W)` and
`δ(W, U)`. Both lie in `[0, 1]`. They measure how far the unit vectors of one subspace are from
the other subspace, and they are the quantities in which the convergence of the eigenspaces of
Galerkin approximations is stated. The definitions need no inner product, so that they are
available in a Banach space.

The directed gap from a subspace without unit vectors, in particular from `⊥`, is `0`: the
supremum is then taken over the empty type.

## Main definitions

* `Submodule.directedGap U W`: the directed gap `sup {dist(u, W) : u ∈ U, ‖u‖ = 1}`.
* `Submodule.gap U W`: the gap `max (δ(U, W)) (δ(W, U))`.

## Main results

* `Submodule.infDist_le_directedGap`, `Submodule.directedGap_le`: the directed gap is the least
  `s ≥ 0` that bounds the distance to `W` of every unit vector of `U`.
* `Submodule.directedGap_nonneg`, `Submodule.directedGap_le_one`, `Submodule.gap_nonneg`,
  `Submodule.gap_le_one`: both gaps lie in `[0, 1]`.
* `Submodule.directedGap_mono_left`, `Submodule.directedGap_anti_right`: the directed gap grows
  with its first argument and decreases with its second.
* `Submodule.directedGap_le_iff`: for submodules closed under real scaling, the directed gap is
  the least `s ≥ 0` with `dist(u, W) ≤ s ‖u‖` for every `u ∈ U`.
* `Submodule.directedGap_eq_zero_iff`, `Submodule.gap_eq_zero_iff`: the directed gap vanishes
  exactly when `U` lies in the closure of `W`, and the gap exactly when `U` and `W` have the same
  closure.
* `Submodule.directedGap_bot_right`: the directed gap to `⊥` from a subspace containing a vector
  of nonzero norm is `1`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, the definitions of the gap and of the directed gap, p. 49.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  §48.1.1, p. 334.
-/

public section

namespace Submodule

open Metric

variable {R X : Type*} [SeminormedAddCommGroup X]

section Semiring

variable [Semiring R] [Module R X] (U W : Submodule R X)

/-- The directed gap `δ(U, W) = sup {dist(u, W) : u ∈ U, ‖u‖ = 1}` from `U` to `W`. It is `0`
when `U` has no vector of norm one. -/
noncomputable def directedGap : ℝ :=
  ⨆ u : {u : X // u ∈ U ∧ ‖u‖ = 1}, infDist (u : X) W

/-- The gap between two subspaces: the larger of the two directed gaps. -/
noncomputable def gap : ℝ :=
  max (directedGap U W) (directedGap W U)

theorem directedGap_def :
    directedGap U W = ⨆ u : {u : X // u ∈ U ∧ ‖u‖ = 1}, infDist (u : X) W := (rfl)

theorem gap_def : gap U W = max (directedGap U W) (directedGap W U) := (rfl)

variable {U W}

/-- The distance to `W` of a unit vector of `U` is at most the directed gap from `U` to `W`. -/
theorem infDist_le_directedGap {u : X} (hu : u ∈ U) (hu₁ : ‖u‖ = 1) :
    infDist u W ≤ directedGap U W := by
  refine le_ciSup (f := fun u : {u : X // u ∈ U ∧ ‖u‖ = 1} ↦ infDist (u : X) W) ⟨1, ?_⟩
    ⟨u, hu, hu₁⟩
  rintro _ ⟨v, rfl⟩
  exact (W.infDist_le_norm _).trans_eq v.property.2

/-- A number `s ≥ 0` that bounds the distance to `W` of every unit vector of `U` bounds the
directed gap from `U` to `W`. -/
theorem directedGap_le {s : ℝ} (hs : 0 ≤ s) (h : ∀ u ∈ U, ‖u‖ = 1 → infDist u W ≤ s) :
    directedGap U W ≤ s :=
  Real.iSup_le (fun u ↦ h u u.property.1 u.property.2) hs

variable (U W)

theorem directedGap_nonneg : 0 ≤ directedGap U W :=
  Real.iSup_nonneg fun _ ↦ infDist_nonneg

/-- The directed gap is at most `1`, since `W` contains `0`. -/
theorem directedGap_le_one : directedGap U W ≤ 1 :=
  directedGap_le zero_le_one fun u _ hu₁ ↦ (W.infDist_le_norm u).trans_eq hu₁

variable {U W}

/-- The directed gap grows with its first argument. -/
theorem directedGap_mono_left {U' : Submodule R X} (h : U ≤ U') :
    directedGap U W ≤ directedGap U' W :=
  directedGap_le (directedGap_nonneg U' W) fun _ hu hu₁ ↦ infDist_le_directedGap (h hu) hu₁

/-- The directed gap decreases as its second argument grows. -/
theorem directedGap_anti_right {W' : Submodule R X} (h : W ≤ W') :
    directedGap U W' ≤ directedGap U W :=
  directedGap_le (directedGap_nonneg U W) fun _ hu hu₁ ↦
    (infDist_le_infDist_of_subset h ⟨0, W.zero_mem⟩).trans (infDist_le_directedGap hu hu₁)

/-- The directed gap from `U` to `W` vanishes when `U` lies in the closure of `W`. -/
theorem directedGap_eq_zero_of_subset_closure (h : (U : Set X) ⊆ closure W) :
    directedGap U W = 0 :=
  (directedGap_le le_rfl fun _ hu _ ↦ (infDist_zero_of_mem_closure (h hu)).le).antisymm
    (directedGap_nonneg U W)

/-- The directed gap from a subspace to a larger one is `0`. -/
theorem directedGap_eq_zero_of_le (h : U ≤ W) : directedGap U W = 0 :=
  directedGap_eq_zero_of_subset_closure fun _ hu ↦ subset_closure (h hu)

variable (U W)

@[simp]
theorem directedGap_self : directedGap U U = 0 :=
  directedGap_eq_zero_of_le le_rfl

@[simp]
theorem directedGap_bot_left : directedGap ⊥ W = 0 :=
  directedGap_eq_zero_of_le bot_le

@[simp]
theorem directedGap_top_right : directedGap U ⊤ = 0 :=
  directedGap_eq_zero_of_le le_top

/-- The gap is symmetric. -/
theorem gap_comm : gap U W = gap W U :=
  max_comm _ _

theorem gap_nonneg : 0 ≤ gap U W :=
  le_max_of_le_left (directedGap_nonneg U W)

/-- The gap is at most `1`. -/
theorem gap_le_one : gap U W ≤ 1 :=
  max_le (directedGap_le_one U W) (directedGap_le_one W U)

/-- The directed gap from `U` to `W` is at most the gap. -/
theorem directedGap_le_gap : directedGap U W ≤ gap U W :=
  le_max_left _ _

/-- The gap is at most `s` exactly when both directed gaps are. -/
theorem gap_le_iff {s : ℝ} : gap U W ≤ s ↔ directedGap U W ≤ s ∧ directedGap W U ≤ s :=
  max_le_iff

@[simp]
theorem gap_self : gap U U = 0 := by
  rw [gap_def, directedGap_self, max_self]

end Semiring

section RealScaling

variable [Ring R] [SMul ℝ R] [Module R X] [NormedSpace ℝ X] [IsScalarTower ℝ R X]
  {U W : Submodule R X}

/-- The distance to `W` of a vector `u` of `U` is at most the directed gap from `U` to `W` times
the norm of `u`. -/
theorem infDist_le_directedGap_mul_norm {u : X} (hu : u ∈ U) :
    infDist u W ≤ directedGap U W * ‖u‖ := by
  rcases eq_or_ne ‖u‖ 0 with h0 | h0
  · exact ((W.infDist_le_norm u).trans_eq h0).trans_eq (by rw [h0, mul_zero])
  -- Normalize with a real scalar; restricting scalars preserves the underlying set of `W`.
  have h := infDist_le_directedGap (W := W) (U.smul_of_tower_mem ‖u‖⁻¹ hu)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])
  rw [← W.coe_restrictScalars ℝ, (W.restrictScalars ℝ).infDist_smul, norm_inv, norm_norm,
    inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0)), mul_comm] at h
  exact h

/-- For `s ≥ 0`, the directed gap from `U` to `W` is at most `s` exactly when every vector of `U`
is at distance at most `s` times its norm from `W`. -/
theorem directedGap_le_iff {s : ℝ} (hs : 0 ≤ s) :
    directedGap U W ≤ s ↔ ∀ u ∈ U, infDist u W ≤ s * ‖u‖ :=
  ⟨fun h _ hu ↦ (infDist_le_directedGap_mul_norm hu).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h ↦ directedGap_le hs fun u hu hu₁ ↦ (h u hu).trans_eq (by rw [hu₁, mul_one])⟩

/-- The directed gap from `U` to `W` vanishes exactly when `U` lies in the closure of `W`. -/
@[simp]
theorem directedGap_eq_zero_iff : directedGap U W = 0 ↔ (U : Set X) ⊆ closure W := by
  refine ⟨fun h u hu ↦ ?_, directedGap_eq_zero_of_subset_closure⟩
  have hu' := infDist_le_directedGap_mul_norm (W := W) hu
  rw [h, zero_mul] at hu'
  exact (mem_closure_iff_infDist_zero ⟨0, W.zero_mem⟩).2 (hu'.antisymm infDist_nonneg)

/-- The gap between `U` and `W` vanishes exactly when `U` and `W` have the same closure. -/
@[simp]
theorem gap_eq_zero_iff : gap U W = 0 ↔ closure (U : Set X) = closure W := by
  rw [← (gap_nonneg U W).ge_iff_eq', gap_le_iff, (directedGap_nonneg U W).ge_iff_eq',
    (directedGap_nonneg W U).ge_iff_eq', directedGap_eq_zero_iff, directedGap_eq_zero_iff]
  exact ⟨fun h ↦ (closure_minimal h.1 isClosed_closure).antisymm
      (closure_minimal h.2 isClosed_closure),
    fun h ↦ ⟨h ▸ subset_closure, h ▸ subset_closure⟩⟩

/-- The directed gap to `⊥` from a subspace containing a vector of nonzero norm is `1`. -/
theorem directedGap_bot_right {u : X} (hu : u ∈ U) (hu₀ : ‖u‖ ≠ 0) : directedGap U ⊥ = 1 := by
  refine (directedGap_le_one U ⊥).antisymm ?_
  have h := infDist_le_directedGap_mul_norm (W := ⊥) hu
  rw [bot_coe, infDist_singleton, dist_zero_right] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul])
    (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu₀))

end RealScaling

end Submodule
