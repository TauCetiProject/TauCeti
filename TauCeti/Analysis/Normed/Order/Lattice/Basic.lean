/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Analysis.Normed.Order.ContinuousMap.Basic

/-!
# Norm inequalities in normed lattices

A solid norm is monotone on the nonnegative cone. A monotone functional can be
tested on nonnegative unit vectors, and domination on that cone bounds its operator norm.
A monotone linear map into a normed lattice is bounded by its value at any element `u` that
dominates every `x` in the sense `x ≤ ‖x‖ • u`, such as the constant function one in `C(K, ℝ)`, and
attains its operator norm there when `u` is in the unit ball.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- A solid norm is monotone on the nonnegative cone. -/
theorem norm_le_norm_of_le_of_nonneg {x y : E} (hxy : x ≤ y) (hx : 0 ≤ x) :
    ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])

/-- Taking the positive part is norm nonincreasing. -/
theorem norm_posPart_le (x : E) : ‖x⁺‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (posPart_le_abs x) (posPart_nonneg x)

/-- Taking the negative part is norm nonincreasing. -/
theorem norm_negPart_le (x : E) : ‖x⁻‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (negPart_le_abs x) (negPart_nonneg x)

end TauCeti

/-- A monotone functional exceeds any number below its norm at some nonnegative vector
of the unit ball. -/
theorem ContinuousLinearMap.exists_nonneg_lt_apply_of_lt_opNorm_of_monotone
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) (hf : Monotone f) {ε : ℝ} (hε : ε < ‖f‖) :
    ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ ε < f x := by
  obtain ⟨z, hz, hzf⟩ := f.exists_lt_apply_of_lt_opNorm hε
  rw [Real.norm_eq_abs] at hzf
  exact ⟨|z|, abs_nonneg _, (norm_abs_eq_norm z).le.trans hz.le,
    hzf.trans_le (TauCeti.abs_apply_le_apply_abs f hf z)⟩

/-- Domination on the positive cone by a continuous functional gives a norm bound on
a monotone additive map. -/
theorem TauCeti.norm_apply_le_of_monotone_of_le_of_nonneg
    {E F : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [FunLike F E ℝ] [AddMonoidHomClass F E ℝ]
    (f : F) {g : StrongDual ℝ E} (hf : Monotone f)
    (hfg : ∀ x, 0 ≤ x → f x ≤ g x) (x : E) : ‖f x‖ ≤ ‖g‖ * ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact ((TauCeti.abs_apply_le_apply_abs f hf x).trans
    ((hfg _ (abs_nonneg x)).trans (le_abs_self _))).trans
      (by simpa only [norm_abs_eq_norm, Real.norm_eq_abs] using g.le_opNorm |x|)

/-- Domination on the positive cone bounds the operator norm of a monotone functional. -/
theorem ContinuousLinearMap.opNorm_le_opNorm_of_monotone_of_le_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] (f : StrongDual ℝ E) {g : StrongDual ℝ E}
    (hf : Monotone f)
    (hfg : ∀ x, 0 ≤ x → f x ≤ g x) : ‖f‖ ≤ ‖g‖ :=
  f.opNorm_le_bound (norm_nonneg g) (TauCeti.norm_apply_le_of_monotone_of_le_of_nonneg f hf hfg)

/-- A monotone linear map `T` into a normed lattice satisfies `‖T x‖ ≤ ‖T u‖ * ‖x‖` for every
element `u` dominating every `x` in the sense `x ≤ ‖x‖ • u`. No continuity is assumed. -/
theorem TauCeti.norm_apply_le_of_monotone_of_forall_le_norm_smul
    {E F G : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [LE E]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [NormedSpace ℝ F]
    [FunLike G E F] [LinearMapClass G ℝ E F] {u : E}
    (T : G) (hT : ∀ ⦃a b : E⦄, a ≤ b → T a ≤ T b) (hu : ∀ x : E, x ≤ ‖x‖ • u) (x : E) :
    ‖T x‖ ≤ ‖T u‖ * ‖x‖ := by
  have habs : |T x| ≤ T (‖x‖ • u) :=
    abs_le'.2 ⟨hT (hu x), by simpa only [map_neg, norm_neg] using hT (hu (-x))⟩
  calc ‖T x‖ ≤ ‖T (‖x‖ • u)‖ := norm_le_norm_of_abs_le_abs (habs.trans (le_abs_self _))
    _ = ‖T u‖ * ‖x‖ := by rw [map_smul, norm_smul, norm_norm, mul_comm]

/-- A monotone continuous linear map into a normed lattice has operator norm equal to the norm of
its value at an element `u` of norm at most one dominating every `x` in the sense
`x ≤ ‖x‖ • u`. -/
theorem ContinuousLinearMap.opNorm_eq_norm_apply_of_monotone
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [NormedSpace ℝ F] {u : E}
    (T : E →L[ℝ] F) (hT : Monotone T) (hu : ∀ x : E, x ≤ ‖x‖ • u) (hu₁ : ‖u‖ ≤ 1) :
    ‖T‖ = ‖T u‖ :=
  le_antisymm (T.opNorm_le_bound (norm_nonneg _)
    (TauCeti.norm_apply_le_of_monotone_of_forall_le_norm_smul T hT hu)) (T.unit_le_opNorm u hu₁)

/-- A monotone continuous linear map from `C(K, ℝ)` into a normed lattice attains its operator
norm at the constant function one. -/
theorem ContinuousLinearMap.opNorm_eq_norm_apply_one_of_monotone
    {K F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [NormedSpace ℝ F]
    (T : C(K, ℝ) →L[ℝ] F) (hT : Monotone T) : ‖T‖ = ‖T 1‖ :=
  T.opNorm_eq_norm_apply_of_monotone hT ContinuousMap.le_norm_smul_one
    ((ContinuousMap.norm_le _ zero_le_one).2 fun _ ↦ by simp)
