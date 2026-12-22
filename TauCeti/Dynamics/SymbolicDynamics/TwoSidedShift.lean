/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# The two-sided full shift as a homeomorphism of a metric space

For a group `G`, the shift of `G → A` by an element of `G` is a homeomorphism, with inverse the
shift by the inverse element. For `G = ℤ` and a discrete alphabet `A`, this file gives the space
`ℤ → A` of two-sided sequences the metric `dist x y = (1/2)^N`, where `N` is the least `|i|` with
`x i ≠ y i`. It induces the product topology. It is the two-sided form of Mathlib's
`PiNat.metricSpace`, and like it, it is not registered as a global instance.

## Main definitions

* `SymbolicDynamics.FullShift.mulShiftHomeomorph`, `SymbolicDynamics.FullShift.shiftHomeomorph`:
  the shift by an element of a group, as a homeomorphism.
* `SymbolicDynamics.FullShift.twoSidedMetricSpace`: the metric on `ℤ → A`.

## Main results

* `SymbolicDynamics.FullShift.isEmbedding_fold`: folding a two-sided sequence at `0` is an
  embedding into the sequences of pairs. The metric is pulled back along it.
* `SymbolicDynamics.FullShift.dist_twoSided_le_iff`: `dist x y ≤ (1/2)^n` exactly when `x` and `y`
  agree at every `i` with `|i| < n`.
* `SymbolicDynamics.FullShift.exists_dist_twoSided_eq`: for `x ≠ y`, the distance is `(1/2)^N` for
  the least `|i| = N` with `x i ≠ y i`.
-/

public section

open Function Topology

namespace SymbolicDynamics.FullShift

variable {A : Type*} [TopologicalSpace A]

/-- The shift of `G → A` by an element `g` of a group `G`, as a homeomorphism; its inverse is the
shift by `g⁻¹`. -/
@[to_additive /-- The shift of `G → A` by an element `g` of an additive group `G`, as a
homeomorphism; its inverse is the shift by `-g`. -/]
def mulShiftHomeomorph {G : Type*} [Group G] (g : G) : (G → A) ≃ₜ (G → A) where
  toFun := mulShift g
  invFun := mulShift g⁻¹
  left_inv x := by ext h; simp
  right_inv x := by ext h; simp
  continuous_toFun := continuous_mulShift g
  continuous_invFun := continuous_mulShift g⁻¹

@[to_additive (attr := simp)]
theorem coe_mulShiftHomeomorph {G : Type*} [Group G] (g : G) :
    ⇑(mulShiftHomeomorph (A := A) g) = mulShift g := (rfl)

@[to_additive (attr := simp)]
theorem mulShiftHomeomorph_symm {G : Type*} [Group G] (g : G) :
    (mulShiftHomeomorph (A := A) g).symm = mulShiftHomeomorph g⁻¹ :=
  Homeomorph.ext fun _ ↦ (rfl)

/-- Folding a two-sided sequence at `0` gives a sequence of pairs, `n ↦ (x n, x (-n))`; this is a
topological embedding. -/
theorem isEmbedding_fold :
    IsEmbedding fun (x : ℤ → A) (n : ℕ) ↦ (x n, x (-n)) := by
  let g (y : ℕ → A × A) (i : ℤ) : A := if 0 ≤ i then (y i.natAbs).1 else (y i.natAbs).2
  refine .of_leftInverse (f := g) (fun x ↦ funext fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    (by fun_prop)
  · rcases le_or_gt 0 i with hi | hi
    · simp [g, hi, abs_of_nonneg hi]
    · simp [g, hi.not_ge, abs_of_neg hi]
  · by_cases hi : 0 ≤ i
    · simp only [g, hi, ↓reduceIte]
      fun_prop
    · simp only [g, hi, ↓reduceIte]
      fun_prop

variable [DiscreteTopology A]

/-- The metric on two-sided sequences over a discrete alphabet: `dist x y = (1/2)^N`, where `N` is
the least `|i|` with `x i ≠ y i`. It induces the product topology. Not registered as a global
instance. -/
@[expose, instance_reducible]
noncomputable def twoSidedMetricSpace : MetricSpace (ℤ → A) :=
  letI := PiNat.metricSpace (E := fun _ : ℕ ↦ A × A)
  IsEmbedding.comapMetricSpace (fun (x : ℤ → A) (n : ℕ) ↦ (x n, x (-n))) isEmbedding_fold

attribute [local instance] twoSidedMetricSpace

/-- The distance of two-sided sequences is Mathlib's distance `PiNat.dist` of the folded sequences.
This holds by definition: pulling back a metric along an embedding only replaces the topology by an
equal one, and leaves the distance unchanged. -/
private theorem dist_twoSided_eq (x y : ℤ → A) :
    dist x y = (PiNat.dist (E := fun _ : ℕ ↦ A × A)).dist (fun k ↦ (x k, x (-k)))
      (fun k ↦ (y k, y (-k))) :=
  rfl

/-- Two sequences are `(1/2)^n`-close exactly when they agree at every `i` with `|i| < n`. -/
theorem dist_twoSided_le_iff {x y : ℤ → A} {n : ℕ} :
    dist x y ≤ (1 / 2) ^ n ↔ ∀ i : ℤ, i.natAbs < n → x i = y i := by
  rw [dist_twoSided_eq, ← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
  simp only [Prod.mk.injEq]
  refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ ⟨h k (by omega), h (-k) (by omega)⟩⟩
  rcases i.natAbs_eq with hi' | hi' <;> rw [hi']
  exacts [(h _ hi).1, (h _ hi).2]

/-- Two different two-sided sequences are at distance `(1/2)^N`, where `N` is the least `|i|` with
`x i ≠ y i`. -/
theorem exists_dist_twoSided_eq {x y : ℤ → A} (h : x ≠ y) :
    ∃ i : ℤ, x i ≠ y i ∧ (∀ j : ℤ, j.natAbs < i.natAbs → x j = y j) ∧
      dist x y = (1 / 2) ^ i.natAbs := by
  have hdist : dist x y = (1 / 2) ^ PiNat.firstDiff (fun k : ℕ ↦ (x k, x (-k)))
      (fun k : ℕ ↦ (y k, y (-k))) := by
    rw [dist_twoSided_eq, PiNat.dist_eq_of_ne (isEmbedding_fold.injective.ne h)]
  set N := PiNat.firstDiff (fun k : ℕ ↦ (x k, x (-k))) (fun k : ℕ ↦ (y k, y (-k)))
  have hlt := dist_twoSided_le_iff.1 hdist.le
  obtain ⟨i, hi, hxy⟩ : ∃ i : ℤ, i.natAbs < N + 1 ∧ x i ≠ y i := by
    by_contra! hall
    refine absurd (dist_twoSided_le_iff.2 hall) (not_le.2 ?_)
    rw [hdist]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) N.lt_succ_self
  have hiN : i.natAbs = N := by
    have : ¬ i.natAbs < N := fun hi' ↦ hxy (hlt i hi')
    omega
  exact ⟨i, hxy, hiN ▸ hlt, hiN ▸ hdist⟩

/-- The metric on two-sided sequences is bounded by `1`. -/
theorem dist_twoSided_le_one (x y : ℤ → A) : dist x y ≤ 1 := by
  simpa using (dist_twoSided_le_iff (x := x) (y := y) (n := 0)).2 fun i hi ↦
    (Nat.not_lt_zero _ hi).elim

end SymbolicDynamics.FullShift
