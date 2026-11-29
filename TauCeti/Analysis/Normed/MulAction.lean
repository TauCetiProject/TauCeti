/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Norm scaling under scalar actions

A bounded scalar action by an element of norm at most one does not increase norms
(`TauCeti.norm_smul_le_of_norm_le_one`).

If acting by `u` turns the weighted norm `‖e‖ * r` into `‖u • e‖ * s` for every `e`, then
acting by `u ^ n` turns `‖e‖ * r ^ n` into `‖u ^ n • e‖ * s ^ n`. Only a monoid action and a
real-valued norm are needed. With `s = 1` and `r = ‖u‖` this is the scaling law
`‖u ^ n • e‖ = ‖e‖ * ‖u‖ ^ n` for an element `u` by which acting scales every norm by `‖u‖`;
the weighted form also covers `s = 0`. For a family `u i` in a commutative monoid with weights
`s i` and `r i`, the monomial `uᵗ = ∏ᵢ u i ^ t i` scales weighted norms in the same way. The
one-step hypothesis holds for left multiplication by `u` whenever `‖u * x‖ = ‖u‖ * ‖x‖` for
every `x` and `‖u‖ * s = r`.

## Main results

* `TauCeti.norm_smul_le_of_norm_le_one`: `‖r • x‖ ≤ ‖x‖` whenever `‖r‖ ≤ 1`.
* `TauCeti.norm_smul_mul_of_norm_mul`: `‖u • e‖ * s = ‖e‖ * r` for left multiplication by `u`
  whenever `‖u * x‖ = ‖u‖ * ‖x‖` for every `x` and `‖u‖ * s = r`.
* `TauCeti.norm_pow_smul_mul_pow`: `‖u ^ n • e‖ * s ^ n = ‖e‖ * r ^ n` whenever
  `‖u • e‖ * s = ‖e‖ * r` for every `e`.
* `TauCeti.norm_finsuppProd_pow_smul_mul_finsuppProd`: `‖uᵗ • e‖ * sᵗ = ‖e‖ * rᵗ` whenever
  `‖u i • e‖ * s i = ‖e‖ * r i` for every `i` and `e`.
* `IsCompact.exists_pos_forall_norm_smul_lt`: small vectors stay uniformly small under
  jointly continuous scalar multiplication by a compact set. This controls translated
  errors even when the norm is not invariant, using Mathlib's `generalized_tube_lemma`.
-/

public section

namespace TauCeti

/-- A bounded scalar action by an element of norm at most one does not increase norms. -/
theorem norm_smul_le_of_norm_le_one {α β : Type*} [SeminormedRing α] [SeminormedAddGroup β]
    [SMulZeroClass α β] [IsBoundedSMul α β] {r : α} (hr : ‖r‖ ≤ 1) (x : β) : ‖r • x‖ ≤ ‖x‖ :=
  (norm_smul_le r x).trans (mul_le_of_le_one_left (norm_nonneg x) hr)

/-- If left multiplication by `u` scales every norm by `‖u‖` and `‖u‖ * s = r`, then acting by `u`
on its own type changes the weighted norm `‖e‖ * r` into `‖u • e‖ * s`. This is the one-step
hypothesis of `TauCeti.norm_pow_smul_mul_pow`; `u` need not be a unit. -/
theorem norm_smul_mul_of_norm_mul {R : Type*} [Mul R] [Norm R] {u : R} {r s : ℝ}
    (hu : ∀ x : R, ‖u * x‖ = ‖u‖ * ‖x‖) (hrs : ‖u‖ * s = r) (e : R) :
    ‖u • e‖ * s = ‖e‖ * r := by
  rw [smul_eq_mul, hu, mul_right_comm, hrs, mul_comm]

/-- If acting by `u` changes the weighted norm `‖e‖ * r` into `‖u • e‖ * s` for every `e`, then
acting by `u ^ n` changes `‖e‖ * r ^ n` into `‖u ^ n • e‖ * s ^ n`. -/
theorem norm_pow_smul_mul_pow {M E : Type*} [Monoid M] [MulAction M E] [Norm E] {u : M}
    {r s : ℝ} (hu : ∀ e : E, ‖u • e‖ * s = ‖e‖ * r) (n : ℕ) (e : E) :
    ‖u ^ n • e‖ * s ^ n = ‖e‖ * r ^ n := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    calc ‖u • u ^ n • e‖ * (s * s ^ n) = ‖u • u ^ n • e‖ * s * s ^ n := by ac_rfl
      _ = ‖u ^ n • e‖ * s ^ n * r := by rw [hu]; ac_rfl
      _ = ‖e‖ * (r * r ^ n) := by rw [ih]; ac_rfl

/-- If each `u i` scales norms by `r i / s i`, in the weighted form
`‖u i • e‖ * s i = ‖e‖ * r i`, then the monomial `uᵗ = ∏ᵢ u i ^ t i` scales the weighted norms:
`‖uᵗ • e‖ * sᵗ = ‖e‖ * rᵗ`. -/
theorem norm_finsuppProd_pow_smul_mul_finsuppProd {σ M E : Type*} [CommMonoid M] [MulAction M E]
    [Norm E] {r s : σ → ℝ} (u : σ → M) (hu : ∀ i (e : E), ‖u i • e‖ * s i = ‖e‖ * r i)
    (t : σ →₀ ℕ) (e : E) :
    ‖(t.prod fun i m ↦ u i ^ m) • e‖ * t.prod (s · ^ ·) = ‖e‖ * t.prod (r · ^ ·) := by
  classical
  simp only [Finsupp.prod]
  induction t.support using Finset.induction_on generalizing e with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, mul_smul]
    calc ‖u i ^ t i • (∏ j ∈ S, u j ^ t j) • e‖ * (s i ^ t i * ∏ j ∈ S, s j ^ t j)
        = ‖u i ^ t i • (∏ j ∈ S, u j ^ t j) • e‖ * s i ^ t i * ∏ j ∈ S, s j ^ t j := by ac_rfl
      _ = ‖(∏ j ∈ S, u j ^ t j) • e‖ * (∏ j ∈ S, s j ^ t j) * r i ^ t i := by
          rw [norm_pow_smul_mul_pow (hu i)]; ac_rfl
      _ = ‖e‖ * (r i ^ t i * ∏ j ∈ S, r j ^ t j) := by rw [ih]; ac_rfl

end TauCeti

/-- For a jointly continuous scalar multiplication that fixes zero, small vectors stay
uniformly small under scalars in a compact set. -/
theorem IsCompact.exists_pos_forall_norm_smul_lt {G E : Type*} [TopologicalSpace G]
    [SeminormedAddGroup E] [SMulZeroClass G E] [ContinuousSMul G E] {K : Set G}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ K, ∀ x : E, ‖x‖ < δ → ‖g • x‖ < ε := by
  have hopen : IsOpen {p : G × E | ‖p.1 • p.2‖ < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨s, t, -, ht, hs, h0, hst⟩ :=
    generalized_tube_lemma hK isCompact_singleton hopen fun p hp ↦ by
      have hp0 : p.2 = (0 : E) := Set.mem_singleton_iff.mp hp.2
      simpa only [Set.mem_ofPred_eq, hp0, smul_zero, norm_zero] using hε
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds (h0 (Set.mem_singleton 0)))
  refine ⟨δ, hδ, fun g hg x hx ↦ hst (a := (g, x)) ⟨hs hg, hδt ?_⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hx
