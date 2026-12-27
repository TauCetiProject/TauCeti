/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.AddMonoidHom

/-!
# Discontinuous additive maps along a triangular system

A triangular system in a normed space `X` consists of continuous functionals `f n` and vectors
`v m` with `f n (v n) = 1` and `f n (v m) = 0` for `n < m`. In every infinite-dimensional space
with separating dual one exists (`TauCeti.exists_strongDual_apply_eq_ite_of_le`). If `X` is
complete, a discontinuous additive map `σ` on the scalars takes arbitrarily large values on all
the coordinates of a single vector: for any bounds `M n`, some `x` has `M n < ‖σ (f n x)‖` for
every `n` (`AddMonoidHom.exists_forall_lt_norm_apply_of_not_continuous`).
-/

public section

open Filter Topology

/-- Along a triangular system `f n (v m) = if n = m then 1 else 0` (`n ≤ m`) in a complete
normed space, a discontinuous additive map `σ` on the scalars is simultaneously large on all
coordinates of some vector `x`: the values `‖σ (f n x)‖` exceed any prescribed bounds `M n`. -/
theorem AddMonoidHom.exists_forall_lt_norm_apply_of_not_continuous {𝕜 H X : Type*}
    [NormedField 𝕜] [SeminormedAddCommGroup H] [NormedSpace ℝ H] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (σ : 𝕜 →+ H) (hσ : ¬Continuous σ)
    {f : ℕ → StrongDual 𝕜 X} {v : ℕ → X}
    (hfv : ∀ ⦃n m : ℕ⦄, n ≤ m → f n (v m) = if n = m then 1 else 0) (M : ℕ → ℝ) :
    ∃ x : X, ∀ n, M n < ‖σ (f n x)‖ := by
  -- Given the partial sum `s`, the next coefficient `μ` is small but `σ (f n s + μ)` is large.
  have step (n : ℕ) (s : X) :
      ∃ μ : 𝕜, ‖μ‖ * ‖v n‖ ≤ (1 / 2) ^ n ∧ M n < ‖σ (f n s + μ)‖ := by
    obtain ⟨z, hz, hσz⟩ := σ.exists_norm_lt_lt_norm_of_not_continuous hσ
      (δ := (1 / 2) ^ n / (‖v n‖ + 1)) (by positivity) (M n + ‖σ (f n s)‖)
    refine ⟨z, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)] at hz
      nlinarith [norm_nonneg z]
    · rw [map_add, add_comm]
      linarith [norm_sub_le_norm_add (σ z) (σ (f n s))]
  choose μ hμ using step
  let s : ℕ → X := fun n ↦ Nat.rec 0 (fun k sk ↦ sk + μ k sk • v k) n
  have hs (n : ℕ) : s (n + 1) = s n + μ n (s n) • v n := rfl
  -- The partial sums converge, since the increments are bounded by `(1 / 2) ^ n`.
  have hcauchy : CauchySeq s := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ by
    rw [dist_eq_norm, hs, sub_add_cancel_left, norm_neg, norm_smul, one_mul]
    exact (hμ n (s n)).1
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun n ↦ ?_⟩
  -- Later terms lie in `ker (f n)`, so `f n x = f n (s (n + 1)) = f n (s n) + μ n (s n)`.
  have hconst : ∀ m, n + 1 ≤ m → f n (s m) = f n (s (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hnm : n < m := by omega
      simp [hs, hfv hnm.le, hnm.ne, ih]
  have hfx : f n x = f n (s (n + 1)) :=
    tendsto_nhds_unique ((f n).continuous.tendsto x |>.comp hx) <|
      tendsto_const_nhds.congr' <| (eventually_ge_atTop (n + 1)).mono fun m hm ↦
        (hconst m hm).symm
  rw [hfx, hs, map_add, map_smul, hfv le_rfl]
  simpa using (hμ n (s n)).2
