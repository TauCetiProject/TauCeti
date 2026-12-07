/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The chain of levels of a breaking sequence

A breaking sequence of Floer cylinders `u_k` is normalized at finitely many values
`b_0, …, b_m` of the action, by shifts `σ_i k`, and the translates of `u_k` by `σ_i k` converge to
limits `g_0, …, g_m`. Two consecutive limits are related in one of two ways. Either the shifts stay
a bounded distance apart, `σ_(i+1) - σ_i → δ`, and `g_(i+1)` is the translate of `g_i` by `δ`, the
same level seen twice; or the shifts drift apart, `σ_(i+1) - σ_i → ∞`, and the two limits are
consecutive levels of the broken limit, joined at a periodic orbit. Keeping one limit out of each
run of translates leaves the levels of the broken trajectory, a chain from the start orbit of the
cylinders to their end orbit (`TauCeti.Floer.exists_levels`).

The statement is purely combinatorial. The limits are elements of any type `α` and the orbits of
any type `X`; that a level starts or ends at an orbit is any pair of relations `S` and `T`, and
being an orbit is any predicate `P`. All that is used of translates is that a translate of a level
starts wherever the level does. This is how the levels are assembled both for a symplectic vector
space target (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Convergence`) and for a closed weakly
exact manifold (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Convergence`).

## Main results

* `TauCeti.Floer.exists_levels`: keeping one limit out of each run of translates gives a chain of
  levels joined at orbits, with diverging differences of shifts.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, §3.1, on compactness up to breaking.
-/

public section

open Filter Topology

namespace TauCeti.Floer

/-- **Keeping one limit out of each run of translates.** Let `g_0, …, g_m` be limits normalized by
shifts `σ_i`, such that `g_0` starts at `x₀` and `g_m` ends at `x₁`, and any two consecutive ones
are either translates, with converging difference of shifts and `g_(i+1)` starting wherever `g_i`
does, or meet at an orbit, `g_i` ending and `g_(i+1)` starting there, with diverging difference of
shifts. Then some of the `g_i`, the levels `g_(r 0), …, g_(r ℓ)`, form a chain from `x₀` to `x₁`
through orbits `y_j`: the level `g_(r j)` starts at `y_j` and ends at `y_(j+1)`, and the
differences of the shifts of consecutive levels diverge. The first level is a bounded shift away
from `g_0`. -/
theorem exists_levels {α X : Type*} (S T : α → X → Prop) (P : X → Prop) :
    ∀ (m : ℕ) (σ : Fin (m + 1) → ℕ → ℝ) (g : Fin (m + 1) → α) (x₀ x₁ : X),
      P x₀ → P x₁ → S (g 0) x₀ → T (g (Fin.last m)) x₁ →
      (∀ i : Fin m, ((∃ δ, Tendsto (fun n ↦ σ i.succ n - σ i.castSucc n) atTop (𝓝 δ)) ∧
          ∀ x, S (g i.castSucc) x → S (g i.succ) x) ∨
        (Tendsto (fun n ↦ σ i.succ n - σ i.castSucc n) atTop atTop ∧
          ∃ x, P x ∧ T (g i.castSucc) x ∧ S (g i.succ) x)) →
      ∃ ℓ : ℕ, ∃ r : Fin (ℓ + 1) → Fin (m + 1), ∃ y : Fin (ℓ + 2) → X,
        y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧ (∀ i, P (y i)) ∧
        (∀ j, S (g (r j)) (y j.castSucc) ∧ T (g (r j)) (y j.succ)) ∧
        (∀ j : Fin ℓ, Tendsto (fun n ↦ σ (r j.succ) n - σ (r j.castSucc) n) atTop atTop) ∧
        ∃ Δ, Tendsto (fun n ↦ σ (r 0) n - σ 0 n) atTop (𝓝 Δ)
  | 0, σ, g, x₀, x₁, hx₀, hx₁, h0, hm, _ =>
    ⟨0, id, ![x₀, x₁], rfl, rfl, fun i ↦ by fin_cases i <;> assumption,
      fun j ↦ by fin_cases j; exact ⟨h0, hm⟩, fun j ↦ j.elim0, 0, by simp⟩
  | m + 1, σ, g, x₀, x₁, hx₀, hx₁, h0, hm, hgap => by
    have hm' : T (g (Fin.last m).succ) x₁ := by rwa [Fin.succ_last]
    have hgap' (i : Fin m) := hgap i.succ
    simp only [← Fin.succ_castSucc] at hgap'
    rcases hgap 0 with ⟨⟨δ, hδ⟩, hS⟩ | ⟨hσ, y₁, hy₁, htop₀, hbot₁⟩
    · -- The first two limits are translates: drop the first one.
      obtain ⟨ℓ, r, y, hy0, hyl, hyP, hlev, hdiv, Δ, hΔ⟩ :=
        exists_levels S T P m (fun i ↦ σ i.succ) (fun i ↦ g i.succ) x₀ x₁ hx₀ hx₁ (hS x₀ h0) hm'
          hgap'
      refine ⟨ℓ, fun j ↦ (r j).succ, y, hy0, hyl, hyP, hlev, hdiv, Δ + δ, ?_⟩
      refine (hΔ.add hδ).congr fun n ↦ ?_
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      ring
    · -- The first two limits meet at the orbit `y₁`: the first one is a level.
      obtain ⟨ℓ, r, y, hy0, hyl, hyP, hlev, hdiv, Δ, hΔ⟩ :=
        exists_levels S T P m (fun i ↦ σ i.succ) (fun i ↦ g i.succ) y₁ x₁ hy₁ hx₁ hbot₁ hm' hgap'
      refine ⟨ℓ + 1, Fin.cons 0 fun j ↦ (r j).succ, Fin.cons x₀ y, rfl, ?_,
        Fin.cases hx₀ hyP, Fin.cases ?_ fun j ↦ ?_, Fin.cases ?_ fun j ↦ ?_, 0, by simp⟩
      · rw [← Fin.succ_last, Fin.cons_succ, hyl]
      · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one, hy0]
        exact ⟨h0, by simpa using htop₀⟩
      · simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hlev j
      · -- The shift of the second level is a bounded distance from that of the neck's far side.
        refine (hσ.atTop_add hΔ).congr fun n ↦ ?_
        simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one]
        ring
      · simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hdiv j

end TauCeti.Floer
