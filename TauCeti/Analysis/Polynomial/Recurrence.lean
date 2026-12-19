/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.Topology.Algebra.Polynomial.Convergence

/-!
# Degree loss and recurrence of polynomials

For polynomials of bounded degree, pointwise convergence gives coefficient
convergence by interpolation. Reflection sends a nonzero root to its inverse.
If these inverses tend to zero, the leading term at the degree bound vanishes
in the limit. A recurrent family with a common zero thus consists of zero
polynomials. Each member may have its own return times.

The roots can also vary with the parameter. Suppose a continuous family has bounded
degree. If roots occur at arbitrarily large times near each parameter, every polynomial
in the family is zero. The module `TauCeti.Dynamics.PolynomialDensity` uses this result.

This gives the polynomial step of the recurrence argument for algebraic support.
See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Polynomial
open scoped Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {d : ℕ}

variable {κ F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F] [l.NeBot] {p : κ → F[X]}

/-- A recurrent family of bounded degree with a common zero at time zero
consists entirely of zero polynomials. The return times may depend on the member. -/
theorem eq_zero_of_recurrent_polynomials
    (hz : ∀ a, (p a).eval 0 = 0) (hd : ∀ a, (p a).natDegree ≤ d)
    (hr : ∀ a, ∃ (t : ι → F) (σ : ι → κ), Tendsto t l atTop ∧
      ∀ s, Tendsto (fun i ↦ (p (σ i)).eval (s - t i)) l (𝓝 ((p a).eval s))) :
    ∀ a, p a = 0 := by
  induction d with
  | zero =>
    intro a
    by_contra ha
    exact (not_lt_of_ge (hd a))
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_root ha (hz a)))
  | succ d ih =>
    apply ih
    intro a
    obtain ⟨t, σ, ht, hσ⟩ := hr a
    let q (i : ι) := (p (σ i)).comp (X - C (t i))
    have hq (i : ι) : (q i).natDegree ≤ d + 1 := by
      simpa [q, natDegree_comp] using hd (σ i)
    have hc (s : F) : Tendsto (fun i ↦ (q i).eval s) l (𝓝 ((p a).eval s)) := by
      simpa [q, eval_comp] using hσ s
    have he (i : ι) : (q i).eval (t i) = 0 := by simp [q, eval_comp, hz]
    have hh := degree_lt_of_tendsto_of_escaping_root (.of_forall hq) hc
      (t := t) ht.inv_tendsto_atTop (ht.eventually_ne_atTop 0) (.of_forall he)
    exact mem_degreeLT_succ_iff_natDegree_le.mp (mem_degreeLT.mpr hh)

/-- A family of polynomials of bounded degree vanishes if each parameter
can be approximated by parameters with arbitrarily large positive roots.
Only pointwise continuity in the parameter is required. -/
theorem eq_zero_of_frequently_eval_eq_zero {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    {p : Y → F[X]} (hp : ∀ a, (p a).natDegree ≤ d)
    (hc : ∀ s, Continuous fun a ↦ (p a).eval s)
    (hz : ∀ a, ∃ᶠ z in 𝓝 a ×ˢ (atTop : Filter F), (p z.1).eval z.2 = 0) :
    ∀ a, p a = 0 := by
  have drop (k : ℕ) (hk : ∀ a, (p a).natDegree ≤ k) (a : Y) :
      (p a).degree < (k : WithBot ℕ) := by
    let Z := {z : Y × F | (p z.1).eval z.2 = 0}
    let l := (𝓝 a ×ˢ (atTop : Filter F)) ⊓ 𝓟 Z
    have : l.NeBot := frequently_mem_iff_neBot.mp (hz a)
    have ht : Tendsto Prod.snd l atTop := tendsto_snd.mono_left inf_le_left
    have hf : Tendsto Prod.fst l (𝓝 a) := tendsto_fst.mono_left inf_le_left
    exact degree_lt_of_tendsto_of_escaping_root (p := fun z : Y × F ↦ p z.1)
      (t := Prod.snd) (.of_forall fun z ↦ hk z.1) (fun s ↦ ((hc s).tendsto a).comp hf)
      ht.inv_tendsto_atTop (ht.eventually_ne_atTop 0)
      (mem_inf_of_right (mem_principal_self Z))
  induction d with
  | zero =>
    intro a
    ext i
    rw [coeff_zero]
    exact (degree_lt_iff_coeff_zero _ 0).mp (drop 0 hp a) i (Nat.zero_le _)
  | succ d ih =>
    exact ih fun a ↦ mem_degreeLT_succ_iff_natDegree_le.mp (mem_degreeLT.mpr (drop _ hp a))

end TauCeti
