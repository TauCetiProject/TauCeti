/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Degree loss and recurrence of polynomials

For polynomials of bounded degree, pointwise convergence gives coefficient
convergence by interpolation. Reflection sends a nonzero root to its inverse.
If these inverses tend to zero, the leading term at the degree bound vanishes
in the limit. A recurrent family with a common zero thus consists of zero
polynomials. Each member may have its own return times.

This gives the polynomial step of the recurrence argument for algebraic support.
See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Polynomial
open scoped Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {d : ℕ}

section Interpolation

variable {F : Type*} [Field F] [Infinite F] [TopologicalSpace F] [IsTopologicalRing F]
  {p : ι → F[X]} {q : F[X]}

/-- A common degree bound turns pointwise convergence into convergence
of every coefficient over any infinite field with continuous ring operations. -/
theorem tendsto_coeff_of_tendsto_eval (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s))) (k : ℕ) :
    Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (q.coeff k)) := by
  let x := Infinite.natEmbedding F
  let s := Finset.range (max d q.natDegree + 1)
  have hdeg {r : F[X]} (hr : r.natDegree ≤ max d q.natDegree) : r.degree < s.card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hr)
  have hx : Set.InjOn x s := x.injective.injOn
  rw [← Lagrange.sum_coeff_basis_mul_eval hx (hdeg (r := q) (le_max_right _ _)) k]
  refine (tendsto_finsetSum s fun i _ ↦
    (hc (x i)).const_mul ((Lagrange.basis s x i).coeff k)).congr' ?_
  filter_upwards [hp] with i hi
  exact Lagrange.sum_coeff_basis_mul_eval hx (hdeg (r := p i) (hi.trans (le_max_left _ _))) k

/-- If the inverses of nonzero roots tend to zero, the limit has degree strictly below
the common bound. This also applies to fields without a real-valued norm. -/
theorem degree_lt_of_tendsto_of_escaping_root [T2Space F] [l.NeBot] {t : ι → F}
    (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto (fun i ↦ (t i)⁻¹) l (𝓝 0)) (ht₀ : ∀ᶠ i in l, t i ≠ 0)
    (hz : ∀ᶠ i in l, (p i).eval (t i) = 0) : q.degree < (d : WithBot ℕ) := by
  by_contra! h
  have hq := ne_zero_of_coe_le_degree h
  have hle := le_natDegree_of_coe_le_degree h
  let D := q.natDegree
  have he : Tendsto (fun i ↦ ∑ k ∈ Finset.range (D + 1),
      ((p i).reflect D).coeff k * (t i)⁻¹ ^ k) l
      (𝓝 (∑ k ∈ Finset.range (D + 1), (q.reflect D).coeff k * (0 : F) ^ k)) := by
    simp only [coeff_reflect]
    exact tendsto_finsetSum _ fun k _ ↦ (tendsto_coeff_of_tendsto_eval hp hc _).mul (ht.pow k)
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reflect_le_of_natDegree_le
    (p := q) le_rfl)), ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
    Nat.sub_zero] at he
  apply leadingCoeff_ne_zero.mpr hq
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [hp, ht₀, hz] with i hi hti hzi
  have hi' : (p i).natDegree ≤ D := hi.trans hle
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reflect_le_of_natDegree_le hi'))]
  exact (IsRoot.def.mp (((p i).isRoot_reflect_inv_iff hi' hti).mpr hzi)).symm

end Interpolation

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
    have ha := hz a
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd a))] at ha ⊢
    rw [eval_C] at ha
    rw [ha, map_zero]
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
    by_cases ha : p a = 0
    · simp [ha]
    rw [degree_eq_natDegree ha, Nat.cast_lt] at hh
    exact Nat.le_of_lt_succ hh

end TauCeti
