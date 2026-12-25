/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.EReal.BigOperators

/-!
# Convexity and Jensen's inequality for extended-real functions

`TauCeti.sum_coe_mul_le_map_sum_smul` bounds a nonnegatively weighted sum of values of an
`EReal`-valued function concave along segments by its value at the corresponding convex
combination. This provides the finite-combination step in extended-real minimax arguments;
Mathlib's module-valued Jensen inequality does not apply to `EReal`.

`Convex.setOf_exists_le` shows that real vectors majorizing a family of convex extended-real
functions at a common point of a convex set form a convex set.
-/

public section

/-- The real vectors lying above the values of a family of convex functions at a common point
of a convex set form a convex set. -/
theorem Convex.setOf_exists_le {W ι : Type*} [AddCommMonoid W] [SMul ℝ W] {K : Set W}
    (hK : Convex ℝ K) {g : ι → W → EReal}
    (hg : ∀ i, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      g i (a • y + b • z) ≤ a * g i y + b * g i z) :
    Convex ℝ {v : ι → ℝ | ∃ y ∈ K, ∀ i, g i y ≤ v i} := by
  refine convex_iff_forall_pos.2 ?_
  rintro v ⟨y, hy, hv⟩ v' ⟨z, hz, hv'⟩ a b ha hb hab
  refine ⟨a • y + b • z, hK hy hz ha.le hb.le hab, fun i ↦ ?_⟩
  calc g i (a • y + b • z) ≤ a * g i y + b * g i z := hg i y hy z hz a b ha hb hab
    _ ≤ a * (v i : EReal) + b * (v' i : EReal) := by
        gcongr
        exacts [hv i, hv' i]
    _ = ((a • v + b • v') i : ℝ) := by simp

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Jensen's inequality** for an `EReal`-valued function `g` that is concave along the segments
of a convex set `D`: for nonnegative weights `p i` summing to one and points `x i ∈ D`, the weighted
sum of the values is at most the value at the weighted sum of the points. -/
theorem sum_coe_mul_le_map_sum_smul {D : Set V} (hD : Convex ℝ D) {g : V → EReal}
    (hg : ∀ x ∈ D, ∀ z ∈ D, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a * g x + b * g z ≤ g (a • x + b • z))
    {ι : Type*} (s : Finset ι) {p : ι → ℝ} {x : ι → V} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : ∑ i ∈ s, p i = 1) (hx : ∀ i ∈ s, x i ∈ D) :
    ∑ i ∈ s, (p i : EReal) * g (x i) ≤ g (∑ i ∈ s, p i • x i) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.sum_insert hj] at hs
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hps (i : ι) (hi : i ∈ s) : 0 ≤ p i := hp i (Finset.mem_insert_of_mem hi)
    have hxs (i : ι) (hi : i ∈ s) : x i ∈ D := hx i (Finset.mem_insert_of_mem hi)
    by_cases hpj : p j = 0
    · simp only [hpj, EReal.coe_zero, zero_mul, zero_smul, zero_add]
      exact ih hps (by simpa [hpj] using hs) hxs
    by_cases hz : ∑ i ∈ s, p i = 0
    · have hpz := (Finset.sum_eq_zero_iff_of_nonneg hps).1 hz
      have hpj₁ : p j = 1 := by simpa [hz] using hs
      have hval : ∑ i ∈ s, (p i : EReal) * g (x i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hpz i hi]
      have harg : ∑ i ∈ s, p i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hpz i hi]
      simp [hpj₁, hval, harg]
    set t := ∑ i ∈ s, p i
    have ht : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg hps) (Ne.symm hz)
    have hq : ∑ i ∈ s, p i / t = 1 := by rw [← Finset.sum_div, div_self ht.ne']
    have hq₀ (i : ι) (hi : i ∈ s) : 0 ≤ p i / t := div_nonneg (hps i hi) ht.le
    have hx' : ∑ i ∈ s, (p i / t) • x i ∈ D :=
      hD.sum_mem hq₀ hq hxs
    have hsmul : ∑ i ∈ s, p i • x i = t • ∑ i ∈ s, (p i / t) • x i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ ht.ne']
    have hmul : ∑ i ∈ s, (p i : EReal) * g (x i) =
        (t : EReal) * ∑ i ∈ s, ((p i / t : ℝ) : EReal) * g (x i) := by
      rw [EReal.mul_sum_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht.le) (EReal.coe_ne_top t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← EReal.coe_mul, mul_div_cancel₀ _ ht.ne']
    calc (p j : EReal) * g (x j) + ∑ i ∈ s, (p i : EReal) * g (x i)
        ≤ (p j : EReal) * g (x j) + (t : EReal) * g (∑ i ∈ s, (p i / t) • x i) := by
          rw [hmul]
          gcongr
          exact ih hq₀ hq hxs
      _ ≤ g (p j • x j + t • ∑ i ∈ s, (p i / t) • x i) :=
          hg _ (hx j (Finset.mem_insert_self j s)) _ hx' _ _
            (lt_of_le_of_ne (hp j (Finset.mem_insert_self j s)) (Ne.symm hpj)) ht (by linarith)
      _ = g (p j • x j + ∑ i ∈ s, p i • x i) := by rw [hsmul]

end TauCeti
