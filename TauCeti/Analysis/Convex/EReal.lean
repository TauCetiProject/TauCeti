/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Convexity and Jensen's inequality for extended-real functions

`TauCeti.sum_coe_mul_le_map_sum_smul` bounds a nonnegatively weighted sum of values of an
`EReal`-valued function concave along segments by its value at the corresponding convex
combination. This provides the finite-combination step in extended-real minimax arguments;
Mathlib's module-valued Jensen inequality does not apply to `EReal`.

`Convex.setOf_exists_le` shows that real vectors majorizing a family of convex extended-real
functions at a common point of a convex set form a convex set.
`TauCeti.convex_setOf_exists_le_ofReal` is the counterpart for functions with values in `[0, ∞]`.

`ConcaveOn.exists_le_coe_add_coe_mul` gives an affine majorant of a lower semicontinuous function
`[0, ∞] → [-∞, ∞]` which is real and concave on `(0, ∞)`. The majorant is valid at `0` and `∞` too,
where the function may be infinite.
-/

public section

open Set
open scoped ENNReal NNReal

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

/-- **An affine majorant of a concave function on `[0, ∞]`.** Let `U : [0, ∞] → [-∞, ∞]` be a
lower semicontinuous function given by a concave real function `g` on `(0, ∞)`. For every `t > 0`
there is an affine function `x ↦ a + c x` which is equal to `U` at `t` and is at least `U` on all of
`[0, ∞]`, including at `0` and at `∞`. The values of `U` at `0` and at `∞` may be smaller than its
limits there. -/
theorem ConcaveOn.exists_le_coe_add_coe_mul {U : ℝ≥0∞ → EReal} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Ioi 0) g) (hU : LowerSemicontinuous U)
    (hUg : ∀ x : ℝ, 0 < x → U (ENNReal.ofReal x) = g x) {t : ℝ} (ht : 0 < t) :
    ∃ a c : ℝ, g t = a + c * t ∧ ∀ x : ℝ≥0∞, U x ≤ a + c * x := by
  set c := derivWithin g (Ioi t) t
  refine ⟨g t - c * t, c, by ring, fun x ↦ ?_⟩
  -- The inequality is a closed condition on `x`, so it is enough to prove it on `(0, ∞)`.
  have hclosed : IsClosed {x : ℝ≥0∞ | U x ≤ ((g t - c * t : ℝ) : EReal) + c * x} := by
    have haff : Continuous fun x : ℝ≥0∞ ↦ ((g t - c * t : ℝ) : EReal) + c * x := by
      simp_rw [add_comm ((g t - c * t : ℝ) : EReal)]
      exact (EReal.continuous_add_coe _).comp
        ((EReal.continuous_coe_mul c).comp continuous_coe_ennreal_ereal)
    exact (lowerSemicontinuous_iff_isClosed_epigraph.1 hU).preimage (continuous_id.prodMk haff)
  refine closure_minimal (s := Ioo 0 ∞) (fun y hy ↦ ?_) hclosed ?_
  · have hy0 := ENNReal.toReal_pos hy.1.ne' hy.2.ne
    have h := hg.le_add_rightDeriv_mul_sub (x := t) (by rwa [interior_Ioi]) (mem_Ioi.2 hy0)
    rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hy.2.ne, hUg _ hy0, EReal.coe_ennreal_ofReal,
      max_eq_left hy0.le]
    norm_cast
    linarith
  · rw [closure_Ioo ENNReal.zero_ne_top]
    exact ⟨zero_le, le_top⟩

namespace TauCeti

/-- The nonnegative real vectors lying above the values of a family of convex functions with values
in `[0, ∞]`, at a common point of a set `s`, form a convex set. The condition `0 ≤ v` cannot be
dropped in general, since `ENNReal.ofReal` sends negative numbers to `0`. -/
theorem convex_setOf_exists_le_ofReal {E ι : Type*} [AddCommMonoid E] [SMul ℝ≥0 E] {s : Set E}
    {g : ι → E → ℝ≥0∞} (hg : ∀ i, ConvexOn ℝ≥0 s (g i)) :
    Convex ℝ {v : ι → ℝ | 0 ≤ v ∧ ∃ x ∈ s, ∀ i, g i x ≤ ENNReal.ofReal (v i)} := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact Set.subsingleton_of_subsingleton.convex
  rintro v ⟨hv, x, hx, hxv⟩ v' ⟨hv', y, hy, hyv'⟩ a b ha hb hab
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : a + b = 1 := by exact_mod_cast hab
  refine ⟨add_nonneg (smul_nonneg a.coe_nonneg hv) (smul_nonneg b.coe_nonneg hv'), a • x + b • y,
    (hg i₀).1 hx hy zero_le zero_le hab', fun i ↦ ?_⟩
  calc g i (a • x + b • y) ≤ a • g i x + b • g i y := (hg i).2 hx hy zero_le zero_le hab'
    _ ≤ a • ENNReal.ofReal (v i) + b • ENNReal.ofReal (v' i) := by
        gcongr
        exacts [hxv i, hyv' i]
    _ = ENNReal.ofReal (a * v i + b * v' i) := by
        rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (hv i)) (mul_nonneg b.coe_nonneg (hv' i)),
          ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg]
        simp [ENNReal.smul_def]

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
