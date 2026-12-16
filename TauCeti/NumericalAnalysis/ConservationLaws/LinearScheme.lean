/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Order
public import TauCeti.NumericalAnalysis.ConservationLaws.TVDScheme
import TauCeti.NumericalAnalysis.ConservationLaws.OrderBarrier

/-!
# Linear schemes and Godunov's theorem

A linear scheme on grid functions `v : ℤ → R` is the operator `v ↦ (j ↦ ∑ₖ c k * v (j + k))` with
finitely supported coefficients `c`. For real coefficients, the scheme preserves the monotonicity
of grid functions exactly when all coefficients are nonnegative, that is, when it is monotone.
Together with the order barrier for nonnegative stencils, this gives **Godunov's theorem**: a
linear monotonicity preserving scheme whose moments of order `0`, `1` and `2` are those of the
translation by `ν` cells, as second-order accuracy for linear advection requires, is that
translation, and `ν` is an integer.

## Main definitions

* `TauCeti.linearScheme c`: the linear scheme with coefficients `c`.

## Main results

* `TauCeti.monotone_linearScheme`: a linear scheme with nonnegative coefficients is monotone.
* `TauCeti.nonneg_of_isMonotonicityPreservingOn_linearScheme`: the coefficients of a monotonicity
  preserving linear scheme are nonnegative.
* `TauCeti.isMonotonicityPreservingOn_linearScheme_iff`: a linear scheme preserves monotonicity on
  the data with values in a set with at least two points exactly when its coefficients are
  nonnegative.
* `TauCeti.exists_int_linearScheme_apply_eq_of_isMonotonicityPreservingOn`: Godunov's theorem.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, §I.7, pp. 118–119.
-/

public section

open Filter Set Topology

namespace TauCeti

section Basic

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- The linear scheme `v ↦ (j ↦ ∑ₖ c k * v (j + k))` with finitely supported coefficients `c`. -/
def linearScheme (c : ℤ →₀ R) (v : ℤ → R) (j : ℤ) : R := c.sum fun k a ↦ a * v (j + k)

/-- The defining formula of `linearScheme`. -/
theorem linearScheme_def (c : ℤ →₀ R) (v : ℤ → R) (j : ℤ) :
    linearScheme c v j = c.sum fun k a ↦ a * v (j + k) :=
  (rfl)

/-- The linear scheme with a single coefficient `a` at offset `k` is the translation by `k` cells
times `a`. -/
@[simp]
theorem linearScheme_single (k : ℤ) (a : R) (v : ℤ → R) (j : ℤ) :
    linearScheme (Finsupp.single k a) v j = a * v (j + k) := by
  rw [linearScheme_def, Finsupp.sum_single_index (zero_mul _)]

/-- A linear scheme multiplies constant grid functions by the sum of its coefficients. -/
@[simp]
theorem linearScheme_const (c : ℤ →₀ R) (u : R) (j : ℤ) :
    linearScheme c (fun _ ↦ u) j = (c.sum fun _ a ↦ a) * u := by
  rw [linearScheme_def, Finsupp.sum_mul]

/-- A linear scheme commutes with translation of the grid. -/
theorem linearScheme_shift (c : ℤ →₀ R) (v : ℤ → R) (j : ℤ) :
    linearScheme c (fun i ↦ v (i + 1)) j = linearScheme c v (j + 1) := by
  simp only [linearScheme_def, add_right_comm]

/-- A linear scheme with nonnegative coefficients is monotone. -/
theorem monotone_linearScheme {R : Type*} [NonUnitalNonAssocSemiring R] [Preorder R]
    [IsOrderedAddMonoid R] [PosMulMono R] {c : ℤ →₀ R} (hc : 0 ≤ c) :
    Monotone (linearScheme c) := by
  intro v w hvw j
  simp only [linearScheme_def, Finsupp.sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvw _) (hc k)

end Basic

/-- A linear scheme with nonnegative coefficients preserves monotonicity. -/
theorem isMonotonicityPreservingOn_linearScheme {c : ℤ →₀ ℝ} (hc : 0 ≤ c) (I : Set ℝ) :
    IsMonotonicityPreservingOn (linearScheme c) I := by
  -- `S v (j + 1)` is the value at `j` of `S` applied to the translate of `v`, and `S` is monotone.
  refine isMonotonicityPreservingOn_iff.2 fun v _ _ ↦
    ⟨fun hv ↦ monotone_int_of_le_succ fun j ↦ ?_, fun hv ↦ antitone_int_of_succ_le fun j ↦ ?_⟩ <;>
  rw [← linearScheme_shift] <;>
  exact monotone_linearScheme hc (fun i ↦ hv (Int.le_add_one le_rfl)) j

/-- **A monotonicity preserving linear scheme is monotone**: if a linear scheme preserves the
monotonicity of the data with values in a set `I` with at least two points, its coefficients are
nonnegative. -/
theorem nonneg_of_isMonotonicityPreservingOn_linearScheme (c : ℤ →₀ ℝ) {I : Set ℝ}
    (hI : I.Nontrivial) (h : IsMonotonicityPreservingOn (linearScheme c) I) (k : ℤ) :
    0 ≤ c k := by
  obtain ⟨a, ha, b, hb, hab⟩ := hI.exists_lt
  -- The scheme is applied to the step from `a` to `b` at the cell `k`.
  set v : ℤ → ℝ := fun j ↦ if k ≤ j then b else a with hvdef
  have hmono : Monotone v := fun i j hij ↦ by
    simp only [hvdef]
    split_ifs <;> first | exact le_rfl | exact hab.le | omega
  have hbot : Tendsto v atBot (𝓝 a) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_lt_atBot k] with j hj
    simp only [hvdef, hj.not_ge, ite_false]
  have htop : Tendsto v atTop (𝓝 b) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop k] with j hj
    simp only [hvdef, hj, ite_true]
  have hS := ((isMonotonicityPreservingOn_iff.1 h v
    (fun j ↦ by simp only [hvdef]; split_ifs <;> assumption)
    (by rw [gridTV_eq_of_monotone hmono hbot htop]; exact ENNReal.ofReal_ne_top)).1 hmono)
    (show (-1 : ℤ) ≤ 0 by norm_num)
  -- The increment of the image from the cell `-1` to the cell `0` is `c k * (b - a)`.
  have hinc : linearScheme c v 0 - linearScheme c v (-1) = c k * (b - a) := by
    rw [linearScheme_def, linearScheme_def, ← Finsupp.sum_sub]
    have hterm (i : ℤ) (x : ℝ) : x * v (0 + i) - x * v (-1 + i) =
        if k = i then x * (b - a) else 0 := by
      simp only [hvdef]
      split_ifs <;> first | omega | ring
    simp only [hterm]
    rw [Finsupp.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [Finsupp.notMem_support_iff.1 hk, zero_mul]
  exact nonneg_of_mul_nonneg_left (hinc ▸ sub_nonneg.2 hS) (sub_pos.2 hab)

/-- A linear scheme preserves the monotonicity of the data with values in a set with at least two
points exactly when its coefficients are nonnegative. -/
theorem isMonotonicityPreservingOn_linearScheme_iff {c : ℤ →₀ ℝ} {I : Set ℝ}
    (hI : I.Nontrivial) : IsMonotonicityPreservingOn (linearScheme c) I ↔ 0 ≤ c :=
  ⟨fun h k ↦ nonneg_of_isMonotonicityPreservingOn_linearScheme c hI h k,
    fun hc ↦ isMonotonicityPreservingOn_linearScheme hc I⟩

/-- **Godunov's theorem.** Let a linear scheme preserve the monotonicity of the data with values in
a set with at least two points, and let its coefficients have the moments `1`, `ν` and `ν ^ 2` of
order `0`, `1` and `2`, which are those of the translation `v ↦ v (· + ν)`. Then `ν` is an integer
and the scheme is the translation by `ν` cells. -/
theorem exists_int_linearScheme_apply_eq_of_isMonotonicityPreservingOn {c : ℤ →₀ ℝ} {I : Set ℝ}
    (hI : I.Nontrivial) (h : IsMonotonicityPreservingOn (linearScheme c) I) {ν : ℝ}
    (h0 : (c.sum fun _ a ↦ a) = 1) (h1 : (c.sum fun k a ↦ (k : ℝ) * a) = ν)
    (h2 : (c.sum fun k a ↦ (k : ℝ) ^ 2 * a) = ν ^ 2) :
    ∃ k : ℤ, (k : ℝ) = ν ∧ ∀ v j, linearScheme c v j = v (j + k) := by
  obtain ⟨k, hk, hkν, hck, hne⟩ := exists_int_eq_of_positive_stencil_secondMoment c.support c ν
    (fun k _ ↦ nonneg_of_isMonotonicityPreservingOn_linearScheme c hI h k) h0 h1 h2
  refine ⟨k, hkν, fun v j ↦ ?_⟩
  rw [linearScheme_def, Finsupp.sum, Finset.sum_eq_single_of_mem k hk fun i hi hik ↦ by
    rw [hne i hi hik, zero_mul], hck, one_mul]

end TauCeti
