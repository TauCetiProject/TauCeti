/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul
public import TauCeti.NumericalAnalysis.ConservationLaws.TVDScheme
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Linear schemes and monotonicity

A linear scheme on grid functions `v : ℤ → R` is the operator `v ↦ (j ↦ ∑ₖ c k * v (j + k))` with
finitely supported coefficients `c`. For real coefficients and an admissible set with at least two
points, the scheme preserves monotonicity for admissible data of finite total variation exactly
when all coefficients are nonnegative. The module `OrderBarrier` combines this characterization
with `TauCeti.exists_int_eq_of_positive_stencil_secondMoment`, adapted from B. Braams's
[lean-NASC](https://github.com/bjbraams/lean-NASC), to prove Godunov's theorem.

## Main definitions

* `TauCeti.linearScheme c`: the linear scheme with coefficients `c`.

## Main results

* `TauCeti.linearScheme_pi_single`: the impulse response, `c (m - j) * a` in cell `j` for the
  impulse `Pi.single m a`.
* `TauCeti.monotone_linearScheme`: a linear scheme with nonnegative coefficients is monotone.
* `TauCeti.nonneg_of_isMonotonicityPreservingOn_linearScheme`: preservation of monotonicity for
  data of finite total variation taking values in a set with at least two points forces every
  coefficient to be nonnegative.
* `TauCeti.isMonotonicityPreservingOn_linearScheme_iff`: the equivalence under these hypotheses.

## References

* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer, 2003, §I.7, pp. 118–119.
-/

public section

open Filter Set Topology

namespace TauCeti

section Basic

variable {R : Type*}

/-- The linear scheme `v ↦ (j ↦ ∑ₖ c k * v (j + k))` with finitely supported coefficients `c`. -/
def linearScheme [AddCommMonoid R] [Mul R] (c : ℤ →₀ R) (v : ℤ → R) (j : ℤ) : R :=
  c.sum fun k a ↦ a * v (j + k)

/-- The defining formula of `linearScheme`. -/
theorem linearScheme_def [AddCommMonoid R] [Mul R] (c : ℤ →₀ R) (v : ℤ → R) (j : ℤ) :
    linearScheme c v j = c.sum fun k a ↦ a * v (j + k) :=
  (rfl)

/-- The zero stencil produces the zero grid function. -/
@[simp]
theorem linearScheme_zero_left [AddCommMonoid R] [Mul R] (v : ℤ → R) :
    linearScheme 0 v = 0 := by
  funext j
  simp [linearScheme_def]

/-- Every stencil sends zero data to zero. -/
@[simp]
theorem linearScheme_zero_right [NonUnitalNonAssocSemiring R] (c : ℤ →₀ R) :
    linearScheme c 0 = 0 := by
  funext j
  simp [linearScheme_def]

/-- Adding stencils adds their outputs. -/
@[simp]
theorem linearScheme_add_left [NonUnitalNonAssocSemiring R] (c d : ℤ →₀ R) (v : ℤ → R) :
    linearScheme (c + d) v = linearScheme c v + linearScheme d v := by
  funext j
  simp only [linearScheme_def, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- A linear scheme distributes over addition of grid functions. -/
@[simp]
theorem linearScheme_add_right [NonUnitalNonAssocSemiring R] (c : ℤ →₀ R) (v w : ℤ → R) :
    linearScheme c (v + w) = linearScheme c v + linearScheme c w := by
  funext j
  simp only [linearScheme_def, Pi.add_apply, mul_add, Finsupp.sum_add]

/-- Scaling the stencil scales the output on the left. -/
@[simp]
theorem linearScheme_smul_left [NonUnitalSemiring R] (a : R) (c : ℤ →₀ R) (v : ℤ → R) :
    linearScheme (a • c) v = a • linearScheme c v := by
  funext j
  rw [linearScheme_def, Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
  simp only [linearScheme_def, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum, mul_assoc]

/-- Over a commutative semiring, scaling the input scales the output. -/
@[simp]
theorem linearScheme_smul_right [NonUnitalCommSemiring R] (a : R) (c : ℤ →₀ R) (v : ℤ → R) :
    linearScheme c (a • v) = a • linearScheme c v := by
  funext j
  simp only [linearScheme_def, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum, mul_left_comm]

/-- **Impulse response.** Applied to the impulse `Pi.single m a`, a linear scheme gives
`c (m - j) * a` in cell `j`. -/
@[simp]
theorem linearScheme_pi_single [NonUnitalNonAssocSemiring R] (c : ℤ →₀ R) (m : ℤ) (a : R)
    (j : ℤ) : linearScheme c (Pi.single m a) j = c (m - j) * a := by
  rw [linearScheme_def, Finsupp.sum_eq_single (m - j)]
  · rw [add_sub_cancel, Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne (by omega), mul_zero]
  · exact fun _ ↦ zero_mul _

/-- A single coefficient `a` at offset `k` multiplies the translated grid value on the left. -/
@[simp]
theorem linearScheme_single [NonUnitalNonAssocSemiring R] (k : ℤ) (a : R)
    (v : ℤ → R) (j : ℤ) :
    linearScheme (Finsupp.single k a) v j = a * v (j + k) := by
  rw [linearScheme_def, Finsupp.sum_single_index (zero_mul _)]

/-- For constant data, the sum of coefficients multiplies the constant value on the left. -/
@[simp]
theorem linearScheme_const [NonUnitalNonAssocSemiring R] (c : ℤ →₀ R) (u : R) (j : ℤ) :
    linearScheme c (fun _ ↦ u) j = (c.sum fun _ a ↦ a) * u := by
  rw [linearScheme_def, Finsupp.sum_mul]

/-- A linear scheme commutes with translation of the grid. -/
theorem linearScheme_shift [AddCommMonoid R] [Mul R] (c : ℤ →₀ R) (v : ℤ → R) (j m : ℤ) :
    linearScheme c (fun i ↦ v (i + m)) j = linearScheme c v (j + m) := by
  simp only [linearScheme_def, add_right_comm]

/-- A linear scheme with nonnegative coefficients is monotone. -/
theorem monotone_linearScheme [AddCommMonoid R] [Mul R] [Preorder R]
    [IsOrderedAddMonoid R] [PosMulMono R] {c : ℤ →₀ R} (hc : 0 ≤ c) :
    Monotone (linearScheme c) := by
  intro v w hvw j
  rw [linearScheme_def, linearScheme_def]
  exact Finsupp.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hvw _) (hc k)

open scoped ENNReal in
/-- A finite stencil preserves `ℓᵖ` membership for every exponent. -/
theorem memℓp_linearScheme [NormedRing R] {p : ℝ≥0∞}
    (c : ℤ →₀ R) {v : ℤ → R} (hv : Memℓp v p) : Memℓp (linearScheme c v) p := by
  rw [show linearScheme c v = _ from funext (linearScheme_def c v)]
  exact Memℓp.finsetSum c.support (f := fun k j => c k * v (j + k))
    fun k _ => (hv.comp_injective (add_left_injective k)).const_mul (c k)

end Basic

/-- A linear scheme with nonnegative coefficients preserves monotonicity. -/
theorem isMonotonicityPreservingOn_linearScheme {c : ℤ →₀ ℝ} (hc : 0 ≤ c) (I : Set ℝ) :
    IsMonotonicityPreservingOn (linearScheme c) I := by
  -- `S v (j + 1)` is the value at `j` of `S` applied to the translate of `v`, and `S` is monotone.
  refine isMonotonicityPreservingOn_iff.2 fun v _ _ ↦
    ⟨fun hv ↦ monotone_int_of_le_succ fun j ↦ ?_, fun hv ↦ antitone_int_of_succ_le fun j ↦ ?_⟩ <;>
  rw [← linearScheme_shift c v j 1] <;>
  exact monotone_linearScheme hc (fun i ↦ hv (Int.le_add_one le_rfl)) j

/-- **A monotonicity preserving linear scheme is monotone**: if a linear scheme preserves the
monotonicity of data of finite total variation with values in a set `I` with at least two points,
its coefficients are nonnegative. -/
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
  have hS : linearScheme c v (-1) ≤ linearScheme c v 0 :=
    (isMonotonicityPreservingOn_iff.1 h v
      (fun j ↦ by simp only [hvdef]; split_ifs <;> assumption)
      (by rw [gridTV_eq_of_monotone hmono hbot htop]; exact ENNReal.ofReal_ne_top)).1 hmono
      (by norm_num)
  -- The increment of the image from the cell `-1` to the cell `0` is `c k * (b - a)`.
  have hinc : linearScheme c v 0 - linearScheme c v (-1) = c k * (b - a) := by
    rw [linearScheme_def, linearScheme_def, ← Finsupp.sum_sub]
    have hterm (i : ℤ) (x : ℝ) : x * v (0 + i) - x * v (-1 + i) =
        if k = i then x * (b - a) else 0 := by
      simp only [hvdef]
      split_ifs <;> first | omega | ring
    simp only [hterm]
    rw [Finsupp.sum_eq_single k]
    · simp
    · exact fun i _ hi ↦ ite_eq_right hi.symm
    · simp
  exact nonneg_of_mul_nonneg_left (hinc ▸ sub_nonneg.2 hS) (sub_pos.2 hab)

/-- A linear scheme preserves the monotonicity of data of finite total variation with values in
a set with at least two points exactly when its coefficients are nonnegative. -/
theorem isMonotonicityPreservingOn_linearScheme_iff {c : ℤ →₀ ℝ} {I : Set ℝ}
    (hI : I.Nontrivial) : IsMonotonicityPreservingOn (linearScheme c) I ↔ 0 ≤ c :=
  ⟨fun h k ↦ nonneg_of_isMonotonicityPreservingOn_linearScheme c hI h k,
    fun hc ↦ isMonotonicityPreservingOn_linearScheme hc I⟩

end TauCeti
