/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import TauCeti.Topology.Instances.Matrix
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.LinearAlgebra.Matrix.Idempotent.Projection

/-!
# Scalar bounds on the range of a projection

Let `A = a.val * s`, where the powers of `a` lie in a compact set and `s` commutes with `A`.
Suppose `A` preserves the range of a nonzero projection `P` and `s` acts there by a positive
scalar `r`. The matrix `A * P + (1 - P)` extends this restriction of `A` by the identity
on the kernel of `P`. If its absolute determinant is at least one, then `1 ≤ r`.

`PolynomialPath.Restriction` uses this bound to prove `eventually_weight_ge_one`.
-/

public section

open Filter Set Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the absolute determinant on the range of a nonzero invariant projection is at
least one, a commuting scalar factor is at least one when the other factor has
relatively compact powers. -/
theorem one_le_scalar_of_compact_powers_of_one_le_abs_det {P A s : Matrix ι ι ℝ} {r : ℝ}
    (hp : IsIdempotentElem P) (hne : P ≠ 0) (hA : P * A * P = A * P)
    (a : GeneralLinearGroup ι ℝ) (ha : A = a.val * s) (hc : Commute s A)
    (hs : s * P = r • P) (hr : 0 < r) {K : Set (GeneralLinearGroup ι ℝ)}
    (hk : IsCompact K) (hk' : ∀ n : ℕ, a ^ n ∈ K)
    (hd : 1 ≤ |(A * P + (1 - P)).det|) : 1 ≤ r := by
  by_contra! h
  have hv (n : ℕ) : a.val ^ n ∈ Units.val '' K :=
    ⟨_, hk' n, Units.val_pow_eq_pow_val _ _⟩
  obtain ⟨x, _, φ, hφ, hlim⟩ := (hk.image Units.continuous_val).tendsto_subseq hv
  have hx : Tendsto (fun n ↦ a.val ^ φ n) atTop (𝓝 x) := hlim
  have ht : Tendsto (fun n ↦ (A * P + (1 - P)) ^ φ n) atTop (𝓝 (1 - P)) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h).comp hφ.tendsto_atTop
    have hmul := (hz.smul (hx.mul_const P)).add_const (1 - P)
    simpa only [hp.mul_add_one_sub_pow hA,
      TauCeti.pow_mul_eq_smul_pow_mul_of_commute ha hc hs, Function.comp_def, zero_smul,
      zero_add] using hmul
  have hdet : Continuous (fun B : Matrix ι ι ℝ ↦ |B.det|) :=
    continuous_id.matrix_det.abs
  have he : 1 ≤ |(1 - P).det| := by
    apply ge_of_tendsto ((hdet.tendsto _).comp ht)
    filter_upwards with n
    simp only [Function.comp_apply, Matrix.det_pow, abs_pow]
    exact one_le_pow₀ hd
  rw [det_one_sub_eq_zero_of_isIdempotentElem hp hne, abs_zero] at he
  exact zero_lt_one.not_ge he

end Matrix
