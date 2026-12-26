/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Deterministic operator transforms of Paley–Walsh paths

A deterministic operator transform of a stopped finite binary path acts on its initial
value and on each amplitude separately. This identifies finite operator-transform tests
with the corresponding vector-valued cube tests, including nonzero initial values.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.2.
-/

public noncomputable section

open Finset

namespace TauCeti

variable {Ω 𝕜 H K : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- At the stopping horizon, a deterministic operator transform of a Paley–Walsh path
applies the initial operator to the initial value and the subsequent operators to the
corresponding amplitudes. The coefficient at time `k + 1` acts on amplitude `k`. -/
theorem martingaleTransform_paleyWalshProcess_min (r : ℕ → Ω → Bool) (x : H)
    (v : (k : ℕ) → (Fin k → Bool) → H) (T₀ : H →L[𝕜] K)
    (T : ℤ → H →L[𝕜] K) (n : ℕ) :
    martingaleTransform (fun _ ↦ T₀) (fun j _ ↦ T j) 0
      (fun j ↦ paleyWalshProcess r x v (min j.toNat n : ℕ)) n =
        paleyWalshProcess r (T₀ x) (fun k e ↦ T (k + 1) (v k e)) n := by
  ext ω
  rw [martingaleTransform_apply, sum_Ioc_zero_eq_sum_range]
  simp only [Int.toNat_zero, Nat.zero_min, Nat.cast_zero]
  rw [paleyWalshProcess_of_nonpos (r := r) (x := x) (v := v) le_rfl]
  conv_rhs => rw [paleyWalshProcess_apply, Int.toNat_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  simp only [Int.toNat_natCast_add_one, Int.toNat_natCast, add_sub_cancel_right,
    Nat.min_eq_left (Nat.succ_le_of_lt hkn), Nat.min_eq_left hkn.le,
    Nat.cast_add_one, paleyWalshProcess_natCast_add_one, add_sub_cancel_left]
  simpa only [paleyWalshIncrement_apply] using
    map_paleyWalshIncrement r (fun k _ ↦ T (k + 1)) v k ω

end TauCeti
