/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
public import TauCeti.Probability.Martingale.TypeCotype

/-!
# Jump norms of finite Paley–Walsh paths

The jump norm of a stopped zero-start Paley–Walsh path is exactly the finite `ℓˢ` norm
of its predictable amplitudes along the path. In particular deterministic amplitudes give
a constant jump norm, allowing martingale type and cotype tests to recover Rademacher
moment estimates with the same constant.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The jump norm of a stopped Paley–Walsh path starting at zero is the finite `ℓˢ`
norm of its predictable amplitudes along that path. -/
theorem jumpNorm_paleyWalshProcess_min
    {Ω E : Type*} [SeminormedAddCommGroup E] (r : ℕ → Ω → Bool)
    (v : (k : ℕ) → (Fin k → Bool) → E) (n : ℕ) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    jumpNorm (fun j : ℕ ↦ paleyWalshProcess r (0 : E) v ((min j n : ℕ) : ℤ)) n s ω =
      ENNReal.ofReal ‖WithLp.toLp (.ofReal s)
        (fun i : Fin n ↦ v i (bitPrefix r i ω))‖ := by
  rw [jumpNorm_def, PiLp.norm_eq_sum (by rwa [ENNReal.toReal_ofReal hs.le]),
    ENNReal.toReal_ofReal hs.le]
  simp only [Nat.zero_min, Nat.cast_zero]
  rw [paleyWalshProcess_of_nonpos (r := r) (x := (0 : E)) (v := v) (j := 0) le_rfl ω]
  simp only [eNorm_zero, ENNReal.zero_rpow_of_pos hs, zero_add]
  rw [← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.min_eq_left (by omega : i.val + 1 ≤ n), Nat.min_eq_left i.isLt.le,
    Nat.cast_add_one, ← ofReal_norm, norm_paleyWalshProcess_sub,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]

end TauCeti
