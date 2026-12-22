/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.Probability.Martingale.Transform.Basic

/-!
# Scalar transforms of Paley–Walsh paths

A deterministic scalar transform of a Paley–Walsh path is again a Paley–Walsh path.
The initial coefficient acts on the initial value, and each succeeding coefficient acts
on the corresponding predictable amplitude. This identity connects finite cube tests
with the conditional-expectation operators on Bochner spaces.
-/

public section

namespace TauCeti

variable {Ω 𝕜 E : Type*} [AddCommGroup E] [DistribSMul 𝕜 E]

/-- A deterministic scalar transform multiplies the initial value and each predictable
amplitude by their respective coefficients. -/
theorem scalarTransform_paleyWalshProcess (r : ℕ → Ω → Bool) (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) (c : ℕ → 𝕜) (n : ℕ) :
    scalarTransform (fun k _ ↦ c k) (fun k : ℕ ↦ paleyWalshProcess r x v k) n =
      paleyWalshProcess r (c 0 • x) (fun k e ↦ c (k + 1) • v k e) n := by
  funext ω
  induction n with
  | zero => simp [scalarTransform_zero, paleyWalshProcess_of_nonpos]
  | succ n ih =>
    simp only [scalarTransform_succ, Nat.cast_add_one, paleyWalshProcess_natCast_add_one,
      add_sub_cancel_left, smul_ite, smul_neg, ih]

end TauCeti
