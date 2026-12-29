/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Maps

/-! # Evaluation at `1` over a semiring with trivial additive units

Over a semiring `K` in which a sum vanishes only when every summand does
(`Subsingleton (AddUnits K)`), such as `ℕ`, `ℚ≥0` or the Boolean semifield, the value of a
polynomial at `1`, the sum of its coefficients, vanishes only for the zero polynomial
(`Polynomial.eval_one_eq_zero_iff`). So evaluation at `1` has trivial kernel ideal
(`Polynomial.ker_evalRingHom_one`), although it is not injective for nontrivial `K`.
-/

public section

namespace Polynomial

variable {K : Type*}

/-- Over a semiring in which a sum vanishes only when every summand does, a polynomial vanishes
at `1` only if it is zero: its value at `1` is the sum of its coefficients. -/
@[simp] theorem eval_one_eq_zero_iff [Semiring K] [Subsingleton (AddUnits K)] {p : K[X]} :
    p.eval 1 = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ eval_zero⟩
  rw [eval_eq_sum, Polynomial.sum_def] at h
  simp only [one_pow, mul_one, Finset.sum_eq_zero_iff, mem_support_iff] at h
  ext n
  rw [coeff_zero]
  exact _root_.not_imp_self.mp (h n)

section CommSemiring

variable [CommSemiring K] [Subsingleton (AddUnits K)]

/-- Over a semiring in which a sum vanishes only when every summand does, evaluation at `1` has
trivial kernel ideal, although for nontrivial `K` it is not injective, since it identifies `X`
with `1`. -/
@[simp] theorem ker_evalRingHom_one : RingHom.ker (evalRingHom (1 : K)) = ⊥ :=
  eq_bot_iff.mpr fun _ hp ↦ (Submodule.mem_bot K).mpr
    (eval_one_eq_zero_iff.mp (RingHom.mem_ker.mp hp))

/-- Over a semiring in which a sum vanishes only when every summand does, the preimage of `⊥`
under evaluation at `1` is `⊥`. -/
@[simp] theorem comap_evalRingHom_one_bot : (⊥ : Ideal K).comap (evalRingHom (1 : K)) = ⊥ := by
  rw [← RingHom.ker_eq_comap_bot, ker_evalRingHom_one]

end CommSemiring

end Polynomial
