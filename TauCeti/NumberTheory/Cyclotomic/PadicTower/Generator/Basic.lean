/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic

/-!
# Successive-generator condition for the p-adic cyclotomic tower

The successive-generator condition describes the powers of an automorphism that fix each
cyclotomic level but move the root of the next. It supplies the common hypothesis for
the arithmetic existence theorem and the normalized-trace estimates.
-/

public section

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime]

local notation "Ω" => PadicAlgCl p

/-- The successive-generator condition: for every `k`, `σ ^ p ^ k` fixes the root
at level `n + k` and moves the root at level `n + k + 1`. -/
abbrev IsSuccessiveGenerator (n : ℕ) (σ : Ω ≃ₐ[ℚ_[p]] Ω) : Prop :=
  ∀ k, (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k)) =
      compatibleCyclotomicRoot p Ω (n + k) ∧
    (σ ^ p ^ k) (compatibleCyclotomicRoot p Ω (n + k + 1)) ≠
      compatibleCyclotomicRoot p Ω (n + k + 1)

/-- A successive generator at level `n` fixes the root of that level. -/
theorem IsSuccessiveGenerator.apply_compatibleCyclotomicRoot_eq_self
    {n : ℕ} {σ : Ω ≃ₐ[ℚ_[p]] Ω} (hσ : IsSuccessiveGenerator p n σ) :
    σ (compatibleCyclotomicRoot p Ω n) = compatibleCyclotomicRoot p Ω n := by
  simpa using (hσ 0).1

end TauCeti.padicCyclotomicField
