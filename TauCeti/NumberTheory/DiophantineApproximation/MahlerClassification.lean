/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.LinearFormExponent

/-!
# Mahler classification: U-numbers

`TauCeti.IsUNumber` means that some Mahler exponent is infinite.
`Liouville.isUNumber` uses the degree-one case of
`TauCeti.mahlerExponent` and the linear-form criterion
`TauCeti.linearFormExponent_eq_top_iff`.
-/

public section

namespace TauCeti

/-- A real number is a Mahler U-number if `mahlerExponent n ξ` is infinite for some `n`.
See Bugeaud, *Approximation by Algebraic Numbers*, Chapter 3. -/
def IsUNumber (ξ : ℝ) : Prop :=
  ∃ n : ℕ, mahlerExponent n ξ = ⊤

/-- Membership in the Mahler class `IsUNumber` is equivalent to having an infinite exponent. -/
@[simp]
theorem isUNumber_iff {ξ : ℝ} : IsUNumber ξ ↔ ∃ n : ℕ, mahlerExponent n ξ = ⊤ :=
  Iff.rfl

/-- The Mahler exponent in degree one of a `Liouville` number is infinite. -/
theorem Liouville.mahlerExponent_one_eq_top {ξ : ℝ} (h : Liouville ξ) : mahlerExponent 1 ξ = ⊤ := by
  have hpowers : (fun j : Fin 1 ↦ ξ ^ (j.val + 1)) = ![ξ] := by
    ext j
    fin_cases j
    simp
  have hexponent : linearFormExponent ![ξ] = ⊤ :=
    (linearFormExponent_eq_top_iff ξ).2 h
  rw [mahlerExponent_def, hpowers, hexponent]


/-- A `Liouville` number is a Mahler `IsUNumber`, witnessed by degree one. -/
theorem Liouville.isUNumber {ξ : ℝ} (h : Liouville ξ) : IsUNumber ξ := by
  exact isUNumber_iff.2 ⟨1, Liouville.mahlerExponent_one_eq_top h⟩

end TauCeti
