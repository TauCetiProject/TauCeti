/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Pointclass.Analytical.Cantor
import TauCeti.Computability.Pointclass.Analytical.Discrete
import TauCeti.Computability.Pointclass.Analytical.Universal

/-!
# Examples for lightface analytical pointclasses

Basic checks on `TauCeti.IsSigma11`, `TauCeti.IsPi11`, `TauCeti.IsDelta11`, and the Cantor-space
collapse `TauCeti.isSigma11Cantor_iff`:

* the halting set `(∅ : Set ℕ).jump` is `Δ¹₁` (since it is `Σ⁰₁`), and its complement is
  representable by `IsSigma11Cantor`;
* the halting set itself is not representable by `IsSigma11Cantor`, confirming that Cantor-space
  witnesses collapse to `Π⁰₁`;
* the diagonal complement of the universal `Σ¹₁` set is `Π¹₁` and not `Σ¹₁`.
-/

namespace TauCeti.AnalyticalPointclassExamples

/-- The halting set is `Δ¹₁`. -/
example : IsDelta11 (· ∈ (∅ : Set ℕ).jump) :=
  ArithmeticalHierarchy.isSigma_one_jump.isDelta11

/-- The halting set is not in `IsSigma11Cantor`, because it is not `Π⁰₁`. -/
example : ¬ IsSigma11Cantor (· ∈ (∅ : Set ℕ).jump) := by
  rw [isSigma11Cantor_iff]
  simpa using ArithmeticalHierarchy.not_isPi_succ_iterate_jump (Z := ∅) (n := 0)

/-- The complement of the halting set is in `IsSigma11Cantor`, because it is `Π⁰₁`. -/
example : IsSigma11Cantor (· ∈ (∅ : Set ℕ).jumpᶜ) :=
  (isSigma11Cantor_iff _).2 ArithmeticalHierarchy.isPi_one_compl_jump

/-- The diagonal complement of the universal `Σ¹₁` set separates `Π¹₁` from `Σ¹₁`. -/
example :
    IsPi11 (fun n => ¬ universalSigma11Nat (n, n)) ∧
      ¬ IsSigma11 (fun n => ¬ universalSigma11Nat (n, n)) :=
  ⟨isPi11_diag_not_universalSigma11Nat, not_isSigma11_diag_not_universalSigma11Nat⟩

end TauCeti.AnalyticalPointclassExamples
