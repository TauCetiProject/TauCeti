/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.ZetaPseudomeasure

/-!
# The Kubota–Leopoldt zeta pseudomeasure in the completed group algebra

We transport the clearing equation for `AbstractMeasure.kubotaLeopoldtPseudomeasure` to the
total quotient ring of the completed group algebra.
-/

public noncomputable section

open scoped AbstractMeasure
open AbstractMeasure PadicInt

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

local notation "Λ" => completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ

/-- Under the canonical identification with the completed group algebra, clearing the zeta
pseudomeasure by `[u] - 1` gives the completed group algebra image of the intrinsic numerator. -/
theorem _root_.Units.algebraMap_completedGroupAlgebraOf_sub_one_mul_kubotaLeopoldtPseudomeasure
    (u : ℤ_[p]ˣ) :
    let f : Λ →+* FractionRing Λ := algebraMap Λ (FractionRing Λ)
    let e : FractionRing D(ℤ_[p]ˣ, ℤ_[p]) ≃+* FractionRing Λ :=
      IsFractionRing.ringEquivOfRingEquiv (A := D(ℤ_[p]ˣ, ℤ_[p])) (B := Λ)
        (K := FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (L := FractionRing Λ)
        (completedGroupAlgebraEquiv (Γ := ℤ_[p]ˣ) (p := p)).toRingEquiv
    f (completedGroupAlgebra.of ℤ_[p] ℤ_[p]ˣ u - 1) * e (kubotaLeopoldtPseudomeasure p) =
      f (toCompletedGroupAlgebra u.padicIntrinsicNumerator) := by
  intro f e
  simpa only [e, f, map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_sub, map_one,
    AlgEquiv.coe_toRingEquiv, completedGroupAlgebraEquiv_apply, toCompletedGroupAlgebra_dirac] using
    congrArg e (algebraMap_dirac_sub_one_mul_kubotaLeopoldtPseudomeasure u)

end TauCeti
