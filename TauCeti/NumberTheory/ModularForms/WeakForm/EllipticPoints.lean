/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EllipticPoints
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Forced elliptic zeros for weak modular forms

A weak form of weight `k` on `Γ ≤ SL₂(ℤ)` vanishes at `i` if `S ∈ Γ` and `4 ∤ k`, and at
`ρ` if `S * T ∈ Γ` and `6 ∤ k`. Only the slash identity at the fixed point is used, so no
holomorphy or growth condition at the cusps matters. These results give only vanishing of the
value; at `ρ` they do not give vanishing of the derivative.

## Main results

* `TauCeti.IsWeakForm.apply_I_eq_zero_of_not_dvd`: vanishing at `i` when `S ∈ Γ` and
  `4 ∤ k`.
* `TauCeti.IsWeakForm.apply_ρ_eq_zero_of_not_dvd`: vanishing at `ρ` when `S * T ∈ Γ` and
  `6 ∤ k`.

## References

* The shared elliptic-point module cites J.-P. Serre, *A Course in Arithmetic*, VII.3.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open UpperHalfPlane (I)
open scoped MatrixGroups

namespace TauCeti.IsWeakForm

/-- A weak form whose group contains `S` vanishes at `i` unless `4 ∣ k`. -/
theorem apply_I_eq_zero_of_not_dvd {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hS : S ∈ Γ) (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 :=
  ModularForm.apply_I_eq_zero_of_slash_apply_eq (congrFun (hf.slash_eq S hS) I) hk

/-- A weak form whose group contains `S * T` vanishes at `ρ` unless `6 ∣ k`. -/
theorem apply_ρ_eq_zero_of_not_dvd {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (hST : S * T ∈ Γ) (hk : ¬ (6 : ℤ) ∣ k) : f ρ = 0 :=
  ModularForm.apply_ρ_eq_zero_of_slash_apply_eq (congrFun (hf.slash_eq (S * T) hST) ρ) hk

end TauCeti.IsWeakForm
