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

The weak-form adapters use the pointwise slash identities in
`TauCeti.NumberTheory.ModularForms.EllipticPoints`, shared with the bundled API.
The arguments are factored from `TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd` and
`TauCeti.ModularForm.apply_ρ_eq_zero_of_not_dvd`; those results and these adapters now
use the same raw-function lemmas.
The general statements require the relevant elliptic stabilizer to lie in the group.
Their weight-two specializations apply to arbitrary groups with that membership.

For PrincipalPartsOfVectorValuedModularForms §3.1's independent scalar j-derivative route,
the zero at `i` supplies the value-vanishing input for order at least one; the zero at `ρ`
is only the value-vanishing part of the required order-at-least-two result.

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

/-- A weight-two weak form whose group contains `S` vanishes at `i`. -/
theorem apply_I_eq_zero {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ 2 f) (hS : S ∈ Γ) : f I = 0 :=
  hf.apply_I_eq_zero_of_not_dvd hS (by norm_num)

/-- A weight-two weak form whose group contains `S * T` vanishes at `ρ`. -/
theorem apply_ρ_eq_zero {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ 2 f) (hST : S * T ∈ Γ) : f ρ = 0 :=
  hf.apply_ρ_eq_zero_of_not_dvd hST (by norm_num)

end TauCeti.IsWeakForm
