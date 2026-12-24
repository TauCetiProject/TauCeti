/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.ModularLambda.CuspForm

/-!
# Checks for the cusp forms `(λ - c) Δ` on `Γ(2)`

* `(λ - ½) Δ` is a nonzero cusp form of weight `12` on `Γ(2)` that changes sign under `S`.
* `λ` itself is not a cusp form, and not even bounded at the cusp `1 = (T S) ∞` of `Γ(2)`: its
  values there leave every bounded set. The vanishing of `(λ - c) Δ` at that cusp comes from `Δ`.
-/

public section

open UpperHalfPlane ModularGroup Filter
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.ModularLambdaCuspForm

/-- `(λ - ½) Δ` is a nonzero cusp form on `Γ(2)` changed in sign by `S`. -/
example : TauCeti.ModularForm.modularLambdaSubMulDiscriminant (1 / 2) ≠ 0 ∧
    ⇑(TauCeti.ModularForm.modularLambdaSubMulDiscriminant (1 / 2)) ∣[(12 : ℤ)] S =
      -⇑(TauCeti.ModularForm.modularLambdaSubMulDiscriminant (1 / 2)) :=
  ⟨TauCeti.ModularForm.modularLambdaSubMulDiscriminant_ne_zero _,
    TauCeti.ModularForm.modularLambdaSubMulDiscriminant_slash_S⟩

/-- `λ` is unbounded at the cusp `(T S) ∞ = 1` of `Γ(2)`, so it is not a cusp form there; the
product `λ Δ` is. -/
example : Tendsto (fun τ : ℍ ↦ TauCeti.ModularForm.modularLambda ↑((T * S) • τ)) atImInfty
      (Bornology.cobounded ℂ) ∧
    ⇑(TauCeti.ModularForm.modularLambdaSubMulDiscriminant 0) =
      (fun τ : ℍ ↦ TauCeti.ModularForm.modularLambda τ) * ModularForm.discriminant := by
  refine ⟨TauCeti.ModularForm.tendsto_modularLambda_smul_cobounded (by decide) (by decide), ?_⟩
  rw [TauCeti.ModularForm.coe_modularLambdaSubMulDiscriminant]
  simp

end TauCeti.Examples.ModularLambdaCuspForm
