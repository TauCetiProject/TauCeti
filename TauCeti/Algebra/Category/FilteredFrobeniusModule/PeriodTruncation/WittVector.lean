/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodTruncation.Basic
public import TauCeti.RingTheory.Valuation.PeriodTruncation.WittVector
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Module

/-!
# Residue field action on Witt-vector period truncations

When the base ring of `v.periodTruncationModule p r` is `W(k)` with `k` perfect of characteristic
`p`, both the `W(k)`-action and the induced residue `k`-action `TauCeti.WittVector.residueModule` on
`v.periodTruncationModule` agree with multiplication by `v.residueToPeriodTruncation`.

## Main results

* `Valuation.periodTruncationModule_smul_eq` and `Valuation.periodTruncationModule_residue_smul`:
  compatibility of the `W(k)`- and `k`-actions on `v.periodTruncationModule` with
  `residueToPeriodTruncation`.
-/

public section

namespace Valuation

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- The `W(k)`-scalar action on `v.periodTruncationModule` agrees with multiplication by the image
under `residueToPeriodTruncation ∘ WittVector.constantCoeff`. -/
theorem periodTruncationModule_smul_eq (w : WittVector p k)
    (y : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (w • y) =
      v.residueToPeriodTruncation hp0 hp1 hr f (WittVector.constantCoeff w) *
        periodTruncationModuleEquiv hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f y := by
  rw [periodTruncationModule_smul, residueToPeriodTruncation_constantCoeff]

/-- The `k`-scalar action on `v.periodTruncationModule` via `TauCeti.WittVector.residueModule`
agrees with multiplication by `residueToPeriodTruncation`. -/
theorem periodTruncationModule_residue_smul (c : k)
    (y : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    let _ := TauCeti.WittVector.residueModule k
      (nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (c • y) =
      v.residueToPeriodTruncation hp0 hp1 hr f c *
        periodTruncationModuleEquiv hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f y := by
  intro _
  rw [TauCeti.WittVector.residueModule_smul, periodTruncationModule_smul_eq,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

end Valuation
