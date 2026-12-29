/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.LinearAlgebra.Dual.Transfer
import TauCeti.RingTheory.DedekindDomain.Different.DualFamily

/-!
# The inverse different of a number field

The inverse different `𝔇_K⁻¹` of a number field `K`, the trace dual of `𝓞 K`, has absolute norm
`|D_K|⁻¹`, since the different `𝔇_K` has norm `|D_K|` (Mathlib's
`NumberField.absNorm_differentIdeal`).

As a fractional ideal it is written `FractionalIdeal.dual ℤ ℚ 1`. For use as a coefficient module it
is also given a name as an `𝓞 K`-submodule of `K`. The trace is an integral functional on it, and
this functional represents the `ℤ`-linear forms on `𝓞 K`.

## Main declarations

* `TauCeti.NumberField.inverseDifferent`: the inverse different as an `𝓞 K`-submodule of `K`, with
  `TauCeti.NumberField.mem_inverseDifferent_iff`: it is the trace dual of `𝓞 K`.
* `TauCeti.NumberField.traceInverseDifferent`: the trace as a functional `𝔇_K⁻¹ → ℤ`, and
  `TauCeti.NumberField.bijective_smulPairing_traceInverseDifferent`: it represents the `ℤ`-linear
  forms on `𝓞 K`.
* `NumberField.absNorm_dual_one`: `N(𝔇_K⁻¹) = |D_K|⁻¹`.
* `NumberField.absNorm_dual`: the trace dual `I^∨ = 𝔇_K⁻¹ I⁻¹` of a fractional ideal `I` has
  absolute norm `(|D_K| N(I))⁻¹`.

## Provenance

`NumberField.absNorm_dual_one` is factored out of the proof of
`TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele`, which is ported from
`New.exists_isAddFundamentalDomain_realAdele` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section

open scoped NumberField nonZeroDivisors

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different of a number field `K`, the trace dual of `𝓞 K`, has absolute norm
`|D_K|⁻¹`. -/
theorem absNorm_dual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      (|discr K| : ℚ)⁻¹ := by
  rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)),
    ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K), map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K (𝓞 K)]
  simp

/-- The trace dual `I^∨ = 𝔇_K⁻¹ I⁻¹` of a fractional ideal `I` of a number field `K` has absolute
norm `(|D_K| N(I))⁻¹`. Both sides are `0` for `I = 0`. -/
@[simp]
theorem absNorm_dual (I : FractionalIdeal (𝓞 K)⁰ K) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ I) =
      (|discr K| * FractionalIdeal.absNorm I : ℚ)⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv, map_mul, absNorm_dual_one, map_inv₀, mul_inv, Int.cast_abs]

end NumberField

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The inverse different `𝔇_K⁻¹ = dual ℤ ℚ 1` of a number field `K`, as an `𝓞 K`-submodule
of `K`. -/
noncomputable abbrev inverseDifferent : Submodule (𝓞 K) K :=
  (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K)

variable {K} in
/-- The inverse different of a number field `K` is the trace dual of `𝓞 K`. -/
theorem mem_inverseDifferent_iff {x : K} :
    x ∈ inverseDifferent K ↔ x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 K) K) := by
  rw [inverseDifferent, FractionalIdeal.coeToSubmodule_dual_one]

/-- The trace of a number field `K` as an integral functional on the inverse different. -/
noncomputable def traceInverseDifferent : inverseDifferent K →ₗ[ℤ] ℤ :=
  traceDualTrace ℤ ℚ ∘ₗ
    ((LinearEquiv.ofEq _ _ (FractionalIdeal.coeToSubmodule_dual_one ℤ ℚ K (𝓞 K))).restrictScalars
      ℤ).toLinearMap

variable {K} in
@[simp]
theorem coe_traceInverseDifferent (x : inverseDifferent K) :
    (traceInverseDifferent K x : ℚ) = Algebra.trace ℚ K x := by
  rw [← eq_intCast (algebraMap ℤ ℚ), traceInverseDifferent, LinearMap.comp_apply,
    algebraMap_traceDualTrace, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
    LinearEquiv.coe_ofEq_apply]

/-- The pairing `x ↦ (a ↦ Tr(a x))` identifies the inverse different of a number field with the
`ℤ`-linear forms on the ring of integers. -/
theorem bijective_smulPairing_traceInverseDifferent :
    Function.Bijective ((traceInverseDifferent K).smulPairing (𝓞 K)) := by
  let e := LinearEquiv.ofEq _ _ (FractionalIdeal.coeToSubmodule_dual_one ℤ ℚ K (𝓞 K))
  have h : ((traceInverseDifferent K).smulPairing (𝓞 K) : inverseDifferent K → 𝓞 K →ₗ[ℤ] ℤ) =
      (traceDualTrace ℤ ℚ).smulPairing (𝓞 K) ∘ e :=
    funext fun x ↦ LinearMap.ext fun a ↦ by
      rw [Function.comp_apply, LinearMap.smulPairing_apply, LinearMap.smulPairing_apply,
        ← map_smul]
      -- `traceInverseDifferent K` is defined as `traceDualTrace ℤ ℚ ∘ e`.
      rfl
  rw [h]
  exact (bijective_smulPairing_traceDualTrace ℤ ℚ).comp e.bijective

variable {K} in
/-- An element of the inverse different is determined by the traces of its multiples. -/
theorem inverseDifferent_ext {x y : inverseDifferent K}
    (h : ∀ a : 𝓞 K, traceInverseDifferent K (a • x) = traceInverseDifferent K (a • y)) : x = y :=
  (bijective_smulPairing_traceInverseDifferent K).1 (LinearMap.ext fun a ↦ by simpa using h a)

end TauCeti.NumberField
