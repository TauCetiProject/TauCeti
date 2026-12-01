/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GridPath.PeriodTransfer
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The bound and modulus of the full period transfer

In the transfer between the two grids of theta lifts, the bound per turn is a fixed power
of the cardinality of a finite residue ring. A turn's exchange scalar has a prescribed
modulus up to a power of the norm of the twist modulus and a constant independent of the
twist. The full transfer preserves this form, with one modulus factor per square.

This is the product computation in `New.Data.exists_transfersPeriods_first_last` of
[lsernau/grh-lean, `New/Determinant/AuxiliaryForms/DiagonalTurns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DiagonalTurns.lean
-/

public section

open Finset

namespace TauCeti.ThetaLift

/-- Suppose a turn at `s` changes the datum bound by a factor `B(t)^n`, and its scalar
`c(s,t)` has squared norm `C(s) * q(t)^e(s) * R(s,t)^2`. Then the full transfer changes
the bound by a factor `B(t)^(n * m²)`. Its scalar has squared norm of the same form:
the constants and the moduli `R(s,t)` multiply, and the exponents of the twist norm `q(t)`
add. Both `B` and `q` can vary with the twist, and are independent of the square. -/
theorem exists_transfersPeriods_first_last {m : ℕ} {T G 𝕜 : Type*} {X : T → Type*}
    [SeminormedCommRing 𝕜] [NormMulClass 𝕜] [NormOneClass 𝕜]
    {D : TwoGridPath m → (T → ℕ) → Type*}
    (P : ∀ Γ {N}, D Γ N → G → ∀ t, X t → 𝕜) (B : T → ℕ) (n : ℕ) (q : T → ℝˣ)
    (R : ℕ × ℕ → T → ℝ) (c : ℕ × ℕ → T → 𝕜ˣ) (C : ℕ × ℕ → ℝ) (e : ℕ × ℕ → ℤ)
    (h : ∀ {Γ Γ' s}, TwoGridPath.Turn Γ s Γ' →
      TwoGridPath.TransfersPeriods P Γ Γ' (B ^ n) (c s))
    (hmod : ∀ s ∈ range m ×ˢ range m, ∀ t, ‖(c s t : 𝕜)‖ ^ 2 = C s * (q t : ℝ) ^ e s * R s t ^ 2) :
    ∃ c' : T → 𝕜ˣ, TwoGridPath.TransfersPeriods P (TwoGridPath.first m) (TwoGridPath.last m)
      (B ^ (n * (m * m))) c' ∧ ∃ (C' : ℝ) (e' : ℤ), ∀ t,
        ‖(c' t : 𝕜)‖ ^ 2 = C' * (q t : ℝ) ^ e' * (∏ s ∈ range m ×ˢ range m, R s t) ^ 2 := by
  let S := range m ×ˢ range m
  refine ⟨∏ s ∈ S, c s, ?_, ∏ s ∈ S, C s, ∑ s ∈ S, e s, fun t ↦ ?_⟩
  · rw [pow_mul]
    exact TwoGridPath.transfersPeriods_first_last_pow (B ^ n) c h
  have hpow : (∏ s ∈ S, (q t : ℝ) ^ e s) = (q t : ℝ) ^ (∑ s ∈ S, e s) := by
    let f := (Units.coeHom ℝ).comp (zpowersHom ℝˣ (q t))
    simpa only [f, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply,
      Units.val_zpow_eq_zpow_val, ← ofAdd_sum, toAdd_ofAdd] using
        (map_prod f (fun s ↦ Multiplicative.ofAdd (e s)) S).symm
  calc
    _ = ∏ s ∈ S, ‖(c s t : 𝕜)‖ ^ 2 := by
      have hcoe : (↑(∏ s ∈ S, c s t) : 𝕜) = ∏ s ∈ S, (c s t : 𝕜) :=
        map_prod (Units.coeHom 𝕜) (fun s ↦ c s t) S
      rw [Finset.prod_apply, hcoe, norm_prod, prod_pow]
    _ = ∏ s ∈ S, C s * (q t : ℝ) ^ e s * R s t ^ 2 :=
      prod_congr rfl fun s hs ↦ hmod s hs t
    _ = _ := by rw [prod_mul_distrib, prod_mul_distrib, hpow, prod_pow]

end TauCeti.ThetaLift
