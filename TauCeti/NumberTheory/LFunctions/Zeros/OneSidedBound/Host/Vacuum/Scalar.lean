/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Vacuum.Root
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar

/-!
# The vacuum scalar of the host

The vacuum scalar `s₀` of the host is the principal `f`-th root of `√‖α‖ / υ(α)`, where `α` and
`υ` are the finite idele and splitting character of the host Weil data and `f` is the number of
infinite places of the host. Its `f`-th power is `χ_𝔸(α)⁻¹`. The finite idele `α` has norm
`(rd_E / √d)^f`, from the identity `j 𝔞 conj(𝔞) = 𝔇⁻¹` with `j = -1/√-d`. As every conjugate of
`χ_𝔸(α)` has absolute value `‖α‖^{-1/2}`, every conjugate of `s₀` has squared absolute value
`rd_E / √d`. This is the norm hypothesis on the Weil scalar of the Taylor scale
`TauCeti.OneSidedBound.Parameters.cmTaylorScale`.

## Main results

* `TauCeti.OneSidedBound.Parameters.norm_hostWeilData_α`: `‖α‖ = (rd_E / √d)^f`.
* `TauCeti.OneSidedBound.Parameters.hostVacuumScalar`: the vacuum scalar `s₀`.
* `TauCeti.OneSidedBound.Parameters.norm_map_hostVacuumScalar_sq`: `|σ s₀|² = rd_E / √d` for
  every ring endomorphism `σ` of `ℂ`.

## References

`New.Parameters.vacuumRoot`, `New.Parameters.ideleAbs_alpha_eq_prod` and
`New.Parameters.norm_gal_vacuumRoot` in `src/New/Derivatives/Field/WeilData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The norm of `α` is computed here from the
ideal identity of the Weil data instead of the different generator, and the conjugate norms come
from `TauCeti.WeilData.norm_map_finitePart_adelicChar` instead of a reciprocity law.
-/

public section

open NumberField IsDedekindDomain NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The host has degree twice its number of infinite places. -/
theorem finrank_hostField_eq_card_mul_two :
    Module.finrank ℚ (P.hostField s) = Fintype.card (InfinitePlace (P.hostField s)) * 2 := by
  simpa [IsTotallyComplex.mult_eq] using (InfinitePlace.sum_mult_eq (K := P.hostField s)).symm

/-- The element `j = -1/√-d` of the host Weil data has `|N(j)| = d^{-f}`, where `f` is the
number of infinite places of the host. -/
theorem abs_norm_hostWeilData_j :
    |Algebra.norm ℚ (P.hostWeilData s).j| =
      ((P.d : ℚ) ^ Fintype.card (InfinitePlace (P.hostField s)))⁻¹ := by
  have hj2 : (P.hostWeilData s).j ^ 2 = algebraMap ℚ (P.hostField s) (-(P.d : ℚ)⁻¹) := by
    rw [hostWeilData_j, neg_sq, inv_pow, hostSqrt_sq]
    simp
  have hn := congrArg (Algebra.norm ℚ) hj2
  rw [map_pow, Algebra.norm_algebraMap, finrank_hostField_eq_card_mul_two,
    Even.neg_pow (even_two.mul_left _)] at hn
  apply (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp
  rw [sq_abs, hn]
  ring

/-- The finite idele `α` of the host Weil data has norm `(rd_E / √d)^f`, where `f` is the number
of infinite places of the host. -/
theorem norm_hostWeilData_α :
    ‖((P.hostWeilData s).α : 𝔸ᶠ[P.hostField s])‖ =
      (rootDiscr (P.hostField s) / √(P.d : ℝ)) ^ Fintype.card (InfinitePlace (P.hostField s)) := by
  set f := Fintype.card (InfinitePlace (P.hostField s))
  have hd : (0 : ℝ) < P.d := by exact_mod_cast P.prime_d.pos
  have hg := (P.hostWeilData s).genIndex_α_sq_mul_abs_norm_j
  rw [P.abs_norm_hostWeilData_j s] at hg
  set g := genIndex (P.hostField s) ((P.hostWeilData s).α : 𝔸ᶠ[P.hostField s])
  have hgR : (g : ℝ) ^ 2 = (P.d : ℝ) ^ f / |(discr (P.hostField s) : ℝ)| := by
    have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hg
    push_cast at h
    calc (g : ℝ) ^ 2 = ((g : ℝ) ^ 2 * ((P.d : ℝ) ^ f)⁻¹) * (P.d : ℝ) ^ f := by field_simp
      _ = _ := by rw [h]; ring
  have hα : ‖((P.hostWeilData s).α : 𝔸ᶠ[P.hostField s])‖ = (g : ℝ)⁻¹ := by
    rw [genIndex_units_eq_inv_norm, inv_inv]
  have hn : (Module.finrank ℚ (P.hostField s) : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := P.hostField s)).ne'
  have hD : rootDiscr (P.hostField s) ^ (f * 2) = |(discr (P.hostField s) : ℝ)| := by
    rw [← finrank_hostField_eq_card_mul_two, rootDiscr_def, Int.cast_abs, ← Real.rpow_natCast,
      Real.rpow_inv_rpow (abs_nonneg _) hn]
  have hr : 0 ≤ rootDiscr (P.hostField s) := by rw [rootDiscr_def, Int.cast_abs]; positivity
  have hg0 : (0 : ℝ) ≤ g := by exact_mod_cast genIndex_nonneg _
  rw [hα]
  apply (pow_left_inj₀ (inv_nonneg.mpr hg0) (by positivity) two_ne_zero).mp
  rw [inv_pow, hgR, inv_div, ← pow_mul, div_pow, hD, mul_comm f 2, pow_mul, Real.sq_sqrt hd.le]

/-- **The vacuum scalar of the host**, the principal `f`-th root of `√‖α‖ / υ(α)` for the finite
idele `α` and splitting character `υ` of the host Weil data. -/
noncomputable def hostVacuumScalar : ℂ :=
  vacuumRoot ((P.hostWeilData s).υ.finitePart (P.hostWeilData s).α)
    ‖((P.hostWeilData s).α : 𝔸ᶠ[P.hostField s])‖ (Fintype.card (InfinitePlace (P.hostField s)))

/-- The `f`-th power of the vacuum scalar is `χ_𝔸(α)⁻¹`. -/
theorem hostVacuumScalar_pow :
    P.hostVacuumScalar s ^ Fintype.card (InfinitePlace (P.hostField s)) =
      ((P.hostWeilData s).adelicChar.finitePart (P.hostWeilData s).α : ℂ)⁻¹ := by
  have hr : 0 ≤ rootDiscr (P.hostField s) := by rw [rootDiscr_def, Int.cast_abs]; positivity
  have hA : 0 ≤ ‖((P.hostWeilData s).α : 𝔸ᶠ[P.hostField s])‖ := by
    rw [norm_hostWeilData_α]; positivity
  rw [hostVacuumScalar, vacuumRoot_pow Fintype.card_ne_zero, WeilData.finitePart_adelicChar_apply,
    mul_inv, div_eq_mul_inv, mul_comm, genIndex_units_eq_inv_norm, Real.inv_rpow hA]
  push_cast
  rw [inv_inv, Real.sqrt_eq_rpow, one_div]

/-- **Div §4.2, the vacuum scalar.** Every conjugate of the vacuum scalar of the host, under any
ring endomorphism `σ` of `ℂ`, has squared absolute value `rd_E / √d`. -/
theorem norm_map_hostVacuumScalar_sq (σ : ℂ →+* ℂ) :
    ‖σ (P.hostVacuumScalar s)‖ ^ 2 = rootDiscr (P.hostField s) / √(P.d : ℝ) := by
  have hr : 0 ≤ rootDiscr (P.hostField s) := by rw [rootDiscr_def, Int.cast_abs]; positivity
  have hR : 0 ≤ rootDiscr (P.hostField s) / √(P.d : ℝ) := by positivity
  have h := congrArg (fun z ↦ ‖σ z‖) (P.hostVacuumScalar_pow s)
  simp only [map_pow, norm_pow, map_inv₀, norm_inv, WeilData.norm_map_finitePart_adelicChar,
    norm_hostWeilData_α] at h
  apply (pow_left_inj₀ (by positivity) hR
    (Fintype.card_ne_zero (α := InfinitePlace (P.hostField s)))).mp
  rw [← pow_mul, mul_comm, pow_mul, h, ← Real.rpow_neg (by positivity), neg_neg,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  norm_num

end TauCeti.OneSidedBound.Parameters
