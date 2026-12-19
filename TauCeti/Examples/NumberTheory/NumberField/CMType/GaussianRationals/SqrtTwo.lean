/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.NumberField.CMType.GaussianRationals.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Norm.Basic

/-!
# The reflex norm of `ℚ(i)` from `ℚ(i, √2)`

This file checks the reflex norm `N_{k,Φ}` of `TauCeti.CMType.reflexNorm` from a field `k`
strictly larger than the reflex field, for the CM type `Φ = {i ↦ I}` of `ℚ(i)` of
`TauCeti.GaussianRationalsCMType`, whose reflex field is `E* = ℚ(I)`, and `k = ℚ(i, √2) ⊆ ℂ`.

The field `k` is `ℚ(I)(√2)` with scalars restricted to `ℚ` (`gaussianSqrtTwo`), and it is
`ℚ(I, √2)` (`gaussianSqrtTwo_eq`). The element `√2` is not in `E* = ℚ(I)`
(`sqrt_two_notMem_reflexField`): the trace of an element of `ℚ(i)` is `φ(c) + conj(φ(c))`, so a
real element of `ℚ(I)` is rational. Hence `X² - 2` is the minimal polynomial of `√2` over `E*`
(`minpoly_sqrt_two`) and `Nm_{k/E*}(√2) = -2` (`norm_sqrt_two`). By
`TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`,
`N_{k,Φ}(√2) = N_Φ(Nm_{k/E*}(√2)) = N_Φ(-2) = -2` (`reflexNorm_gaussianSqrtTwo_sqrt_two`).
Omitting the norm from `k` to `E*` would apply `N_Φ` to `√2`, which is not in its domain `E*`.
-/

public section

open NumberField Polynomial IntermediateField

namespace TauCeti.GaussianRationalsCMType

/-- `√2` is not in the reflex field `ℚ(I)` of `{i ↦ I}`. -/
theorem sqrt_two_notMem_reflexField : ((√2 : ℝ) : ℂ) ∉ Φ.reflexField := by
  rw [CMType.reflexField_eq_fieldRange_of_coe_eq_singleton coe_Φ]
  intro h
  obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 h
  have htr := Φ.typeTrace_add_typeTrace_star_eq_trace c
  rw [CMType.typeTrace_star, CMType.typeTrace_eq_of_coe_eq_singleton coe_Φ] at htr
  rw [← RingHom.toRatAlgHom_apply, hc, Complex.conj_ofReal] at htr
  refine irrational_sqrt_two ⟨Algebra.trace ℚ K c / 2, ?_⟩
  have := congrArg Complex.re htr
  simp only [Complex.add_re, Complex.ofReal_re, eq_ratCast, Complex.ratCast_re] at this
  push_cast
  linarith

/-- The field `ℚ(I)(√2) ⊆ ℂ`, obtained by adjoining `√2` to the reflex field `ℚ(I)` of `Φ`. -/
noncomputable abbrev reflexFieldSqrtTwo : IntermediateField Φ.reflexField ℂ :=
  Φ.reflexField⟮((√2 : ℝ) : ℂ)⟯

/-- The field `k = ℚ(i, √2) ⊆ ℂ`, as `ℚ(I)(√2)` with scalars restricted to `ℚ`. -/
noncomputable abbrev gaussianSqrtTwo : IntermediateField ℚ ℂ :=
  reflexFieldSqrtTwo.restrictScalars ℚ

/-- `ℚ(I)(√2) = ℚ(I, √2)`. -/
theorem gaussianSqrtTwo_eq : gaussianSqrtTwo = ℚ⟮Complex.I, ((√2 : ℝ) : ℂ)⟯ := by
  rw [gaussianSqrtTwo, reflexFieldSqrtTwo, restrictScalars_adjoin, reflexField_Φ,
    Set.union_singleton, adjoin_insert_adjoin, Set.pair_comm]

/-- The reflex field `ℚ(I)` is contained in `ℚ(i, √2)`. -/
theorem reflexField_le_gaussianSqrtTwo : Φ.reflexField ≤ gaussianSqrtTwo := fun x hx ↦
  reflexFieldSqrtTwo.algebraMap_mem ⟨x, hx⟩

/-- The minimal polynomial of `√2` over the reflex field `ℚ(I)` is `X² - 2`. -/
theorem minpoly_sqrt_two :
    minpoly Φ.reflexField ((√2 : ℝ) : ℂ) = X ^ 2 - C 2 := by
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime Nat.prime_two
    fun b hb ↦ ?_) ?_ (monic_X_pow_sub_C _ two_ne_zero)).symm
  · have hb' : ((b : ℂ) - (√2 : ℝ)) * ((b : ℂ) + (√2 : ℝ)) = 0 := by
      have h : (b : ℂ) ^ 2 = 2 := by
        rw [← IntermediateField.coe_pow, hb, ← IntermediateField.algebraMap_apply, map_ofNat]
      have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
      linear_combination h - h2
    rcases mul_eq_zero.1 hb' with h | h
    · exact sqrt_two_notMem_reflexField (sub_eq_zero.1 h ▸ b.property)
    · refine sqrt_two_notMem_reflexField ?_
      rw [show ((√2 : ℝ) : ℂ) = -(b : ℂ) by linear_combination h]
      exact neg_mem b.property
  · simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat, sub_eq_zero]
    exact (map_ofNat _ 2).symm

-- `ℚ(i)` is formally unramified over `ℚ`, so its reflex norms are defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **`Nm_{k/E*}(√2) = -2`** for `k = ℚ(i, √2)` over `E* = ℚ(I)`, with `E*` acting on `k`
through the inclusion, as in `TauCeti.CMType.reflexNorm_apply_eq_reflexNorm_norm`. -/
theorem norm_sqrt_two :
    letI := (IntermediateField.inclusion reflexField_le_gaussianSqrtTwo).toRingHom.toAlgebra
    Algebra.norm Φ.reflexField
      (⟨((√2 : ℝ) : ℂ), mem_adjoin_simple_self _ _⟩ : gaussianSqrtTwo) = -2 := by
  let := (IntermediateField.inclusion reflexField_le_gaussianSqrtTwo).toRingHom.toAlgebra
  have hint : IsIntegral Φ.reflexField ((√2 : ℝ) : ℂ) := by
    refine minpoly.ne_zero_iff.1 ?_
    rw [minpoly_sqrt_two]
    exact (monic_X_pow_sub_C _ two_ne_zero).ne_zero
  have hL : Algebra.norm Φ.reflexField (AdjoinSimple.gen Φ.reflexField ((√2 : ℝ) : ℂ)) = -2 := by
    rw [← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      adjoin.powerBasis_dim, adjoin.powerBasis_gen, minpoly_gen, minpoly_sqrt_two]
    simp
  -- `restrictScalars` keeps the carrier, so `k` and `ℚ(I)(√2)` are the same subset of `ℂ`
  -- and `RingEquiv.refl` identifies them; both algebra maps from `ℚ(I)` send `x` to `x` in
  -- that subset, so the square commutes by `rfl`.
  let e : gaussianSqrtTwo ≃+* reflexFieldSqrtTwo := RingEquiv.refl _
  exact (Algebra.norm_eq_of_equiv_equiv (RingEquiv.refl _) e (RingHom.ext fun _ ↦ rfl) _).trans hL

/-- **The Check `N_{k,Φ}(√2) = N_Φ(Nm_{k/E*}(√2)) = N_Φ(-2) = -2`** for `k = ℚ(i, √2)`. -/
theorem reflexNorm_gaussianSqrtTwo_sqrt_two :
    Φ.reflexNorm reflexField_le_gaussianSqrtTwo ⟨((√2 : ℝ) : ℂ), mem_adjoin_simple_self _ _⟩ =
      -2 := by
  rw [CMType.reflexNorm_apply_eq_reflexNorm_norm, norm_sqrt_two]
  exact reflexNorm_Φ (by
    rw [IntermediateField.coe_neg, ← IntermediateField.algebraMap_apply, map_neg, map_ofNat,
      map_ofNat])

end TauCeti.GaussianRationalsCMType
