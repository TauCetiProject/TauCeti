/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GL2.Irreducible

/-!
# Examples of irreducible principal series of `GL₂` over a local field

The representations `I(1, 1)` and `I(χ, χ)` of `GL₂(F)` are irreducible, for a smooth character `χ`
of `Fˣ`, and so is `I(χ, 1)` if `χ` has finite order. The local field `F` may have any
characteristic.
-/

public section

open Representation ValuativeRel TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℂˣ} (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])

include hr in
/-- The unramified principal series `I(1, 1)` is irreducible. -/
example : IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r (1 : Fˣ →* ℂˣ) 1)
      (gl2SmoothPrincipalSeries r (1 : Fˣ →* ℂˣ) 1) :=
  isIrreducible_gl2SmoothPrincipalSeries_of_norm_eq hr isSmoothCharacter_one isSmoothCharacter_one
    fun _ ↦ rfl

include hr in
/-- For a smooth character `χ` of `Fˣ` the principal series `I(χ, χ)` is irreducible. -/
example {χ : Fˣ →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ χ)
      (gl2SmoothPrincipalSeries r χ χ) :=
  isIrreducible_gl2SmoothPrincipalSeries_of_norm_eq hr hχ hχ fun _ ↦ rfl

include hr in
/-- For a smooth character `χ` of `Fˣ` of finite order the principal series `I(χ, 1)` is
irreducible. -/
example {χ : Fˣ →* ℂˣ} (hχ : IsSmoothCharacter χ) (h : IsOfFinOrder χ) :
    IsIrreducible (V := GL2SmoothPrincipalSeriesSpace r χ 1)
      (gl2SmoothPrincipalSeries r χ 1) := by
  refine isIrreducible_gl2SmoothPrincipalSeries_of_norm_eq hr hχ isSmoothCharacter_one fun x ↦ ?_
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hx : (χ x : ℂ) ^ n = 1 := by
    simpa using congrArg Units.val (DFunLike.congr_fun h x)
  rw [Complex.norm_eq_one_of_pow_eq_one hx hn.ne', one_apply, Units.val_one, norm_one]
