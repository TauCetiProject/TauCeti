/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The dyadic diagonal in `GL_p` of the adeles

Let `E` be a number field and `p` a finite type. For `x ∈ ℤ^p` the **dyadic diagonal**
`δ_x ∈ GL_p(𝔸_E)` is the diagonal matrix `diag(2_∞ ^ x i)` of powers of the idele `2_∞`
(`TauCeti.GlobalNumberFields.twoInf`): its entries are `2 ^ x i` at every infinite place and `1`
at every finite place. It is written by its archimedean and finite components, as an element of
`GL_p(𝔸_{E,∞}) × GL_p(𝔸_{E,f})`, in the form in which it appears in
`TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`. The map `x ↦ δ_x` is a
homomorphism from `ℤ^p` (`TauCeti.dyadicDiagonal_zero`, `TauCeti.dyadicDiagonal_add`).

## Main definitions

* `TauCeti.dyadicDiagonal`: the dyadic diagonal `δ_x`.

## Main results

* `TauCeti.coe_dyadicDiagonal_fst`, `TauCeti.dyadicDiagonal_snd`: `δ_x` has entries `2 ^ x i` at
  the infinite places and is `1` at the finite places.
* `TauCeti.coe_inv_dyadicDiagonal_fst`, `TauCeti.coe_inv_dyadicDiagonal_snd`: the components of
  `δ_x⁻¹` are those of the inverse of the adelic matrix `diag(2_∞ ^ x i)`.
* `TauCeti.dyadicDiagonal_add`, `TauCeti.dyadicDiagonal_neg`: `δ_{x + y} = δ_x δ_y` and
  `δ_{-x} = δ_x⁻¹`.
* `TauCeti.norm_coe_dyadicDiagonal_fst_apply_le`: at an infinite place the entries of the row `i` of
  `δ_x` have absolute value at most `2 ^ x i`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Core.dyadicDiag` in `grh/src/Lib/Adelic/Reduction/MinkowskiTheorems.lean`. There the adele
ring is a single ring; here `GL_p(𝔸)` is written by its archimedean and finite components.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {p : Type*} [Fintype p] [DecidableEq p]

variable (E) in
/-- The **dyadic diagonal** `δ_x = diag(2_∞ ^ x i) ∈ GL_p(𝔸)` of `x ∈ ℤ^p`, with entries `2 ^ x i`
at every infinite place and `1` at every finite place, by its archimedean and finite
components. -/
def dyadicDiagonal (x : p → ℤ) : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
  GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
    (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)

/-- The definition of the dyadic diagonal `δ_x`. -/
theorem dyadicDiagonal_def (x : p → ℤ) :
    dyadicDiagonal E x = GeneralLinearGroup.prodEquiv p (InfiniteAdeleRing E) 𝔸ᶠ[E]
      (GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i) :=
  (rfl)

/-- The archimedean component of `δ_x` is the diagonal matrix with entries `2 ^ x i`. -/
@[simp]
theorem coe_dyadicDiagonal_fst (x : p → ℤ) :
    ((dyadicDiagonal E x).1 : Matrix p p (InfiniteAdeleRing E)) =
      diagonal fun i ↦ algebraMap E (InfiniteAdeleRing E) (2 ^ x i) := by
  ext i j
  by_cases h : i = j <;> simp [dyadicDiagonal_def, h]

/-- The finite component of `δ_x` is `1`. -/
@[simp]
theorem dyadicDiagonal_snd (x : p → ℤ) : (dyadicDiagonal E x).2 = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | h
  · simp [dyadicDiagonal_def]
  · simp [dyadicDiagonal_def, h]

/-- The archimedean component of `δ_x⁻¹` is the archimedean part of the inverse of the adelic
matrix `diag(2_∞ ^ x i)`. -/
theorem coe_inv_dyadicDiagonal_fst (x : p → ℤ) :
    (((dyadicDiagonal E x).1⁻¹ : GL p (InfiniteAdeleRing E)) : Matrix p p (InfiniteAdeleRing E)) =
      (((GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)⁻¹ : GL p 𝔸[E]) :
        Matrix p p 𝔸[E]).map (RingHom.fst _ _) := by
  rw [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply, ← GeneralLinearGroup.map_inv,
    GeneralLinearGroup.val_map_apply]

/-- The finite component of `δ_x⁻¹` is the finite part of the inverse of the adelic matrix
`diag(2_∞ ^ x i)`. -/
theorem coe_inv_dyadicDiagonal_snd (x : p → ℤ) :
    (((dyadicDiagonal E x).2⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) =
      (((GeneralLinearGroup.diagonal fun i ↦ GlobalNumberFields.twoInf E ^ x i)⁻¹ : GL p 𝔸[E]) :
        Matrix p p 𝔸[E]).map (RingHom.snd _ _) := by
  rw [dyadicDiagonal_def, GeneralLinearGroup.prodEquiv_apply, ← GeneralLinearGroup.map_inv,
    GeneralLinearGroup.val_map_apply]

/-- `δ_0 = 1`. -/
@[simp]
theorem dyadicDiagonal_zero : dyadicDiagonal E (0 : p → ℤ) = 1 := by
  simp [dyadicDiagonal_def, ← Pi.one_def]

/-- `δ_{x + y} = δ_x δ_y`. -/
theorem dyadicDiagonal_add (x y : p → ℤ) :
    dyadicDiagonal E (x + y) = dyadicDiagonal E x * dyadicDiagonal E y := by
  simp only [dyadicDiagonal_def, ← map_mul, Pi.add_apply, _root_.zpow_add, Pi.mul_def]

/-- `δ_{-x} = δ_x⁻¹`. -/
theorem dyadicDiagonal_neg (x : p → ℤ) : dyadicDiagonal E (-x) = (dyadicDiagonal E x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← dyadicDiagonal_add, neg_add_cancel, dyadicDiagonal_zero])

/-- At an infinite place `w` the entries of the row `i` of `δ_x` have absolute value at most
`2 ^ x i`. -/
theorem norm_coe_dyadicDiagonal_fst_apply_le (x : p → ℤ) (i j : p) (w : InfinitePlace E) :
    ‖((dyadicDiagonal E x).1 : Matrix p p (InfiniteAdeleRing E)) i j w‖ ≤ 2 ^ x i := by
  rw [coe_dyadicDiagonal_fst]
  rcases eq_or_ne i j with rfl | h
  · have h2 : w 2 = 2 := by exact_mod_cast w.map_natCast 2
    rw [diagonal_apply_eq, InfiniteAdeleRing.norm_algebraMap_apply, map_zpow₀, h2]
  · rw [diagonal_apply_ne _ h, Pi.zero_apply, norm_zero]
    positivity

end TauCeti
