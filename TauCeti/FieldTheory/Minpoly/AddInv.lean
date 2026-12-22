/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.ComputeDegree
import TauCeti.FieldTheory.IntermediateField.Adjoin.AddInv

/-!
# Conjugates of `x + x⁻¹`

For an element `x` of a field extension `E` of `F`, the element `x + x⁻¹` is algebraic over `F`
exactly when `x` is, and every root of the minimal polynomial of `x + x⁻¹` in an algebraically
closed field `A` is `ω + ω⁻¹` for a root `ω` of the minimal polynomial of `x`. In words: every
conjugate of `x + x⁻¹` is a sum `ω + ω⁻¹` for some conjugate `ω` of `x`.

For a root of unity `x = ζ` this describes the conjugates of the generators `ζ + ζ⁻¹` of the real
subfields of cyclotomic fields, for instance those of `2 cos(rπ)` with `r` rational.

## Main results

* `TauCeti.isIntegral_add_inv_iff`: `x + x⁻¹` is integral over `F` if and only if `x` is.
* `TauCeti.exists_mem_aroots_minpoly_eq_add_inv`: every root in `A` of `minpoly F (x + x⁻¹)` is
  `ω + ω⁻¹` for a root `ω` in `A` of `minpoly F x`.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E}

/-- An element `x` of a field extension is algebraic exactly when `x + x⁻¹` is: for `x ≠ 0`, `x`
is a root of `X ^ 2 - (x + x⁻¹) X + 1`. -/
theorem isIntegral_add_inv_iff : IsIntegral F (x + x⁻¹) ↔ IsIntegral F x := by
  refine ⟨fun hβ ↦ ?_, fun hx ↦ hx.add hx.inv⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact isIntegral_zero
  have : FiniteDimensional F F⟮x + x⁻¹⟯ := adjoin.finiteDimensional hβ
  -- `x` is a root of the monic `X ^ 2 - (x + x⁻¹) X + 1` over `F⟮x + x⁻¹⟯`
  refine isIntegral_trans (A := F⟮x + x⁻¹⟯) x
    ⟨X ^ 2 - C ⟨x + x⁻¹, mem_adjoin_simple_self F _⟩ * X + 1, by monicity!, ?_⟩
  rw [← aeval_def, IntermediateField.aeval_sq_sub_add_inv_mul_add_one_eq_zero_iff F hx0]
  exact .inl rfl

/-- **Conjugates of `x + x⁻¹`.** Every root in an algebraically closed field `A` of the minimal
polynomial of `x + x⁻¹` over `F` is `ω + ω⁻¹` for a root `ω` in `A` of the minimal polynomial
of `x`. When `x` is transcendental, both minimal polynomials are `0` and have no roots. -/
theorem exists_mem_aroots_minpoly_eq_add_inv {A : Type*} [Field A] [Algebra F A] [IsAlgClosed A]
    {z : A} (hz : z ∈ (minpoly F (x + x⁻¹)).aroots A) :
    ∃ ω ∈ (minpoly F x).aroots A, z = ω + ω⁻¹ := by
  have hint : IsIntegral F x :=
    isIntegral_add_inv_iff.1 (minpoly.ne_zero_iff.1 (mem_aroots.1 hz).1)
  have := isAlgebraic_adjoin_simple hint
  -- `z` is the image of `g + g⁻¹` under an `F`-embedding `ψ` of `F⟮x⟯`, `g` the generator
  set g := AdjoinSimple.gen F x
  have hg : ((g + g⁻¹ : F⟮x⟯) : E) = x + x⁻¹ := by simp [g]
  rw [← hg, ← minpoly_eq, mem_aroots, ← mem_rootSet,
    ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hz
  obtain ⟨ψ, rfl⟩ := hz
  refine ⟨ψ g, ?_, map_add ψ g g⁻¹ |>.trans (by rw [map_inv₀])⟩
  rw [← minpoly_gen, mem_aroots, ← mem_rootSet, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]
  exact ⟨ψ, rfl⟩

end TauCeti
