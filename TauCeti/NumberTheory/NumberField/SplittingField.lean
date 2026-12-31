/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Normal.Closure

/-!
# Splitting fields over number fields are number fields

The splitting field `f.SplittingField` of a polynomial `f` over a number field `K` is a finite
extension of `K`, hence a number field. In particular the splitting field of a rational
polynomial is a number field, so its Galois group `f.Gal` is the Galois group of a number field
and the arithmetic of `𝓞 f.SplittingField` (primes, Frobenius elements) is available in it
directly.

Splitting the product of the minimal polynomial of a primitive element and a cyclotomic
polynomial embeds every number field in a finite Galois extension of `ℚ` containing a primitive
root of unity of any given order. Any two number fields embed in a common one that is Galois over
`ℚ`.

## Main results

* `Polynomial.SplittingField.instNumberField`: the splitting field of a polynomial over a number
  field is a number field.
* `NumberField.exists_isGalois_algHom_isPrimitiveRoot`: a number field embeds in a finite Galois
  extension of `ℚ` containing a primitive `ℓ`-th root of unity.
* `NumberField.exists_isGalois_nonempty_algHom`: two number fields embed in a common number field
  that is Galois over `ℚ`.
-/

public section

namespace Polynomial.SplittingField

variable {K : Type*} [Field K] [NumberField K]

/-- The splitting field of a polynomial over a number field is a number field. -/
instance instNumberField (f : K[X]) : NumberField f.SplittingField :=
  NumberField.of_module_finite K f.SplittingField

end Polynomial.SplittingField

namespace NumberField

universe u

open Polynomial

/-- **A Galois number field containing a given one and the `ℓ`-th roots of unity.** Every number
field `L` embeds in a finite Galois extension `N` of `ℚ` containing a primitive `ℓ`-th root of
unity: the splitting field over `ℚ` of the product of the minimal polynomial of a primitive
element of `L` and the `ℓ`-th cyclotomic polynomial. -/
theorem exists_isGalois_algHom_isPrimitiveRoot (L : Type*) [Field L] [NumberField L] (ℓ : ℕ)
    [NeZero ℓ] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : IsGalois ℚ N) (_ : L →ₐ[ℚ] N) (ζ : N),
      IsPrimitiveRoot ζ ℓ := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  set g : ℚ[X] := minpoly ℚ θ * cyclotomic ℓ ℚ
  have hg : g ≠ 0 :=
    mul_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral θ)) (cyclotomic_ne_zero _ _)
  have hsplits (f : ℚ[X]) (hf : f ∣ g) : (f.map (algebraMap ℚ g.SplittingField)).Splits :=
    (SplittingField.splits g).of_dvd (Polynomial.map_ne_zero hg) (Polynomial.map_dvd _ hf)
  obtain ⟨i⟩ : Nonempty (L →ₐ[ℚ] g.SplittingField) :=
    IntermediateField.nonempty_algHom_of_adjoin_splits (fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨Algebra.IsIntegral.isIntegral θ, hsplits _ (dvd_mul_right _ _)⟩) hθ
  have : IsGalois ℚ g.SplittingField := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨ζ, hζ⟩ := (hsplits _ (dvd_mul_left _ _)).exists_eval_eq_zero (by
    rw [degree_map]
    exact (degree_cyclotomic_pos _ ℚ (NeZero.pos _)).ne')
  rw [map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff] at hζ
  exact ⟨g.SplittingField, inferInstance, inferInstance, inferInstance, i, ζ, hζ⟩

/-- **A common Galois number field.** Two number fields `F` and `F'` embed in a number field, in the
universe of `F`, that is Galois over `ℚ`. -/
theorem exists_isGalois_nonempty_algHom (F : Type u) [Field F] [NumberField F] (F' : Type*)
    [Field F'] [NumberField F'] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : NumberField Ω) (_ : IsGalois ℚ Ω),
      Nonempty (F →ₐ[ℚ] Ω) ∧ Nonempty (F' →ₐ[ℚ] Ω) := by
  obtain ⟨Ω, _, hΩ, _, _, _, hG, _, ⟨j⟩⟩ := TauCeti.exists_isGalois_tower ℚ F F'
  have : NumberField Ω := .of_module_finite ℚ Ω
  -- The structure of a `ℚ`-algebra on `Ω` is unique.
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ Ω) = hΩ := Subsingleton.elim _ _
  refine ⟨Ω, _, this, ?_⟩
  rw [h]
  exact ⟨hG, ⟨IsScalarTower.toAlgHom ℚ F Ω⟩, ⟨j⟩⟩

end NumberField
