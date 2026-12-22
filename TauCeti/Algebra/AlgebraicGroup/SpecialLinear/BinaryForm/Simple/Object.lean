/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Simple
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module

/-!
# The simple objects of the category of representations of `SL₂`

Let `k` be a field. The simple objects of the category `TauCeti.FGComoduleCat` of finite-dimensional
representations of `SL₂` over `k` are, up to isomorphism, the socles `L(d)` of the binary forms of
degree `d` (`TauCeti.SpecialLinear.binaryFormsSocle`), for exactly one `d` each. In characteristic
zero `L(d)` is all of the binary forms of degree `d`. This is the classification of
`TauCeti.SpecialLinear.existsUnique_hom_binaryFormsSocle_bijective_of_isSimpleOrder`, stated in
the category.

## Main results

* `TauCeti.SpecialLinear.existsUnique_nonempty_iso_binaryFormsSocle`: over every field, a simple
  object is isomorphic to `L(d)` for exactly one `d`.
* `TauCeti.SpecialLinear.existsUnique_nonempty_iso_binaryForms`: in characteristic zero, a simple
  object is isomorphic to the binary forms of exactly one degree.
* `TauCeti.SpecialLinear.simple_binaryFormsSocle`: the socles are simple objects.
* `TauCeti.SpecialLinear.simple_binaryForms`,
  `TauCeti.SpecialLinear.simple_binaryForms_of_charZero`: the binary forms of degree `d` are a
  simple object if all binomial coefficients `d choose n` are nonzero in `k`, in particular in
  characteristic zero.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.4 and II.2.16.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] polynomialComodule

/-- The socle of the binary forms of degree `d` is a simple object of the category of
finite-dimensional representations of `SL₂`, over every field. -/
theorem simple_binaryFormsSocle (d : ℕ) :
    Simple (FGComoduleCat.of (binaryFormsSocle k d) :
      FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
  (FGComoduleCat.simple_iff_isSimpleOrder _).mpr inferInstance

variable {k}

/-- The binary forms of degree `d` are a simple object of the category of finite-dimensional
representations of `SL₂` if every binomial coefficient `d choose n`, `n ≤ d`, is nonzero in `k`. -/
theorem simple_binaryForms {d : ℕ} (hd : ∀ n ≤ d, (d.choose n : k) ≠ 0) :
    Simple (FGComoduleCat.of (binaryForms k d) :
      FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
  (FGComoduleCat.simple_iff_isSimpleOrder _).mpr
    (Subcomodule.isSimpleOrder_of_isAtom (isAtom_binaryForms hd))

variable (k) in
/-- In characteristic zero the binary forms of degree `d` are a simple object of the category of
finite-dimensional representations of `SL₂`. -/
theorem simple_binaryForms_of_charZero [CharZero k] (d : ℕ) :
    Simple (FGComoduleCat.of (binaryForms k d) :
      FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
  simple_binaryForms fun _ hn ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'

/-- **The simple objects of the category of representations of `SL₂`.** Over every field, a simple
object is isomorphic to the socle of the binary forms of degree `d` for exactly one `d`. -/
theorem existsUnique_nonempty_iso_binaryFormsSocle
    (X : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) [hX : Simple X] :
    ∃! d : ℕ, Nonempty (X ≅ FGComoduleCat.of (binaryFormsSocle k d)) := by
  have := (FGComoduleCat.simple_iff_isSimpleOrder X).mp hX
  simp_rw [FGComoduleCat.nonempty_iso_iff_exists_hom_bijective]
  exact existsUnique_hom_binaryFormsSocle_bijective_of_isSimpleOrder

/-- **The simple objects in characteristic zero.** Over a field of characteristic zero, every
simple finite-dimensional representation of `SL₂` is isomorphic to the binary forms of exactly one
degree. -/
theorem existsUnique_nonempty_iso_binaryForms [CharZero k]
    (X : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) [Simple X] :
    ∃! d : ℕ, Nonempty (X ≅ FGComoduleCat.of (binaryForms k d)) := by
  have h (d : ℕ) : binaryFormsSocle k d = binaryForms k d :=
    binaryFormsSocle_eq_binaryForms_iff.mpr fun _ hn ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hcongr (W W' : Subcomodule k (coordinateHopfAlgebra k 2) (MvPolynomial (Fin 2) k))
      [Module.Finite k W] [Module.Finite k W'] (hW : W = W') :
      Nonempty (X ≅ FGComoduleCat.of W) ↔ Nonempty (X ≅ FGComoduleCat.of W') := by
    subst hW
    rfl
  have hiso (d : ℕ) : Nonempty (X ≅ FGComoduleCat.of (binaryFormsSocle k d)) ↔
      Nonempty (X ≅ FGComoduleCat.of (binaryForms k d)) :=
    hcongr _ _ (h d)
  simpa only [hiso] using existsUnique_nonempty_iso_binaryFormsSocle X

end TauCeti.SpecialLinear
