/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import TauCeti.Algebra.Homology.DerivedCategory.EssentiallySmall
public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# Triangulated `K₀` of the bounded derived category of vector spaces

Let `k` be a division ring. The triangulated Grothendieck group of the bounded derived category of
finite-dimensional `k`-vector spaces is `ℤ`, by the Euler characteristic
`∑ n, (-1)ⁿ dim Hⁿ(X)`. For a bounded complex this is also the alternating sum of the dimensions of
its terms.

The shift changes the class by a sign that depends on the parity of the degree: a line `L` placed in
degree zero has class `1`, its shift `L⟦1⟧` has class `-1`, and `L⟦2⟧` has class `1` again. So the
shift by `2` fixes every class, and for a complex of nonzero Euler characteristic a shift preserves
the class only when it is even, by `TauCeti.TriangulatedK0.of_shift_eq_of_iff_even`.

The bounded derived category is essentially small in the universe of `k`, by
`DerivedCategory.essentiallySmall`, so its Grothendieck group is defined there; the results below
hold in every universe in which it is defined.

## Main definitions

* `TauCeti.TriangulatedK0.finrank`: the Euler characteristic, as a homomorphism to `ℤ`.
* `TauCeti.TriangulatedK0.finrankEquiv`: it is an isomorphism.

## Main results

* `TauCeti.TriangulatedK0.finrank_of` and `TauCeti.TriangulatedK0.finrank_of_Qh_quotient`: the value
  on a bounded complex as an alternating sum over its cohomology and over its terms.
* `TauCeti.TriangulatedK0.finrank_of_pos_of_mem_heart`: the value on a nonzero object of the
  standard heart is positive.
* `TauCeti.TriangulatedK0.finrank_of_shift`: the shift by `n` multiplies the value by `(-1)ⁿ`.
* `TauCeti.TriangulatedK0.eq_finrank_zsmul`: every class is its Euler characteristic times the class
  of a line in degree zero.
* `TauCeti.TriangulatedK0.finrankEquiv_of_singleFunctor_shift`: a line in degree zero, shifted by
  `n`, has class `(-1)ⁿ`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II,
  Exercise 9.15, for the comparison between the Grothendieck group of an abelian category and that
  of its bounded derived category.
-/

public section

namespace TauCeti.TriangulatedK0

open CategoryTheory CategoryTheory.Limits
open _root_.DerivedCategory (homologyFunctor)

universe w w' u v

variable (k : Type u) [DivisionRing k] [HasDerivedCategory.{w'} (FGModuleCat.{v} k)]
  [EssentiallySmall.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))]

/-- **The Euler characteristic** as a homomorphism from triangulated `K₀` of the bounded derived
category of finite-dimensional vector spaces to `ℤ`. -/
noncomputable def finrank :
    TriangulatedK0.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k)) →+ ℤ :=
  (AbelianK0.finrank.{u, v} k).comp (AbelianK0.boundedDerivedK0Equiv _).symm.toAddMonoidHom

/-- Under the comparison with abelian `K₀`, the Euler characteristic is the dimension. -/
@[simp]
theorem finrank_boundedDerivedK0Equiv (x : AbelianK0 (FGModuleCat.{v} k)) :
    finrank.{w} k (AbelianK0.boundedDerivedK0Equiv _ x) = AbelianK0.finrank k x := by
  simp [finrank]

/-- The Euler characteristic of a bounded complex is the alternating sum of the dimensions of its
cohomology, over any finite set of degrees outside which the cohomology vanishes. -/
theorem finrank_of (X : DerivedCategory.Bounded (FGModuleCat.{v} k)) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((homologyFunctor _ n).obj X.obj)) :
    finrank.{w} k (of X) =
      ∑ n ∈ s, (n.negOnePow : ℤ) *
        Module.finrank k ((homologyFunctor (FGModuleCat.{v} k) n).obj X.obj) := by
  simp [finrank, AbelianK0.boundedDerivedK0Equiv_symm_of X hs]

/-- The Euler characteristic of a bounded complex is the alternating sum of the dimensions of its
terms, over any finite set of degrees outside which the complex vanishes. -/
theorem finrank_of_Qh_quotient (K : CochainComplex.Bounded (FGModuleCat.{v} k)) {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (K.obj.X n)) :
    finrank.{w} k (of ((DerivedCategory.Bounded.Qh _).obj
        ((HomotopyCategory.Bounded.quotient _).obj K))) =
      ∑ n ∈ s, (n.negOnePow : ℤ) * Module.finrank k (K.obj.X n) := by
  simp [finrank, AbelianK0.boundedDerivedK0Equiv_symm_of_Qh_quotient K hs]

/-- The Euler characteristic of a vector space placed in degree zero is its dimension. -/
@[simp]
theorem finrank_of_singleFunctor (V : FGModuleCat.{v} k) :
    finrank.{w} k (of ((DerivedCategory.Bounded.singleFunctor _ 0).obj V)) =
      Module.finrank k V := by
  simp [finrank]

variable {k} in
/-- The Euler characteristic of a nonzero object of the standard heart is positive. -/
theorem finrank_of_pos_of_mem_heart {X : DerivedCategory.Bounded (FGModuleCat.{v} k)}
    (hX : (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X)
    (hX' : ¬ IsZero X) : 0 < finrank.{w} k (of X) := by
  obtain ⟨V, ⟨e⟩⟩ := DerivedCategory.Bounded.exists_iso_singleFunctor_obj_of_mem_heart hX
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun h ↦
    hX' (((DerivedCategory.Bounded.singleFunctor _ 0).map_isZero
      (FGModuleCat.isZero_iff_subsingleton.2 h)).of_iso e)
  rw [of_congr e, finrank_of_singleFunctor]
  exact Nat.cast_pos.2 Module.finrank_pos

/-- **The shift by `n` multiplies the Euler characteristic by `(-1)ⁿ`.** For a line in degree zero
the shifts by `1` and `2` therefore have Euler characteristic `-1` and `1`. -/
theorem finrank_of_shift (n : ℤ) (X : DerivedCategory.Bounded (FGModuleCat.{v} k)) :
    finrank.{w} k (of (X⟦n⟧)) = (n.negOnePow : ℤ) * finrank k (of X) := by
  rw [of_shift, map_zsmul, smul_eq_mul]

/-- **Triangulated `K₀` of the bounded derived category of finite-dimensional vector spaces is
`ℤ`**, by the Euler characteristic. -/
noncomputable def finrankEquiv [Small.{v} k] :
    TriangulatedK0.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k)) ≃+ ℤ :=
  (AbelianK0.boundedDerivedK0Equiv _).symm.trans (AbelianK0.finrankEquiv.{u, v} k)

/-- The equivalence `TauCeti.TriangulatedK0.finrankEquiv` is the Euler characteristic. -/
@[simp]
theorem finrankEquiv_apply [Small.{v} k]
    (x : TriangulatedK0.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))) :
    finrankEquiv k x = finrank k x := by
  simp [finrankEquiv, finrank]

/-- The inverse of `TauCeti.TriangulatedK0.finrankEquiv` sends `n` to `n` times the class of any
line placed in degree zero. -/
theorem finrankEquiv_symm_apply [Small.{v} k] (L : FGModuleCat.{v} k)
    (hL : Module.finrank k L = 1) (n : ℤ) :
    (finrankEquiv.{w} k).symm n =
      n • of ((DerivedCategory.Bounded.singleFunctor _ 0).obj L) := by
  rw [AddEquiv.symm_apply_eq]
  simp [hL]

/-- Every class in triangulated `K₀` of the bounded derived category of finite-dimensional vector
spaces is its Euler characteristic times the class of any line placed in degree zero. -/
theorem eq_finrank_zsmul (L : FGModuleCat.{v} k) (hL : Module.finrank k L = 1)
    (x : TriangulatedK0.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))) :
    x = finrank k x • of ((DerivedCategory.Bounded.singleFunctor _ 0).obj L) := by
  -- The line `L` is a copy of `k` in the universe `v`.
  have e : k ≃ₗ[k] L := .ofFinrankEq k L (by rw [hL, Module.finrank_self])
  have : Small.{v} k := ⟨L, ⟨e.toEquiv⟩⟩
  apply (finrankEquiv k).injective
  simp [hL]

/-- **A line placed in degree zero and shifted by `n` has class `(-1)ⁿ`** under the identification
of triangulated `K₀` with `ℤ`. -/
theorem finrankEquiv_of_singleFunctor_shift [Small.{v} k] (L : FGModuleCat.{v} k)
    (hL : Module.finrank k L = 1) (n : ℤ) :
    finrankEquiv.{w} k (of (((DerivedCategory.Bounded.singleFunctor _ 0).obj L)⟦n⟧)) =
      n.negOnePow := by
  rw [finrankEquiv_apply, finrank_of_shift, finrank_of_singleFunctor, hL, Nat.cast_one, mul_one]

section Examples

-- In the universe of `k`, the smallness hypothesis on the bounded derived category is automatic.
omit [EssentiallySmall.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))]

variable [Small.{v} k] (L : FGModuleCat.{v} k) (hL : Module.finrank k L = 1)

include hL

-- `[L⟦1⟧] = -1`.
example : finrankEquiv.{u} k (of (((DerivedCategory.Bounded.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)) =
    -1 := by
  simp [hL]

-- `[L⟦2⟧] = 1`: the sign depends on the parity of the shift, not on its being nonzero.
example : finrankEquiv.{u} k (of (((DerivedCategory.Bounded.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)) =
    1 := by
  simp [hL, Int.negOnePow_even 2 even_two]

end Examples

end TauCeti.TriangulatedK0
