/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Triangulated `K₀` of the bounded derived category of vector spaces

Let `k` be a division ring. The triangulated Grothendieck group of the bounded derived category of
finite-dimensional `k`-vector spaces is `ℤ`, by the Euler characteristic
`∑ n, (-1)ⁿ dim Hⁿ(X)`. For a bounded complex this is also the alternating sum of the dimensions of
its terms.

The shift changes the class by a sign that depends on the parity of the degree: a line `L` placed in
degree zero has class `1`, its shift `L⟦1⟧` has class `-1`, and `L⟦2⟧` has class `1` again. So the
shift by `2` fixes every class, and for a complex of nonzero Euler characteristic a shift preserves
the class only when it is even.

## Main definitions

* `TauCeti.TriangulatedK0.finrank`: the Euler characteristic, as a homomorphism to `ℤ`.
* `TauCeti.TriangulatedK0.finrankEquiv`: it is an isomorphism.

## Main results

* `TauCeti.TriangulatedK0.finrank_of` and `TauCeti.TriangulatedK0.finrank_of_Qh_quotient`: the value
  on a bounded complex as an alternating sum over its cohomology and over its terms.
* `TauCeti.TriangulatedK0.finrank_of_shift`: the shift by `n` multiplies the value by `(-1)ⁿ`.
* `TauCeti.TriangulatedK0.of_shift_eq_of_iff_even`: a shift preserves a class of nonzero Euler
  characteristic exactly when it is even.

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

/-- **The shift by `n` multiplies the Euler characteristic by `(-1)ⁿ`.** For a line in degree zero
the shifts by `1` and `2` therefore have Euler characteristic `-1` and `1`. -/
theorem finrank_of_shift (n : ℤ) (X : DerivedCategory.Bounded (FGModuleCat.{v} k)) :
    finrank.{w} k (of (X⟦n⟧)) = (n.negOnePow : ℤ) * finrank k (of X) := by
  rw [of_shift, map_zsmul, smul_eq_mul]

/-- **A shift preserves a class of nonzero Euler characteristic exactly when it is even.** -/
theorem of_shift_eq_of_iff_even {n : ℤ} {X : DerivedCategory.Bounded (FGModuleCat.{v} k)}
    (hX : finrank.{w} k (of X) ≠ 0) :
    (of (X⟦n⟧) : TriangulatedK0.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))) = of X ↔
      Even n := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [of_shift, Int.negOnePow_even n h, Units.val_one, one_smul]⟩
  have := finrank_of_shift k n X
  rw [h, eq_comm, mul_eq_right₀ hX, Units.val_eq_one, Int.negOnePow_eq_one_iff] at this
  exact this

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

end TauCeti.TriangulatedK0
