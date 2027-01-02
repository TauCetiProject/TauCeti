/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Cocharacters of a group and cocharacters of its maximal tori

Let `G` be an affine group of finite type over an algebraically closed field. The image of a
cocharacter `𝔾ₘ → G` is a torus, which is contained in a maximal torus `T`, and `T` is split. So the
cocharacter is a cocharacter of `T`, that is, it is given by a homomorphism from the character
lattice of `T` to `ℤ`.

## Main declarations

* `BialgHom.exists_splitMaximalTorus_cocharacter_eq`: over an algebraically closed field, every
  cocharacter of an affine group of finite type is a cocharacter of a split maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12 and §17.
-/

public section

open CategoryTheory TauCeti

universe u

/-- **Every cocharacter of an affine group of finite type over an algebraically closed field is a
cocharacter of a split maximal torus.** -/
theorem BialgHom.exists_splitMaximalTorus_cocharacter_eq {k : Type u} [Field k] [IsAlgClosed k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (r : ℕ) (T : SplitMaximalTorus k H r)
      (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      T.coordinateMap.hom.cocharacter ψ = l := by
  obtain ⟨J, hJ, hJmax⟩ := HopfIdeal.exists_isMaximalTorus_le (FiniteTypeCommHopfAlgCat.of k H)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom l))
  obtain ⟨T, hT⟩ := hJmax.exists_splitMaximalTorus
  exact ⟨_, T, (exists_cocharacter_eq_iff T.surjective).mpr fun x hx ↦
    (HopfIdeal.mem_ker _).mp (hJ (hT ▸ (T.mem_definingIdeal x).mpr hx))⟩
