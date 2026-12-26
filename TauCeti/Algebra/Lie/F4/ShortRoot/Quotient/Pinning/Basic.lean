/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.Quotient.Action
public import TauCeti.LinearAlgebra.RootSystem.RootLength

/-!
# Pinned coordinates on the modular F4 quotient

This file fixes the coordinate identification between the long-root quotient and the short-root
ideal.  It also records the elementary reversal and exponent data for the special isogeny on the
eight signed simple roots.  The actual first- and second-order column comparison is built on this
normalization.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Memoirs AMS 80 (1968), §11.
* R. W. Carter, *Simple Groups of Lie Type*, §12.3.
-/

public section

namespace TauCeti.F4ShortRoot

/-- The length-exchanging involution of the positive and negative numbered simple roots. -/
@[expose] def isogenyReverse : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 :=
  Sum.map Fin.revPerm Fin.revPerm

/-- The parameter exponent of a numbered simple root under the special isogeny. -/
@[expose] def isogenyExponent : Fin 4 ⊕ Fin 4 → ℕ :=
  Sum.elim ![1, 1, 2, 2] ![1, 1, 2, 2]

/-- Reversal carries the positive simple root at a node to the positive simple root at the
reversed node. -/
@[simp] theorem isogenyReverse_inl (j : Fin 4) : isogenyReverse (.inl j) = .inl j.rev :=
  rfl

/-- Reversal carries the negative simple root at a node to the negative simple root at the
reversed node. -/
@[simp] theorem isogenyReverse_inr (j : Fin 4) : isogenyReverse (.inr j) = .inr j.rev :=
  rfl

/-- A negative simple root has the same special-isogeny parameter exponent as its positive
counterpart. -/
theorem isogenyExponent_inr (j : Fin 4) :
    isogenyExponent (.inr j) = isogenyExponent (.inl j) :=
  rfl

/-- The special-isogeny parameter exponent is one at the two long nodes `0` and `1`. -/
@[simp] theorem isogenyExponent_inl_castAdd (i : Fin 2) :
    isogenyExponent (.inl (i.castAdd 2)) = 1 := by
  revert i
  decide

/-- The special-isogeny parameter exponent is two at the two short nodes `2` and `3`. -/
@[simp] theorem isogenyExponent_inl_addNat (i : Fin 2) :
    isogenyExponent (.inl (i.addNat 2)) = 2 := by
  revert i
  decide

/-- The special-isogeny parameter exponent at a positive simple root is one at the long and two
at the short simple roots of `F₄`. -/
theorem isogenyExponent_inl_eq_ite (i : Fin DynkinType.F4.rank) :
    isogenyExponent (.inl i) = if DynkinType.F4.IsLongSimpleRoot i then 1 else 2 := by
  revert i
  decide

/-- Each special-isogeny parameter exponent is one or two. -/
theorem isogenyExponent_eq_one_or_two (k : Fin 4 ⊕ Fin 4) :
    isogenyExponent k = 1 ∨ isogenyExponent k = 2 := by
  revert k
  decide

/-- Reversal of the signed simple-root labels is involutive. -/
@[simp] theorem isogenyReverse_isogenyReverse (k : Fin 4 ⊕ Fin 4) :
    isogenyReverse (isogenyReverse k) = k := by
  revert k
  decide

/-- The exponents on two successively reversed labels multiply to two. -/
theorem isogenyExponent_mul_isogenyExponent_eq_two (k : Fin 4 ⊕ Fin 4) :
    isogenyExponent k * isogenyExponent (isogenyReverse k) = 2 := by
  revert k
  decide

end TauCeti.F4ShortRoot

namespace TauCeti.DynkinType

open TauCeti.F4ShortRoot
open _root_.LieAlgebra
open LieModule

noncomputable section

/-- The coordinate identification from the long-root quotient to the short-root ideal.  Both
sides use the same `Fin 26` labels, already normalized by the special root permutation. -/
noncomputable def f4ShortRootQuotientToIdealEquiv :
    (f4ModularChevalleyLieAlgebra ⧸ f4ShortRootSubspace) ≃ₗ[ZMod 2]
      f4ShortRootLieIdeal :=
  f4ShortRootQuotientBasis.equiv f4ShortRootLieIdealBasis (Equiv.refl (Fin 26))

@[simp] theorem f4ShortRootQuotientToIdealEquiv_basis (a : Fin 26) :
    f4ShortRootQuotientToIdealEquiv (f4ShortRootQuotientBasis a) =
      f4ShortRootLieIdealBasis a := by
  exact Module.Basis.equiv_apply f4ShortRootQuotientBasis a
    f4ShortRootLieIdealBasis (Equiv.refl (Fin 26))

/-- The canonical ambient lift of a quotient coordinate. -/
noncomputable def f4ShortRootQuotientLift (a : Fin 26) :
    f4ModularChevalleyLieAlgebra :=
  f4ModularChevalleyBasis (f4LongRootBasisCoordinate a)

@[simp] theorem f4ShortRootQuotientLift_eq_basis (a : Fin 26) :
    f4ShortRootQuotientLift a =
      f4ModularChevalleyBasis (f4LongRootBasisCoordinate a) := by
  rfl

/-- The canonical lift of a root coordinate of the quotient is the root vector of its preimage
under the special root permutation. -/
theorem f4ShortRootQuotientLift_symm_inl (i : F4ShortRootIndex) :
    f4ShortRootQuotientLift (f4ShortRootWeightIndexEquiv.symm (Sum.inl i)) =
      f4ModularRootVector (f4SpecialIsogenyIndexEquiv i) := by
  rw [f4ShortRootQuotientLift_eq_basis, f4LongRootBasisCoordinate_symm_inl,
    f4ModularChevalleyBasis_inl_eq_rootVector, f4PinnedRootIndex_f4KillingRootLabel]

theorem f4ShortRootSubspace_mkQ_quotientLift (a : Fin 26) :
    f4ShortRootSubspace.mkQ (f4ShortRootQuotientLift a) =
      f4ShortRootQuotientBasis a := by
  exact (f4ShortRootQuotientBasis_apply a).symm

/-- The quotient projection on a canonical ambient basis lift, in simplifier normal form. -/
@[simp] theorem f4ShortRootSubspace_mkQ_basisLift (a : Fin 26) :
    Submodule.Quotient.mk
        (f4ModularChevalleyBasis (f4LongRootBasisCoordinate a)) =
      f4ShortRootQuotientBasis a := by
  simpa only [f4ShortRootQuotientLift_eq_basis, Submodule.mkQ_apply] using
    f4ShortRootSubspace_mkQ_quotientLift a

theorem f4ShortRootQuotientToIdealEquiv_mkQ_quotientLift (a : Fin 26) :
    f4ShortRootQuotientToIdealEquiv
        (f4ShortRootSubspace.mkQ (f4ShortRootQuotientLift a)) =
      f4ShortRootLieIdealBasis a := by
  simpa only [f4ShortRootSubspace_mkQ_quotientLift] using
    f4ShortRootQuotientToIdealEquiv_basis a

/-- Evaluation of the quotient-to-ideal equivalence on a long root vector. -/
theorem f4ShortRootQuotientToIdealEquiv_mkQ_rootVector
    (γ : Fin 48) (hγ : f4Length γ = 2) :
    f4ShortRootQuotientToIdealEquiv
        (f4ShortRootSubspace.mkQ (f4ModularRootVector γ)) =
      f4ShortRootLieIdealBasis
        (f4ShortRootWeightIndexEquiv.symm (Sum.inl
          ⟨f4SpecialIsogenyIndexEquiv γ, by
            exact (f4Length_f4SpecialIsogenyIndexEquiv_eq_one_iff γ).2 hγ⟩)) := by
  let i : F4ShortRootIndex :=
    ⟨f4SpecialIsogenyIndexEquiv γ, by
      exact (f4Length_f4SpecialIsogenyIndexEquiv_eq_one_iff γ).2 hγ⟩
  have hq := f4ShortRootSubspace_mkQ_rootVector_eq_quotientBasis γ hγ
  calc
    _ = f4ShortRootQuotientToIdealEquiv
        (f4ShortRootQuotientBasis
          (f4ShortRootWeightIndexEquiv.symm (Sum.inl i))) :=
      congrArg f4ShortRootQuotientToIdealEquiv hq
    _ = _ := f4ShortRootQuotientToIdealEquiv_basis _

/-- The first-order quotient column of a numbered signed simple root. -/
noncomputable def f4ShortRootQuotientFirstColumn
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ModularChevalleyLieAlgebra ⧸ f4ShortRootSubspace :=
  f4ShortRootSubspace.mkQ
    ⁅f4ModularRootVector (f4SignedSimpleRootIndex k), f4ShortRootQuotientLift a⁆

@[simp] theorem f4ShortRootQuotientFirstColumn_eq
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootQuotientFirstColumn k a =
      f4ShortRootSubspace.mkQ
        ⁅f4ModularRootVector (f4SignedSimpleRootIndex k),
          f4ShortRootQuotientLift a⁆ := by
  rfl

/-- The second divided-power quotient column of a numbered signed simple root. -/
noncomputable def f4ShortRootQuotientDividedSquareColumn
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ModularChevalleyLieAlgebra ⧸ f4ShortRootSubspace :=
  f4ShortRootSubspace.mkQ
    (f4ModularDividedAdjointSquare k (f4ShortRootQuotientLift a))

@[simp] theorem f4ShortRootQuotientDividedSquareColumn_eq
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootQuotientDividedSquareColumn k a =
      f4ShortRootSubspace.mkQ
        (f4ModularDividedAdjointSquare k (f4ShortRootQuotientLift a)) := by
  rfl

/-- The first-order column on the short-root ideal, in its canonical coordinates. -/
noncomputable def f4ShortRootIdealFirstColumn
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) : f4ShortRootLieIdeal :=
  f4ShortRootSignedSimpleAdjoint k (f4ShortRootLieIdealBasis a)

@[simp] theorem f4ShortRootIdealFirstColumn_apply
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootIdealFirstColumn k a =
      f4ShortRootSignedSimpleAdjoint k (f4ShortRootLieIdealBasis a) := by
  rfl

theorem coe_f4ShortRootIdealFirstColumn
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    (f4ShortRootIdealFirstColumn k a : f4ModularChevalleyLieAlgebra) =
      ⁅f4ModularRootVector (f4SignedSimpleRootIndex k),
        (f4ShortRootLieIdealBasis a : f4ModularChevalleyLieAlgebra)⁆ := by
  unfold f4ShortRootIdealFirstColumn
  exact coe_f4ShortRootSignedSimpleAdjoint_apply _ _

/-- The second divided-power column on the short-root ideal, in its canonical coordinates. -/
noncomputable def f4ShortRootIdealDividedSquareColumn
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) : f4ShortRootLieIdeal :=
  f4ShortRootDividedAdjointSquare k (f4ShortRootLieIdealBasis a)

@[simp] theorem f4ShortRootIdealDividedSquareColumn_apply
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootIdealDividedSquareColumn k a =
      f4ShortRootDividedAdjointSquare k (f4ShortRootLieIdealBasis a) := by
  rfl

/-- The ideal divided-square column vanishes when the ambient divided square of the basis vector
does. -/
theorem f4ShortRootIdealDividedSquareColumn_eq_zero
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26)
    (h : f4ModularDividedAdjointSquare k
      (f4ShortRootLieIdealBasis a : f4ModularChevalleyLieAlgebra) = 0) :
    f4ShortRootIdealDividedSquareColumn k a = 0 := by
  simp only [f4ShortRootIdealDividedSquareColumn_apply]
  exact Subtype.ext ((f4ModularDividedAdjointSquare_basis k a).symm.trans h)

/-- The ideal's first-order canonical column is the corresponding sparse root-matrix column. -/
theorem f4ShortRootIdealFirstColumn_eq
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootIdealFirstColumn k a =
      (f4SimpleRootCoeff k a : ZMod 2) •
        f4ShortRootLieIdealBasis (f4SimpleRootTarget k a) :=
  f4ShortRootSignedSimpleAdjoint_basis k a

/-- The ideal's second divided-power canonical column is the corresponding sparse matrix
column. -/
theorem f4ShortRootIdealDividedSquareColumn_eq
    (k : Fin 4 ⊕ Fin 4) (a : Fin 26) :
    f4ShortRootIdealDividedSquareColumn k a =
      (f4DividedSquareCoeff k a : ZMod 2) •
        f4ShortRootLieIdealBasis (f4DividedSquareTarget k a) := by
  exact f4ShortRootDividedAdjointSquare_basis k a

/-- A short signed-simple source has zero first-order action on every quotient coordinate. -/
theorem f4ShortRootQuotientToIdealEquiv_firstColumn_eq_zero_of_short
    (k : Fin 4 ⊕ Fin 4)
    (hk : f4Length (f4SignedSimpleRootIndex k) = 1)
    (a : Fin 26) :
    f4ShortRootQuotientToIdealEquiv
        (f4ShortRootQuotientFirstColumn k a) = 0 := by
  have hzero : f4ShortRootQuotientFirstColumn k a = 0 := by
    exact f4ShortRootSubspace_mkQ_lie_rootVector_eq_zero_of_short
      (f4SignedSimpleRootIndex k) hk (f4ShortRootQuotientLift a)
  calc
    _ = f4ShortRootQuotientToIdealEquiv 0 :=
      congrArg f4ShortRootQuotientToIdealEquiv hzero
    _ = 0 := map_zero f4ShortRootQuotientToIdealEquiv

/-- The special root permutation reverses the numbered signed simple roots. -/
theorem f4SpecialIsogenyIndexEquiv_f4SignedSimpleRootIndex
    (k : Fin 4 ⊕ Fin 4) :
    f4SpecialIsogenyIndexEquiv (f4SignedSimpleRootIndex k) =
      f4SignedSimpleRootIndex (isogenyReverse k) := by
  have hpos (i : Fin 4) :
      f4SpecialIsogenyIndexEquiv (Fin.castAdd 44 i) = Fin.castAdd 44 i.rev := by
    simp [lengthPermF4_apply]
  rcases k with i | i <;>
    simp only [isogenyReverse, Sum.map_inl, Sum.map_inr, f4SignedSimpleRootIndex_inl,
      f4SignedSimpleRootIndex_inr, Fin.revPerm_apply,
      f4SpecialIsogenyIndexEquiv_f4OppositeRootIndex, hpos]

/-- If the special-isogeny images of three roots satisfy `γ' = β' + α'`, with `α'` the image of the
signed simple root `k`, then the ideal first-order column of the reversed label sends the
short-root basis vector at `β'` to the one at `γ'`. -/
theorem f4ShortRootIdealFirstColumn_eq_basis_of_specialMap_add
    (k : Fin 4 ⊕ Fin 4) (iβ iγ : F4ShortRootIndex)
    (hadd : f4SimplyConnectedRootDatum.root iγ.val =
      f4SimplyConnectedRootDatum.root iβ.val +
        f4SimplyConnectedRootDatum.root
          (f4SpecialIsogenyIndexEquiv (f4SignedSimpleRootIndex k))) :
    f4ShortRootIdealFirstColumn (isogenyReverse k)
        (f4ShortRootWeightIndexEquiv.symm (Sum.inl iβ)) =
      f4ShortRootLieIdealBasis (f4ShortRootWeightIndexEquiv.symm (Sum.inl iγ)) := by
  obtain ⟨β, hβ⟩ := iβ
  obtain ⟨γ, hγ⟩ := iγ
  have hsigned := congrArg (fun δ => f4ShortRootAdjoint (f4ModularRootVector δ)
      (f4ShortRootLieIdealBasis (f4ShortRootWeightIndexEquiv.symm (Sum.inl ⟨β, hβ⟩))))
    (f4SpecialIsogenyIndexEquiv_f4SignedSimpleRootIndex k)
  exact ((f4ShortRootIdealFirstColumn_apply _ _).trans
    (f4ShortRootSignedSimpleAdjoint_apply _ _)).trans
    (hsigned.symm.trans (f4ShortRootAdjoint_rootVector_of_add_eq_short _ β γ hβ hγ hadd))

/-- The special root permutation also reverses the opposite signed-simple indices. -/
theorem f4SpecialIsogenyIndexEquiv_opposite_f4SignedSimpleRootIndex
    (k : Fin 4 ⊕ Fin 4) :
    f4SpecialIsogenyIndexEquiv (f4OppositeRootIndex (f4SignedSimpleRootIndex k)) =
      f4OppositeRootIndex (f4SignedSimpleRootIndex (isogenyReverse k)) :=
  (f4SpecialIsogenyIndexEquiv_f4OppositeRootIndex _).trans
    (congrArg f4OppositeRootIndex (f4SpecialIsogenyIndexEquiv_f4SignedSimpleRootIndex k))

end

end TauCeti.DynkinType
