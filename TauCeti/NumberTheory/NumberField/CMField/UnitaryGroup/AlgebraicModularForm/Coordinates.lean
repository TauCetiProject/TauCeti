/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel

/-!
# Coordinates of algebraic modular forms at a free level

At an open level `K` whose rational class stabilizers are trivial, evaluation at representatives
`c q` of the rational classes `q` identifies the algebraic modular forms of trivial character with
the families of coefficient vectors, one for each class
(`TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelEvalEquiv`). This file reads the
coefficient vectors in coordinates through a linear isomorphism `L : W ≃ (J → ℂ)`, which gives the
forms as a Euclidean space indexed by pairs of a class and a coordinate. With `L` a product of local
changes of coordinates (`Matrix.exists_linearEquiv_vecMul_kroneckerPi_eq`), these are the
coordinates in which the second moment of Poincaré series is computed.

## Main definitions

* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelCoordEquiv`: the forms of trivial
  character at a free open level, as the Euclidean space indexed by classes and coordinates.

## Main results

* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelCoordEquiv_apply`: the coordinate of a
  form at `(q, j)` is the coordinate `j` of its value at `c q`.
* `TauCeti.FramedHermitianSpace.algebraicModularFormsOfLevelCoordEquiv_symm_apply_rep`: the form
  with coordinates `x` takes at `c q` the value with coordinates `x (q, ·)`.

## References

* Adapted from `New.Filling.Fits.sourceFormCoords` in
  `src/New/Spanning/Unfolding/PoincareSeries.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There
  the space, the level and the change of coordinates are those of the filling data; here they are
  arbitrary.
-/

public section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {W : Type*} [AddCommMonoid W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- **Coordinates of forms at a free level.** At an open level with trivial class stabilizers, a
form of trivial character is determined by its values at representatives of the rational classes;
reading each value in coordinates through a linear isomorphism `L : W ≃ (J → ℂ)` identifies the
forms with the vectors indexed by pairs of a class and a coordinate. -/
noncomputable def algebraicModularFormsOfLevelCoordEquiv
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K →
      finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K V.finiteRationalPoints = ⊥)
    {J : Type*} (L : W ≃ₗ[ℂ] (J → ℂ)) :
    V.algebraicModularFormsOfLevel ρ K 1 ≃ₗ[ℂ] EuclideanSpace ℂ (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K × J) :=
  V.algebraicModularFormsOfLevelEvalEquiv ρ hK c hc hfree ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ L) ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ _ ≪≫ₗ LinearEquiv.curry ℂ ℂ _ _).symm

/-- The coordinate of a form at a class `q` and a coordinate `j` is the coordinate `j` of its
value at the representative of `q`. -/
@[simp]
theorem algebraicModularFormsOfLevelCoordEquiv_apply
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K →
      finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K V.finiteRationalPoints = ⊥)
    {J : Type*} (L : W ≃ₗ[ℂ] (J → ℂ)) (φ : V.algebraicModularFormsOfLevel ρ K 1)
    (q : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K)
    (j : J) :
    V.algebraicModularFormsOfLevelCoordEquiv ρ hK c hc hfree L φ (q, j) =
      L (φ.val.val (c q)) j := by
  simp only [algebraicModularFormsOfLevelCoordEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_symm, WithLp.coe_symm_linearEquiv, PiLp.toLp_apply,
    LinearEquiv.coe_curry_symm, Function.uncurry_apply_pair, LinearEquiv.piCongrRight_apply,
    algebraicModularFormsOfLevelEvalEquiv_apply]

/-- The form with prescribed coordinates takes at the representative of `q` the value whose
coordinates are the prescribed ones at `q`. -/
@[simp]
theorem algebraicModularFormsOfLevelCoordEquiv_symm_apply_rep
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K →
      finiteAdelicUnitaryGroup E ι)
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalPoints K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K V.finiteRationalPoints = ⊥)
    {J : Type*} (L : W ≃ₗ[ℂ] (J → ℂ)) (x : EuclideanSpace ℂ (DoubleCoset.Quotient
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K × J))
    (q : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) K) :
    ((V.algebraicModularFormsOfLevelCoordEquiv ρ hK c hc hfree L).symm x).val.val (c q) =
      L.symm fun j ↦ x (q, j) := by
  rw [LinearEquiv.eq_symm_apply]
  funext j
  rw [← V.algebraicModularFormsOfLevelCoordEquiv_apply ρ hK c hc hfree L,
    LinearEquiv.apply_symm_apply]

end TauCeti.FramedHermitianSpace
