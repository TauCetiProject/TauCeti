/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Induced.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Opposite
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.PointConjugation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Translation

/-!
# Binary forms are induced from the lower-triangular subgroup of `SL₂`

Let `B⁻ ⊆ SL₂` be the subgroup scheme of lower-triangular matrices over a commutative ring `R`,
the Borel subgroup opposite to the upper-triangular subgroup `B`, and let `ϖ` be its first diagonal
character, `ϖ [[t, 0], [u, t⁻¹]] = t`. With the roots of `B` taken as positive, `ϖ` is the
fundamental dominant weight. For an integer `n`, the functions `f` on `SL₂` with

```text
f(g b) = ϖ(b)⁻ⁿ f(g)  for b in B⁻,        (a • f)(g) = f(a⁻¹ g),
```

form the rational `SL₂`-module `∇(n)` induced from the character `ϖⁿ` of `B⁻`. This file computes
it for every `n`, over every commutative ring:

* for `n = d ≥ 0` it is the module of binary forms of degree `d`: the functions are the
  polynomials `p(x₁₂, x₂₂)` in the second column of the generic matrix
  `[[x₁₁, x₁₂], [x₂₁, x₂₂]]`, with `p` homogeneous of degree `d`
  (`map_columnOrbitHom_two_one_binaryForms_eq_rightWeightSubcomodule`);
* for `n < 0` it is zero
  (`rightWeightSubcomodule_oppositeCoordinateMap_diagonalGroupLike_zpow_eq_bot_of_neg`).

So the induced module is nonzero exactly for the dominant weights, as soon as `R` is nonzero.
Consequently `f ↦ 1 ⊗ S (f(x₁₂, x₂₂))`, with `S` the antipode, is an isomorphism of comodules from
the binary forms `R[x, y]_d`, with `(g • f)(v) = f(g⁻¹ v)`, onto the comodule induced from `ϖᵈ` in
the sense of the cotensor product (`binaryFormsOppositeInducedHom`,
`binaryFormsOppositeInducedHom_bijective`). Under it the counit of Frobenius reciprocity,
evaluation at the identity, is `f ↦ f(0, 1)` (`inducedEval_binaryFormsOppositeInducedHom`), so the
form `yᵈ`, which spans a line of `R[x, y]_d` stable under `B` and has weight `d` there, goes to
the `d`-th power of the lower right entry of the generic matrix, a function with value `1` at the
identity.

The subgroup `B⁻` is the conjugate `w B w⁻¹` of `B` by the Weyl point `w = [[0, -1], [1, 0]]`, and
is described through `B` by `b ↦ w b w⁻¹`
(`TauCeti.SpecialLinear.UpperTriangular.oppositeCoordinateMap`). Under this parametrization `ϖ`
is the inverse of the first diagonal character `χ` of `B`, which is why the statements below are
phrased with `χ`: the functions above are the functions of right weight `χⁿ` for the opposite
coordinate morphism. The results are transported from the upper-triangular subgroup
(`TauCeti.SpecialLinear.binaryFormFunctions_eq_rightWeightSubcomodule`) by right translation by
`w`, which sends the first column `(x₁₁, x₂₁)` of the generic matrix to its second column
`(x₁₂, x₂₂)`.

## Main declarations

All of them are in the namespace `TauCeti.SpecialLinear`.

* `rightTranslationAlgHom_weylPoint_columnOrbitHom_two_zero`: right translation by `w` turns
  evaluation at the first column into evaluation at the second.
* `map_columnOrbitHom_two_one_binaryForms_eq_rightWeightSubcomodule`: the degree-`d` polynomials
  in the second column are exactly the functions with `f(g b) = ϖ(b)⁻ᵈ f(g)` for `b` in `B⁻`.
* `rightWeightSubcomodule_oppositeCoordinateMap_diagonalGroupLike_zpow_eq_bot_of_neg`: there is
  no nonzero function with `f(g b) = ϖ(b)⁻ⁿ f(g)` when `n < 0`.
* `binaryFormsOppositeInducedHom`, with `binaryFormsOppositeInducedHom_bijective`: the isomorphism
  of comodules from the binary forms of degree `d` onto the comodule induced from the character
  `ϖᵈ` of `B⁻`.
* `inducedEval_binaryFormsOppositeInducedHom`: evaluation at the identity is `f ↦ f(0, 1)`.
* `induced_oppositeCoordinateMap_diagonalGroupLike_zpow_eq_bot_of_pos`: the comodule induced from
  `ϖ⁻ⁿ` with `n > 0` is zero.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.16 and Proposition II.2.6.
* J. S. Milne, *Algebraic Groups* (2017), Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.SpecialLinear

universe u

variable {R : Type u} [CommRing R]

attribute [local instance] GeneralLinear.standardComodule standardComodule

/-! ### The second column -/

/-- **Right translation by the Weyl point exchanges the columns.** Right translation by
`w = [[0, -1], [1, 0]]` sends the first column of the generic matrix to its second column, so it
turns evaluation of a polynomial at the first column into evaluation at the second column. -/
theorem rightTranslationAlgHom_weylPoint_columnOrbitHom_two_zero (f : MvPolynomial (Fin 2) R) :
    letI := polynomialComodule R 2
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    HopfAlgebra.rightTranslationAlgHom (weylPoint R) (columnOrbitHom R 2 0 f) =
      columnOrbitHom R 2 1 f := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  rw [columnOrbitHom_apply, columnOrbitHom_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (MvPolynomial.aeval · f) (funext fun i ↦ ?_)
  have h := congrFun (congrFun (map_rightTranslationAlgHom_genericMatrix (weylPoint R)) i) 0
  rw [Matrix.map_apply] at h
  rw [h, pointsMulEquiv_weylPoint, Matrix.mul_apply, Fin.sum_univ_two]
  simp [ModularGroup.coe_S]

/-! ### Functions of weight `ϖ⁻ⁿ` -/

/-- **Binary forms are the functions of weight `ϖ⁻ᵈ` for the lower-triangular subgroup.** The
polynomials of degree `d` in the second column `(x₁₂, x₂₂)` of the generic matrix
`[[x₁₁, x₁₂], [x₂₁, x₂₂]]` of `SL₂` are exactly the functions `f` with `f(g b) = ϖ(b)⁻ᵈ f(g)` for
`b` in the lower-triangular subgroup `B⁻`, where `ϖ` is its first diagonal character. In the
parametrization of `B⁻` by the upper-triangular subgroup, `ϖ⁻¹` is the first diagonal character
`χ` of the latter. This holds over every commutative ring. -/
theorem map_columnOrbitHom_two_one_binaryForms_eq_rightWeightSubcomodule (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    (binaryForms R d).map (columnOrbitHom R 2 1) =
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d).rightWeightSubcomodule
        (UpperTriangular.oppositeCoordinateMap R) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  refine SetLike.ext fun F ↦ ?_
  rw [← GroupLike.rightTranslationAlgHom_inv_mem_rightWeightSubcomodule_iff,
    ← binaryFormFunctions_eq_rightWeightSubcomodule, mem_binaryFormFunctions, Subcomodule.mem_map]
  refine ⟨fun ⟨f, hf, hfF⟩ ↦ ⟨f, mem_binaryForms.mp hf, ?_⟩, fun ⟨f, hf, hfF⟩ ↦
    ⟨f, mem_binaryForms.mpr hf, ?_⟩⟩
  · rw [← hfF, ← rightTranslationAlgHom_weylPoint_columnOrbitHom_two_zero,
      HopfAlgebra.rightTranslationAlgHom_inv_rightTranslationAlgHom]
  · rw [← rightTranslationAlgHom_weylPoint_columnOrbitHom_two_zero, hfF,
      HopfAlgebra.rightTranslationAlgHom_rightTranslationAlgHom_inv]

/-- **No functions of negative weight.** For `n < 0` the only function `f` on `SL₂` with
`f(g b) = ϖ(b)⁻ⁿ f(g)` for `b` in the lower-triangular subgroup is zero. -/
theorem rightWeightSubcomodule_oppositeCoordinateMap_diagonalGroupLike_zpow_eq_bot_of_neg {n : ℤ}
    (hn : n < 0) :
    (UpperTriangular.diagonalGroupLike R 2 0 ^ n).rightWeightSubcomodule
      (UpperTriangular.oppositeCoordinateMap R) = ⊥ := by
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  refine eq_bot_iff.mpr fun F hF ↦ Subcomodule.mem_bot.mpr ?_
  -- The right translate of `F` by `w⁻¹` has weight `χⁿ` for the upper-triangular subgroup.
  rw [← GroupLike.rightTranslationAlgHom_inv_mem_rightWeightSubcomodule_iff,
    rightWeightSubcomodule_diagonalGroupLike_zpow_eq_bot_of_neg hn, Subcomodule.mem_bot] at hF
  exact HopfAlgebra.rightTranslationAlgHom_injective _ (hF.trans (map_zero _).symm)

/-! ### The induced comodules -/

variable (R) in
/-- **Binary forms are induced from the lower-triangular subgroup.** The comodule morphism
`f ↦ 1 ⊗ S (f(x₁₂, x₂₂))` from the binary forms of degree `d` to the comodule induced from the
character `ϖᵈ` of the lower-triangular subgroup `B⁻` of `SL₂`, where `(x₁₂, x₂₂)` is the second
column of the generic matrix `[[x₁₁, x₁₂], [x₂₁, x₂₂]]` and `S` the antipode. In the
parametrization of `B⁻` by the upper-triangular subgroup, `ϖᵈ` is the character `χ⁻ᵈ` of the
latter. It is bijective (`binaryFormsOppositeInducedHom_bijective`). -/
noncomputable def binaryFormsOppositeInducedHom (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R d)
      (Comodule.induced (UpperTriangular.oppositeCoordinateMap R).toCoalgHom R) :=
  letI := polynomialComodule R 2
  letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
    (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
  (Comodule.inducedPointConjugationHom ((UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹)
    (UpperTriangular.coordinateMap R 2).hom (weylPoint R)).comp (binaryFormsInducedHom R d)

/-- The comparison `binaryFormsOppositeInducedHom` sends a binary form `f` to
`1 ⊗ S (f(x₁₂, x₂₂))`, where `(x₁₂, x₂₂)` is the second column of the generic matrix. -/
theorem coe_binaryFormsOppositeInducedHom_apply {d : ℕ} (f : binaryForms R d) :
    letI := polynomialComodule R 2
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    (binaryFormsOppositeInducedHom R d f : R ⊗[R] coordinateHopfAlgebra R 2) =
      (1 : R) ⊗ₜ[R] HopfAlgebra.antipode R (columnOrbitHom R 2 1 (f : MvPolynomial (Fin 2) R)) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  rw [binaryFormsOppositeInducedHom, Comodule.Hom.comp_apply,
    Comodule.coe_inducedPointConjugationHom_apply, coe_binaryFormsInducedHom_apply,
    TensorProduct.lid_tmul, one_smul, TauCeti.HopfAlgebra.antipode_antipode,
    rightTranslationAlgHom_weylPoint_columnOrbitHom_two_zero]

/-- **The binary forms of degree `d` are the comodule induced from `ϖᵈ`**: the comparison
`binaryFormsOppositeInducedHom` with the comodule induced from the lower-triangular subgroup is
bijective, over every commutative ring. -/
theorem binaryFormsOppositeInducedHom_bijective (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    Function.Bijective (binaryFormsOppositeInducedHom R d) :=
  (Comodule.inducedPointConjugationHom_bijective _ _ _).comp (binaryFormsInducedHom_bijective d)

/-- **Evaluation at the identity.** Under `binaryFormsOppositeInducedHom`, the counit of Frobenius
reciprocity `Comodule.inducedEval` is the value `f(0, 1)` of a binary form at the second basis
vector, that is, its coefficient of `yᵈ`. -/
theorem inducedEval_binaryFormsOppositeInducedHom {d : ℕ} (f : binaryForms R d) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    letI := Comodule.Corestrict
      (M := Comodule.induced (UpperTriangular.oppositeCoordinateMap R).toCoalgHom R)
      (UpperTriangular.oppositeCoordinateMap R).toCoalgHom
    Comodule.inducedEval (UpperTriangular.oppositeCoordinateMap R).toCoalgHom
        (binaryFormsOppositeInducedHom R d f) =
      MvPolynomial.eval ![0, 1] (f : MvPolynomial (Fin 2) R) := by
  let _ := polynomialComodule R 2
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  -- The function attached to the image of `f` is `f(x₁₂, x₂₂)`, `f` at the second column.
  have hf : (Comodule.inducedGroupLikeLeftRegularHom
      ((UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹) (UpperTriangular.oppositeCoordinateMap R)
        (binaryFormsOppositeInducedHom R d f) : coordinateHopfAlgebra R 2) =
      columnOrbitHom R 2 1 (f : MvPolynomial (Fin 2) R) := by
    rw [Comodule.coe_inducedGroupLikeLeftRegularHom_apply, coe_binaryFormsOppositeInducedHom_apply]
    simp [TauCeti.HopfAlgebra.antipode_antipode]
  rw [← Comodule.counit_inducedGroupLikeLeftRegularHom, hf, counit_columnOrbitHom]
  refine congrArg (MvPolynomial.eval · (f : MvPolynomial (Fin 2) R)) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- **The highest weight vector is normalized.** The form `yᵈ`, which spans a line of the binary
forms of degree `d` stable under the upper-triangular subgroup, corresponds under
`binaryFormsOppositeInducedHom` to a function with value `1` at the identity. -/
theorem inducedEval_binaryFormsOppositeInducedHom_X_one_pow (d : ℕ) :
    letI := polynomialComodule R 2
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
    letI := Comodule.Corestrict
      (M := Comodule.induced (UpperTriangular.oppositeCoordinateMap R).toCoalgHom R)
      (UpperTriangular.oppositeCoordinateMap R).toCoalgHom
    Comodule.inducedEval (UpperTriangular.oppositeCoordinateMap R).toCoalgHom
        (binaryFormsOppositeInducedHom R d ⟨MvPolynomial.X 1 ^ d, X_one_pow_mem_binaryForms⟩) =
      1 := by
  rw [inducedEval_binaryFormsOppositeInducedHom]
  simp

/-- **Induction from a non-dominant weight vanishes.** For `n > 0` the comodule induced from the
character `ϖ⁻ⁿ` of the lower-triangular subgroup of `SL₂` is zero: its functions satisfy
`f(g b) = ϖ(b)ⁿ f(g)`. In the parametrization of the lower-triangular subgroup by the
upper-triangular subgroup, `ϖ⁻ⁿ` is the character `χⁿ` of the latter. -/
theorem induced_oppositeCoordinateMap_diagonalGroupLike_zpow_eq_bot_of_pos {n : ℤ} (hn : 0 < n) :
    letI := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
      (UpperTriangular.diagonalGroupLike R 2 0 ^ n)
    Comodule.induced (UpperTriangular.oppositeCoordinateMap R).toCoalgHom R = ⊥ := by
  let _ := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
    (UpperTriangular.diagonalGroupLike R 2 0 ^ n)
  -- The comodule induced along the upper-triangular subgroup is zero and maps onto this one.
  refine eq_bot_iff.mpr fun t ht ↦ ?_
  obtain ⟨s, hs⟩ := (Comodule.inducedPointConjugationHom_bijective
    (UpperTriangular.diagonalGroupLike R 2 0 ^ n) (UpperTriangular.coordinateMap R 2).hom
    (weylPoint R)).surjective ⟨t, ht⟩
  have hs0 : s = 0 := Subtype.ext <| Subcomodule.mem_bot.mp <| by
    rw [← induced_diagonalGroupLike_zpow_eq_bot_of_pos hn]
    exact s.property
  rw [hs0, map_zero] at hs
  exact Subcomodule.mem_bot.mpr (congrArg Subtype.val hs).symm

end TauCeti.SpecialLinear
