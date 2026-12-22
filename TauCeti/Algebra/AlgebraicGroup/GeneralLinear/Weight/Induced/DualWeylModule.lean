/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Induced.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation

/-!
# The polynomial model of the modules induced from the lower triangular Borel subgroup

Let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ` over a commutative ring `R`,
the weight parabolic of a strictly increasing ranking `w`, and let `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` for an
integer vector `d`. The module induced from `χ_d` is

```text
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which `GLₙ` acts by right translation (`GroupLike.leftWeightSubcomodule`). This file identifies
it, together with this action, with a module of polynomials in the `n × n` matrix of variables `y`,
over every commutative ring.

For a vector `e` of natural numbers and an integer `m` with `eᵢ = dᵢ + m`, the dual Weyl module
`TauCeti.dualWeylModule R n e` consists of the polynomials homogeneous of degree `eᵢ` in the
column `i` of `y` and invariant under adding a multiple of an earlier column to a later one. The
map

```text
p ↦ (g ↦ det(g) ^ (-m) · p(gᵀ))
```

is a linear equivalence from it onto `∇(d)`
(`TauCeti.GeneralLinear.dualWeylModuleLowerInducedEquiv`). It carries the action
`p ↦ det(a) ^ (-m) · p(aᵀ y)` of an invertible matrix `a` to right translation by `a`
(`TauCeti.GeneralLinear.rightTranslationAlgHom_dualWeylModuleLowerInducedEquiv`), which is the
action of the rational point `a` on the induced comodule
(`TauCeti.GeneralLinear.lid_endOfPoint_dualWeylModuleLowerInducedEquiv`). For a dominant weight
`λ`, with `m = -λₙ`, it identifies the dual Weyl lattice `∇_R(λ)` with the module induced from
`χ_λ` (`TauCeti.GeneralLinear.dualWeylLatticeLowerInducedEquiv`). In the convention
`F'(g b) = χ(b)⁻¹ F'(g)`, `(a · F')(g) = F'(a⁻¹ g)` of Jantzen, which `F'(g) = F(g⁻¹)` passes to,
the map reads `p ↦ (g ↦ det(g) ^ m · p(g⁻ᵀ))`.

So the module of polynomial semi-invariants, with its basis of standard bideterminants over every
commutative ring (`TauCeti.dualWeylLattice.standardBasis`), is the module induced from the lower
triangular Borel subgroup, as a representation of `GLₙ`.

The equivalence is the composite of `TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv`,
which identifies the dual Weyl module with the functions of right weight `χ_d` for the upper
triangular subgroup, and the inverse of the transposition equivalence
`TauCeti.GeneralLinear.leftWeightTransposeEquiv`. Transposition turns right translation by `a`
into left translation by `aᵀ`
(`TauCeti.GeneralLinear.rightTranslationAlgHom_transposeCoordinateAlgEquiv`), and left
translation acts on dual Weyl polynomials by the row substitution
(`TauCeti.GeneralLinear.UpperTriangular.leftTranslationAlgEquiv_dualWeylModuleEquiv`).

## Main declarations

* `TauCeti.GeneralLinear.rightTranslationAlgHom_transposeCoordinateAlgEquiv`: transposition
  carries right translation by `a` to left translation by `aᵀ`.
* `TauCeti.GeneralLinear.dualWeylModuleLowerInducedEquiv`: the equivalence from the dual Weyl
  module onto the module induced from `B⁻`.
* `TauCeti.GeneralLinear.rightTranslationAlgHom_dualWeylModuleLowerInducedEquiv` and
  `TauCeti.GeneralLinear.lid_endOfPoint_dualWeylModuleLowerInducedEquiv`: its equivariance.
* `TauCeti.GeneralLinear.dualWeylLatticeLowerInducedEquiv`: the dual Weyl lattice of a dominant
  weight is the module induced from `B⁻`.
* `TauCeti.GeneralLinear.lowerInducedStandardBasis`: the basis of the module induced from `B⁻`
  given by the standard bideterminants.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3, II.2.1 and
  Proposition II.2.6.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open WithConv
open scoped Matrix TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Right translation and transposition -/

/-- **Transposition exchanges right and left translations.** For a rational point `a` of `GLₙ`,
right translation by `a` after the coordinate map of transposition `τ` is `τ` after left
translation by the point `a ∘ τ`, whose matrix is `aᵀ`: `F(gᵀ)` translated to `F((g a)ᵀ)` is
`F(aᵀ gᵀ)`. -/
theorem rightTranslationAlgHom_transposeCoordinateAlgEquiv
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (F : coordinateHopfAlgebra R n) :
    HopfAlgebra.rightTranslationAlgHom a (transposeCoordinateAlgEquiv R n F) =
      transposeCoordinateAlgEquiv R n
        (HopfAlgebra.leftTranslationAlgEquiv (toConv (a.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _))) F) := by
  -- Both sides are algebra maps in `F`, so it suffices to compare them on the generic entries.
  have h : (HopfAlgebra.rightTranslationAlgHom a).comp
        (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _) =
      (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _).comp
        (HopfAlgebra.leftTranslationAlgEquiv (toConv (a.ofConv.comp
          (transposeCoordinateAlgEquiv R n : coordinateHopfAlgebra R n →ₐ[R] _)))).toAlgHom := by
    refine coordinateHopfAlgebra_algHom_ext R n fun i j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
      transposeCoordinateAlgEquiv_X, ← genericMatrix_apply, ← genericMatrix_apply,
      rightTranslationAlgHom_genericMatrix, leftTranslationAlgEquiv_genericMatrix,
      Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pointToGeneralLinear_toConv_comp_transposeCoordinateAlgEquiv, Matrix.map_apply,
      Matrix.map_apply, Matrix.transpose_apply, map_mul, AlgEquiv.commutes, mul_comm]
    simp only [genericMatrix_apply, transposeCoordinateAlgEquiv_X]
  exact DFunLike.congr_fun h F

/-! ### The dual Weyl module as the module induced from `B⁻` -/

variable {α : Type*} [LinearOrder α] {w : Fin n → α}

variable (R) in
/-- **The dual Weyl module is the module induced from the lower triangular Borel subgroup.** Let
`B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a
strictly increasing ranking `w`, let `d` be an integer vector and `m` an integer with
`eᵢ = dᵢ + m ≥ 0`. The dual Weyl module of column degrees `e` is linearly equivalent to the module
induced from the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻`, the functions `F` on `GLₙ` with
`F(b g) = χ_d(b) F(g)` for `b` in `B⁻`, by `p ↦ (g ↦ det(g) ^ (-m) · p(gᵀ))`. -/
noncomputable def dualWeylModuleLowerInducedEquiv (hw : StrictMono w) {d : Fin n → ℤ}
    {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m) :
    dualWeylModule R n e ≃ₗ[R]
      (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom :=
  (UpperTriangular.dualWeylModuleEquiv h).trans (leftWeightTransposeEquiv R hw d).symm

/-- The equivalence `dualWeylModuleLowerInducedEquiv` sends a dual Weyl polynomial `p` to the
function `g ↦ p(gᵀ) · det(g) ^ (-m)`. -/
@[simp]
theorem coe_dualWeylModuleLowerInducedEquiv_apply (hw : StrictMono w) {d : Fin n → ℤ}
    {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m) (p : dualWeylModule R n e) :
    (dualWeylModuleLowerInducedEquiv R hw h p : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) *
        ((determinantGroupLike R n ^ (-m) : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) := by
  rw [dualWeylModuleLowerInducedEquiv, LinearEquiv.trans_apply,
    coe_leftWeightTransposeEquiv_symm_apply, UpperTriangular.coe_dualWeylModuleEquiv_apply,
    map_mul, transposeCoordinateAlgEquiv_determinantGroupLike_zpow]

/-- The inverse of `dualWeylModuleLowerInducedEquiv` sends a function `F` to the polynomial
whose function is `g ↦ F(gᵀ) · det(g) ^ m`. -/
@[simp]
theorem coordinateRingMap_dualWeylModuleLowerInducedEquiv_symm_apply (hw : StrictMono w)
    {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (F : (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :
    coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n ((dualWeylModuleLowerInducedEquiv R hw h).symm F)) =
      transposeCoordinateAlgEquiv R n (F : coordinateHopfAlgebra R n) *
        ((determinantGroupLike R n ^ m : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) := by
  rw [dualWeylModuleLowerInducedEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    UpperTriangular.coordinateRingMap_dualWeylModuleEquiv_symm_apply,
    coe_leftWeightTransposeEquiv_apply]

/-- **The polynomial model is equivariant.** The equivalence `dualWeylModuleLowerInducedEquiv`
carries the action `p ↦ det(a) ^ (-m) · p(aᵀ y)` of a rational point `a` of `GLₙ` on dual Weyl
polynomials to right translation by `a` on the module induced from the lower triangular Borel
subgroup. -/
theorem rightTranslationAlgHom_dualWeylModuleLowerInducedEquiv (hw : StrictMono w)
    {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (p : dualWeylModule R n e) :
    HopfAlgebra.rightTranslationAlgHom a
        (dualWeylModuleLowerInducedEquiv R hw h p : coordinateHopfAlgebra R n) =
      a.ofConv ((determinantGroupLike R n ^ (-m) : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) •
        (dualWeylModuleLowerInducedEquiv R hw h
          (DualWeylModule.mulLeftMap (pointToGeneralLinear n a).valᵀ p) :
            coordinateHopfAlgebra R n) := by
  rw [dualWeylModuleLowerInducedEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    coe_leftWeightTransposeEquiv_symm_apply, coe_leftWeightTransposeEquiv_symm_apply,
    rightTranslationAlgHom_transposeCoordinateAlgEquiv,
    UpperTriangular.leftTranslationAlgEquiv_dualWeylModuleEquiv, map_smul,
    pointToGeneralLinear_toConv_comp_transposeCoordinateAlgEquiv, ofConv_toConv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, transposeCoordinateAlgEquiv_determinantGroupLike_zpow]

/-- **The action of rational points on the polynomial model.** On the regular comodule, the
action of a rational point `a` of `GLₙ` on the image of a dual Weyl polynomial `p` under
`dualWeylModuleLowerInducedEquiv` is the image of `det(a) ^ (-m) · p(aᵀ y)`. -/
theorem lid_endOfPoint_dualWeylModuleLowerInducedEquiv (hw : StrictMono w)
    {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (a : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (p : dualWeylModule R n e) :
    TensorProduct.lid R (coordinateHopfAlgebra R n)
        (Comodule.endOfPoint (coordinateHopfAlgebra R n) a.ofConv
          (1 ⊗ₜ[R] (dualWeylModuleLowerInducedEquiv R hw h p : coordinateHopfAlgebra R n))) =
      a.ofConv ((determinantGroupLike R n ^ (-m) : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) •
        (dualWeylModuleLowerInducedEquiv R hw h
          (DualWeylModule.mulLeftMap (pointToGeneralLinear n a).valᵀ p) :
            coordinateHopfAlgebra R n) := by
  rw [Comodule.lid_endOfPoint_regular, rightTranslationAlgHom_dualWeylModuleLowerInducedEquiv]

/-! ### The dual Weyl lattice of a dominant weight -/

variable (R) in
/-- **The dual Weyl lattice of a dominant weight is the module induced from the lower triangular
Borel subgroup.** For a dominant weight `λ` of `GLₙ`, the dual Weyl lattice `∇_R(λ)` is linearly
equivalent to the module induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of the Borel subgroup `B⁻`
of lower triangular matrices, the weight parabolic of a strictly increasing ranking `w`, by
`p ↦ (g ↦ det(g) ^ λₙ · p(gᵀ))`. -/
noncomputable def dualWeylLatticeLowerInducedEquiv (hw : StrictMono w) (l : DominantWeight n) :
    dualWeylLattice R l ≃ₗ[R]
      (weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom :=
  (LinearEquiv.ofEq _ _ (dualWeylLattice_def R l)).trans
    (dualWeylModuleLowerInducedEquiv R hw (m := -l.detShift) fun i ↦ by
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact l.natCast_rowLen_detShiftShape_add_detShift i)

/-- The equivalence `dualWeylLatticeLowerInducedEquiv` sends a member `p` of the dual Weyl
lattice of `λ` to the function `g ↦ p(gᵀ) · det(g) ^ λₙ`. -/
@[simp]
theorem coe_dualWeylLatticeLowerInducedEquiv_apply (hw : StrictMono w) (l : DominantWeight n)
    (p : dualWeylLattice R l) :
    (dualWeylLatticeLowerInducedEquiv R hw l p : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p)) *
        ((determinantGroupLike R n ^ l.detShift : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) := by
  rw [dualWeylLatticeLowerInducedEquiv, LinearEquiv.trans_apply,
    coe_dualWeylModuleLowerInducedEquiv_apply, neg_neg, LinearEquiv.coe_ofEq_apply]

/-- The inverse of `dualWeylLatticeLowerInducedEquiv` sends a function `F` to the polynomial
whose function is `g ↦ F(gᵀ) · det(g) ^ (-λₙ)`. -/
@[simp]
theorem coordinateRingMap_dualWeylLatticeLowerInducedEquiv_symm_apply (hw : StrictMono w)
    (l : DominantWeight n)
    (F : (weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom) :
    coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n ((dualWeylLatticeLowerInducedEquiv R hw l).symm F)) =
      transposeCoordinateAlgEquiv R n (F : coordinateHopfAlgebra R n) *
        ((determinantGroupLike R n ^ (-l.detShift) : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) := by
  rw [dualWeylLatticeLowerInducedEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coordinateRingMap_dualWeylModuleLowerInducedEquiv_symm_apply]

variable (R) in
/-- **The standard basis of the module induced from the lower triangular Borel subgroup.** For a
dominant weight `λ` of `GLₙ`, the module induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of `B⁻` is
free over every commutative ring `R`, with basis the functions `g ↦ det(g) ^ λₙ · b_T(gᵀ)`, `b_T`
the standard bideterminant of a semistandard tableau `T` of shape `λ⁰` with entries smaller than
`n`. -/
noncomputable def lowerInducedStandardBasis (hw : StrictMono w) (l : DominantWeight n) :
    Module.Basis (BoundedSSYT n l.detShiftShape) R
      ((weightParabolicWeightGroupLike R hw.injective l.val).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom) :=
  (dualWeylLattice.standardBasis R l).map (dualWeylLatticeLowerInducedEquiv R hw l)

/-- The member of `lowerInducedStandardBasis` at a semistandard tableau `T` is the function
`g ↦ b_T(gᵀ) · det(g) ^ λₙ`. -/
@[simp]
theorem coe_lowerInducedStandardBasis (hw : StrictMono w) (l : DominantWeight n)
    (T : BoundedSSYT n l.detShiftShape) :
    (lowerInducedStandardBasis R hw l T : coordinateHopfAlgebra R n) =
      transposeCoordinateAlgEquiv R n (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n
          (DualWeylModule.bideterminant R _ (DominantWeight.colLen_zero_detShiftShape_le l)
            (DualWeylModule.ssytFilling T)))) *
        ((determinantGroupLike R n ^ l.detShift : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) := by
  rw [lowerInducedStandardBasis, Module.Basis.map_apply,
    coe_dualWeylLatticeLowerInducedEquiv_apply, dualWeylLattice.coe_standardBasis]

end TauCeti.GeneralLinear
