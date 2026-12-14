/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Divisibility
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LeadingTerm
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UpperTriangular.Invertible

/-!
# Dual Weyl modules are the induced modules of `GLₙ`

Let `B ⊆ GLₙ` be the subgroup scheme of upper-triangular matrices over a commutative ring `R`. An
integer vector `d` gives the character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B`
(`TauCeti.GeneralLinear.UpperTriangular.weightGroupLike`). The functions `f` on `GLₙ` with

```text
f(g b) = χ_d(b) f(g),        (a • f)(g) = f(a⁻¹ g),
```

form the rational `GLₙ`-module induced from the character `χ_d⁻¹` of `B`
(`GroupLike.rightWeightSubcomodule`, `TauCeti.Comodule.inducedGroupLikeLeftRegularHom`). This file
computes it for every `d`, over every commutative ring:

* for a vector `e` of natural numbers, the functions of weight `χ_e` are the dual Weyl polynomials
  of column degrees `e` in the matrix coordinates
  (`mem_rightWeightSubcomodule_weightGroupLike_natCast_iff`): in particular they are polynomial,
  and a polynomial has weight `χ_e` exactly when it is homogeneous of degree `eₛ` in each column
  `s` and invariant under the column operations
  (`coordinateRingMap_mem_rightWeightSubcomodule_iff`);
* for an integer vector `d` and an integer `m` with `d + m ≥ 0`, the functions of weight `χ_d`
  are the dual Weyl polynomials of column degrees `d + m`, divided by `det ^ m`
  (`mem_rightWeightSubcomodule_weightGroupLike_iff`, `dualWeylModuleEquiv`);
* there is no nonzero function of weight `χ_d` unless `d` is weakly decreasing
  (`rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone`), and over a nonzero ring there
  is one exactly when `d` is weakly decreasing
  (`rightWeightSubcomodule_weightGroupLike_ne_bot_iff`);
* for a dominant weight `λ` of `GLₙ` the functions of weight `χ_λ` form the dual Weyl lattice
  `∇_R(λ)` (`dualWeylLatticeEquiv`): a free module of finite rank, the Weyl dimension of `λ`
  (`finrank_rightWeightSubcomodule_weightGroupLike`).

Consequently the comodule induced from the character `χ_d` of `B`, in the sense of the cotensor
product, is zero unless `d` is weakly increasing (`induced_weightGroupLike_eq_bot_of_not_monotone`),
and over a nonzero ring it is nonzero exactly when `d` is weakly increasing
(`induced_weightGroupLike_ne_bot_iff`).

The following comparison with the usual normalization is informal. The roots of `B` are the
characters `εᵢ - εⱼ` with `i < j`. If they are taken as the negative roots, the dominant weights
are the weakly increasing vectors, and the last statement is the dominance criterion: the module
induced from a character of `B` is nonzero exactly for the dominant characters.

## Main declarations

* `TauCeti.GeneralLinear.UpperTriangular.coordinateRingMap_mem_rightWeightSubcomodule_iff`: a
  polynomial function has weight `χ_e` exactly when it is a dual Weyl polynomial of column
  degrees `e`.
* `TauCeti.GeneralLinear.UpperTriangular.mem_rightWeightSubcomodule_weightGroupLike_iff`: the
  functions of weight `χ_d` are the dual Weyl polynomials of column degrees `d + m`, divided by
  `det ^ m`.
* `TauCeti.GeneralLinear.UpperTriangular.dualWeylModuleEquiv` and
  `TauCeti.GeneralLinear.UpperTriangular.dualWeylLatticeEquiv`: the linear equivalences from the
  dual Weyl module, and from the dual Weyl lattice of a dominant weight, onto the functions of
  the corresponding weight.
* `TauCeti.GeneralLinear.UpperTriangular.rightWeightSubcomodule_weightGroupLike_ne_bot_iff` and
  `TauCeti.GeneralLinear.UpperTriangular.induced_weightGroupLike_ne_bot_iff`: the dominance
  criteria.
* `TauCeti.GeneralLinear.UpperTriangular.finrank_rightWeightSubcomodule_weightGroupLike`: the rank
  of the functions of a dominant weight is its Weyl dimension.

## Implementation notes

Right translation of a polynomial function by an upper-triangular matrix `b` is the evaluation at
the product `x * b` with the generic matrix `x`, so a dual Weyl polynomial has weight `χ_e` by
`TauCeti.DualWeylModule.aeval_mul_of_isUpperTriangular`. Conversely, a polynomial function of
weight `χ_e` satisfies the semi-invariance identity at the generic point of `GLₙ` and every
invertible upper-triangular matrix over the Laurent polynomials on its coordinate algebra, which
detects dual Weyl polynomials
(`TauCeti.DualWeylModule.mem_dualWeylModule_of_forall_isUnit_det_aeval_mul`). An arbitrary
function of weight `χ_e` becomes polynomial after multiplication by a power `det ^ k` of the
determinant, which shifts its weight to `e + k`; a dual Weyl polynomial of column degrees `e + k`
is divisible by `det ^ k`
(`TauCeti.DualWeylModule.mem_dualWeylModule_add_iff_exists_eq_det_pow_mul`), so the function was
polynomial.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.1 and Proposition II.2.6.
* J. A. Green, *Polynomial Representations of GLₙ*, Chapter 4.
* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open WithConv
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.GeneralLinear.UpperTriangular

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Polynomial functions of a natural weight -/

/-- **Dual Weyl polynomials are weight functions.** A dual Weyl polynomial of column degrees `e`,
as a function on `GLₙ`, has right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ eᵢ` of the upper-triangular
subgroup. -/
theorem coordinateRingMap_mem_rightWeightSubcomodule {e : Fin n → ℕ}
    {p : MvPolynomial (Fin n × Fin n) R} (hp : p ∈ dualWeylModule R n e) :
    coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) ∈
      (weightGroupLike R n fun i ↦ (e i : ℤ)).rightWeightSubcomodule (coordinateMap R n).hom := by
  -- `(id ⊗ q) ∘ Δ` is the evaluation at the product of the generic matrix `x ⊗ 1` of `GLₙ` and
  -- the upper triangular generic matrix `1 ⊗ q x` of the subgroup.
  let Y : Matrix (Fin n) (Fin n)
      (GeneralLinear.coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n) :=
    (genericMatrix R n).map (Algebra.TensorProduct.includeLeft (R := R) (S := R))
  let B : Matrix (Fin n) (Fin n)
      (GeneralLinear.coordinateHopfAlgebra R n ⊗[R] coordinateHopfAlgebra R n) :=
    ((genericMatrix R n).map (coordinateMap R n).hom).map
      (Algebra.TensorProduct.includeRight (R := R))
  have hB : B.IsUpperTriangular :=
    (isUpperTriangular_map_coordinateMap_genericMatrix R n).map _
  have hcomp : ((Algebra.TensorProduct.map (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R n))
      ((coordinateMap R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        coordinateHopfAlgebra R n)).comp
      (Bialgebra.comulAlgHom R (GeneralLinear.coordinateHopfAlgebra R n))).comp
        ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n)) =
      MvPolynomial.aeval fun ij : Fin n × Fin n ↦ (Y * B) ij.1 ij.2 :=
    MvPolynomial.algHom_ext fun ij ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        Bialgebra.comulAlgHom_apply, coordinateHopfAlgebra_comul_X, map_sum]
      simp [Y, B, Matrix.mul_apply]
  have hY : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ Y ij.1 ij.2) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R)).comp
        ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n)) :=
    MvPolynomial.algHom_ext fun ij ↦ by simp [Y]
  rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul]
  refine (congr($hcomp p)).trans ?_
  have hdiag : ∏ i, B i i ^ e i = Algebra.TensorProduct.includeRight (R := R)
      (weightGroupLike R n (fun i ↦ (e i : ℤ)) : coordinateHopfAlgebra R n) := by
    rw [val_weightGroupLike_natCast, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [B]
  rw [DualWeylModule.aeval_mul_of_isUpperTriangular hp Y hB, hY, hdiag]
  simp

/-- **Polynomial weight functions are dual Weyl polynomials.** If the function on `GLₙ` of a
polynomial `p` in the matrix coordinates has right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ eᵢ` of the
upper-triangular subgroup, then `p` is a dual Weyl polynomial of column degrees `e`. -/
theorem mem_dualWeylModule_of_coordinateRingMap_mem_rightWeightSubcomodule {e : Fin n → ℕ}
    {p : MvPolynomial (Fin n × Fin n) R}
    (hp : coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) ∈
      (weightGroupLike R n fun i ↦ (e i : ℤ)).rightWeightSubcomodule (coordinateMap R n).hom) :
    p ∈ dualWeylModule R n e := by
  refine DualWeylModule.mem_dualWeylModule_of_forall_isUnit_det_aeval_mul (genericMatrix R n)
    (fun p₁ p₂ h ↦ ?_) fun B hB hdet ↦ ?_
  · rw [aeval_genericMatrix, aeval_genericMatrix] at h
    exact coordinateRingMap_injective R n ((coordinateHopfAlgebraAlgEquiv R n).injective h)
  · -- Translate the generic point `g` of `GLₙ`, with values in the Laurent polynomials over its
    -- coordinate algebra, by the point `b` of the upper-triangular subgroup with matrix `B`.
    let g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
        (GeneralLinear.coordinateHopfAlgebra R n)[T;T⁻¹]) :=
      toConv (IsScalarTower.toAlgHom R _ _)
    let b : upperTriangularGroup (Fin n) (GeneralLinear.coordinateHopfAlgebra R n)[T;T⁻¹] :=
      ⟨Matrix.GeneralLinearGroup.mk'' B hdet, UpperTriangularGroup.mem_iff.mpr hB⟩
    have hg (x : GeneralLinear.coordinateHopfAlgebra R n) :
        g.ofConv x = LaurentPolynomial.C x := (rfl)
    have key := ofConv_mul_of_mem_rightWeightSubcomodule hp g b
    rw [val_characterValue_weightGroupLike_natCast, MulEquiv.apply_symm_apply, hg,
      ← aeval_genericMatrix, MvPolynomial.comp_aeval_apply] at key
    rw [mul_comm]
    refine Eq.trans (congrArg (MvPolynomial.aeval · p) (funext fun ij ↦ ?_)) key
    -- The entries of the translated point are those of the product of the two matrices.
    rw [genericMatrix_apply, ← pointToGeneralLinear_apply, pointToGeneralLinear_mul,
      GeneralLinear.pointsMulEquiv_symm_apply, pointToGeneralLinear_generalLinearToPoint,
      Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [g, b, hg]

/-- **Dual Weyl polynomials are exactly the polynomial weight functions.** The function on `GLₙ`
of a polynomial `p` in the matrix coordinates has right weight the character
`b ↦ ∏ᵢ bᵢᵢ ^ eᵢ` of the upper-triangular subgroup exactly when `p` is a dual Weyl polynomial of
column degrees `e`. -/
theorem coordinateRingMap_mem_rightWeightSubcomodule_iff {e : Fin n → ℕ}
    {p : MvPolynomial (Fin n × Fin n) R} :
    coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) ∈
        (weightGroupLike R n fun i ↦ (e i : ℤ)).rightWeightSubcomodule (coordinateMap R n).hom ↔
      p ∈ dualWeylModule R n e :=
  ⟨mem_dualWeylModule_of_coordinateRingMap_mem_rightWeightSubcomodule,
    coordinateRingMap_mem_rightWeightSubcomodule⟩

/-! ### The functions of a given weight -/

/-- **The functions of a natural weight are the dual Weyl polynomials.** A function on `GLₙ` has
right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ eᵢ` of the upper-triangular subgroup, for natural
numbers `eᵢ`, exactly when it is the function of a dual Weyl polynomial of column degrees `e`. In
particular it is a polynomial in the matrix coordinates. -/
theorem mem_rightWeightSubcomodule_weightGroupLike_natCast_iff {e : Fin n → ℕ}
    {f : GeneralLinear.coordinateHopfAlgebra R n} :
    f ∈ (weightGroupLike R n fun i ↦ (e i : ℤ)).rightWeightSubcomodule (coordinateMap R n).hom ↔
      ∃ p ∈ dualWeylModule R n e,
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) = f := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · -- Clear the denominator: `f * det ^ k` is polynomial, of weight `e + k`.
    obtain ⟨k, p₀, hk⟩ := exists_mul_det_genericMatrix_pow_eq R n f
    have h₀ : p₀ ∈ dualWeylModule R n fun i ↦ e i + k := by
      refine mem_dualWeylModule_of_coordinateRingMap_mem_rightWeightSubcomodule ?_
      rw [← hk, det_genericMatrix, ← GroupLike.val_pow, ← zpow_natCast]
      simpa only [Nat.cast_add] using
        (mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff (fun i ↦ (e i : ℤ)) k).mpr hf
    -- A dual Weyl polynomial of column degrees `e + k` is divisible by `det ^ k`.
    obtain ⟨g, hg, rfl⟩ := DualWeylModule.mem_dualWeylModule_add_iff_exists_eq_det_pow_mul.mp h₀
    refine ⟨g, hg, ((isUnit_det_genericMatrix R n).pow k).mul_left_inj.mp ?_⟩
    rw [hk, map_mul, map_mul, map_pow, map_pow, coordinateRingMap_det_mvPolynomialX, mul_comm]
  · rintro ⟨p, hp, rfl⟩
    exact coordinateRingMap_mem_rightWeightSubcomodule hp

/-- **The functions of an integer weight.** Let `d` be an integer vector and `m` an integer with
`dᵢ + m ≥ 0` for all `i`, say `dᵢ + m = eᵢ`. A function on `GLₙ` has right weight the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup exactly when it is `p * det ^ (-m)` for a dual
Weyl polynomial `p` of column degrees `e`. -/
theorem mem_rightWeightSubcomodule_weightGroupLike_iff {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ}
    (h : ∀ i, (e i : ℤ) = d i + m) {f : GeneralLinear.coordinateHopfAlgebra R n} :
    f ∈ (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom ↔
      ∃ p ∈ dualWeylModule R n e,
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) *
          ((determinantGroupLike R n ^ (-m) :
            GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
              GeneralLinear.coordinateHopfAlgebra R n) = f := by
  have hinv : ((determinantGroupLike R n ^ m :
      GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
        GeneralLinear.coordinateHopfAlgebra R n) *
      ((determinantGroupLike R n ^ (-m) : GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
        GeneralLinear.coordinateHopfAlgebra R n) = 1 := by
    rw [← GroupLike.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, GroupLike.val_one]
  rw [← mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff d m, ← funext h,
    mem_rightWeightSubcomodule_weightGroupLike_natCast_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [hp, mul_assoc, hinv, mul_one]
  · rw [← hp, mul_assoc, mul_comm _ (GroupLike.val _), hinv, mul_one]

/-- **No functions of a non-dominant weight.** If the integer vector `d` is not weakly
decreasing, the only function on `GLₙ` of right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the
upper-triangular subgroup is zero. -/
theorem rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone {d : Fin n → ℤ}
    (hd : ¬Antitone d) :
    (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom = ⊥ := by
  let _ := Comodule.leftRegular R (GeneralLinear.coordinateHopfAlgebra R n)
  -- Shift `d` by a constant to a vector `e` of natural numbers.
  obtain ⟨m, e, h⟩ : ∃ (m : ℤ) (e : Fin n → ℕ), ∀ i, (e i : ℤ) = d i + m :=
    ⟨∑ j, |d j|, fun i ↦ (d i + ∑ j, |d j|).toNat, fun i ↦ Int.toNat_of_nonneg (by
      have h₁ := Finset.single_le_sum (f := fun j ↦ |d j|) (fun j _ ↦ abs_nonneg (d j))
        (Finset.mem_univ i)
      have h₂ := neg_abs_le (d i)
      linarith)⟩
  by_contra hne
  obtain ⟨f, hf, hf0⟩ := Subcomodule.ne_bot_iff.mp hne
  obtain ⟨p, hp, rfl⟩ := (mem_rightWeightSubcomodule_weightGroupLike_iff h).mp hf
  -- The polynomial `p` is nonzero, so its column degrees `e` are weakly decreasing.
  have hp0 : p ≠ 0 := fun hp0 ↦ hf0 <| by rw [hp0, map_zero, map_zero, zero_mul]
  have he := DualWeylModule.antitone_of_mem_dualWeylModule hp hp0
  exact hd fun i j hij ↦ by
    have := he hij
    have h₁ := h i
    have h₂ := h j
    omega

/-! ### The comparison with the dual Weyl modules -/

/-- **The functions of a given weight form a dual Weyl module.** Let `d` be an integer vector and
`m` an integer with `dᵢ + m = eᵢ ≥ 0` for all `i`. The dual Weyl module of column degrees `e` is
linearly equivalent to the functions on `GLₙ` of right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of
the upper-triangular subgroup, by `p ↦ p * det ^ (-m)`. -/
noncomputable def dualWeylModuleEquiv {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ}
    (h : ∀ i, (e i : ℤ) = d i + m) :
    dualWeylModule R n e ≃ₗ[R]
      (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom :=
  LinearEquiv.ofBijective
    ({toFun := fun p ↦ ⟨coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) *
          ((determinantGroupLike R n ^ (-m) :
            GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
              GeneralLinear.coordinateHopfAlgebra R n),
        (mem_rightWeightSubcomodule_weightGroupLike_iff h).mpr ⟨p, p.property, rfl⟩⟩
      map_add' := fun p₁ p₂ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun r p ↦ Subtype.ext (by simp) } :
      dualWeylModule R n e →ₗ[R]
        (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom)
    ⟨fun p₁ p₂ hp ↦ Subtype.ext <| coordinateRingMap_injective R n <|
        (coordinateHopfAlgebraAlgEquiv R n).injective <|
          (GroupLike.isGroupLikeElem_val _).isUnit.mul_left_inj.mp (congrArg Subtype.val hp),
      fun f ↦
        let ⟨p, hp, hpf⟩ := (mem_rightWeightSubcomodule_weightGroupLike_iff h).mp f.property
        ⟨⟨p, hp⟩, Subtype.ext hpf⟩⟩

/-- The comparison `dualWeylModuleEquiv` sends a dual Weyl polynomial `p` to the function
`p * det ^ (-m)`. -/
@[simp]
theorem coe_dualWeylModuleEquiv_apply {d : Fin n → ℤ} {e : Fin n → ℕ} {m : ℤ}
    (h : ∀ i, (e i : ℤ) = d i + m) (p : dualWeylModule R n e) :
    (dualWeylModuleEquiv h p : GeneralLinear.coordinateHopfAlgebra R n) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) *
        ((determinantGroupLike R n ^ (-m) :
          GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
            GeneralLinear.coordinateHopfAlgebra R n) :=
  (rfl)

/-- The inverse of the comparison `dualWeylModuleEquiv` sends a function `f` to the polynomial
whose function is `f * det ^ m`. -/
@[simp]
theorem coordinateRingMap_dualWeylModuleEquiv_symm_apply {d : Fin n → ℤ} {e : Fin n → ℕ}
    {m : ℤ} (h : ∀ i, (e i : ℤ) = d i + m)
    (f : (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom) :
    coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n ((dualWeylModuleEquiv h).symm f)) =
      (f : GeneralLinear.coordinateHopfAlgebra R n) *
        ((determinantGroupLike R n ^ m : GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
          GeneralLinear.coordinateHopfAlgebra R n) := by
  have hf := congrArg Subtype.val ((dualWeylModuleEquiv h).apply_symm_apply f)
  rw [coe_dualWeylModuleEquiv_apply] at hf
  rw [← hf, mul_assoc, ← GroupLike.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
    GroupLike.val_one, mul_one]

/-- **The functions of a dominant weight form its dual Weyl lattice.** For a dominant weight
`λ` of `GLₙ`, the dual Weyl lattice `∇_R(λ)` is linearly equivalent to the functions on `GLₙ` of
right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of the upper-triangular subgroup, by
`p ↦ p * det ^ λₙ`. -/
noncomputable def dualWeylLatticeEquiv (l : DominantWeight n) :
    dualWeylLattice R l ≃ₗ[R]
      (weightGroupLike R n l.val).rightWeightSubcomodule (coordinateMap R n).hom :=
  (LinearEquiv.ofEq _ _ (dualWeylLattice_def R l)).trans
    (dualWeylModuleEquiv (m := -l.detShift) fun i ↦ by
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact l.natCast_rowLen_detShiftShape_add_detShift i)

/-- The comparison `dualWeylLatticeEquiv` sends a member `p` of the dual Weyl lattice of `λ` to
the function `p * det ^ λₙ`. -/
@[simp]
theorem coe_dualWeylLatticeEquiv_apply (l : DominantWeight n) (p : dualWeylLattice R l) :
    (dualWeylLatticeEquiv l p : GeneralLinear.coordinateHopfAlgebra R n) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n p) *
        ((determinantGroupLike R n ^ l.detShift :
          GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
            GeneralLinear.coordinateHopfAlgebra R n) := by
  rw [dualWeylLatticeEquiv, LinearEquiv.trans_apply, coe_dualWeylModuleEquiv_apply, neg_neg]
  rfl

/-- The inverse of the comparison `dualWeylLatticeEquiv` sends a function `f` to the polynomial
whose function is `f * det ^ (-λₙ)`. -/
@[simp]
theorem coordinateRingMap_dualWeylLatticeEquiv_symm_apply (l : DominantWeight n)
    (f : (weightGroupLike R n l.val).rightWeightSubcomodule (coordinateMap R n).hom) :
    coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n ((dualWeylLatticeEquiv l).symm f)) =
      (f : GeneralLinear.coordinateHopfAlgebra R n) *
        ((determinantGroupLike R n ^ (-l.detShift) :
          GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
            GeneralLinear.coordinateHopfAlgebra R n) := by
  rw [dualWeylLatticeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, coordinateRingMap_dualWeylModuleEquiv_symm_apply]

/-- **Functions of a dominant weight exist.** Over a nonzero ring, for a weakly decreasing
integer vector `d` there is a nonzero function on `GLₙ` of right weight the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup. -/
theorem rightWeightSubcomodule_weightGroupLike_ne_bot [Nontrivial R] {d : Fin n → ℤ}
    (hd : Antitone d) :
    (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom ≠ ⊥ := by
  let _ := Comodule.leftRegular R (GeneralLinear.coordinateHopfAlgebra R n)
  let l : DominantWeight n := ⟨d, hd⟩
  -- The image of the highest-weight bideterminant is nonzero.
  let b := dualWeylLattice.standardBasis R l
    (BoundedSSYT.highestWeight _ (DominantWeight.colLen_zero_detShiftShape_le l))
  refine Subcomodule.ne_bot_iff.mpr ⟨dualWeylLatticeEquiv l b, Subtype.property _, fun h0 ↦ ?_⟩
  exact (dualWeylLattice.standardBasis R l).ne_zero _
    ((dualWeylLatticeEquiv l).map_eq_zero_iff.mp (Subtype.ext h0))

/-- **The dominance criterion.** Over a nonzero ring, there is a nonzero function on `GLₙ` of
right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup exactly when the
integer vector `d` is weakly decreasing. -/
theorem rightWeightSubcomodule_weightGroupLike_ne_bot_iff [Nontrivial R] {d : Fin n → ℤ} :
    (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom ≠ ⊥ ↔ Antitone d :=
  ⟨fun h ↦ by_contra fun hd ↦
      h (rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone hd),
    rightWeightSubcomodule_weightGroupLike_ne_bot⟩

/-- If the integer vector `d` is not weakly decreasing, the module of the functions on `GLₙ` of
right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup is trivial. -/
theorem subsingleton_rightWeightSubcomodule_weightGroupLike_of_not_antitone {d : Fin n → ℤ}
    (hd : ¬Antitone d) :
    Subsingleton ((weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom) := by
  let _ := Comodule.leftRegular R (GeneralLinear.coordinateHopfAlgebra R n)
  have h0 (x : (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom) :
      (x : GeneralLinear.coordinateHopfAlgebra R n) = 0 :=
    Subcomodule.mem_bot.mp ((SetLike.ext_iff.mp
      (rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone hd) _).mp x.property)
  exact ⟨fun x y ↦ Subtype.ext ((h0 x).trans (h0 y).symm)⟩

/-- The functions on `GLₙ` of right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the
upper-triangular subgroup form a free module, over every commutative ring. -/
instance free_rightWeightSubcomodule_weightGroupLike (d : Fin n → ℤ) :
    Module.Free R ((weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom) := by
  by_cases hd : Antitone d
  · exact Module.Free.of_equiv' (Module.Free.of_basis (dualWeylLattice.standardBasis R ⟨d, hd⟩))
      (dualWeylLatticeEquiv ⟨d, hd⟩)
  · have := subsingleton_rightWeightSubcomodule_weightGroupLike_of_not_antitone (R := R) hd
    infer_instance

/-- The functions on `GLₙ` of right weight the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the
upper-triangular subgroup form a finitely generated module, over every commutative ring. -/
instance finite_rightWeightSubcomodule_weightGroupLike (d : Fin n → ℤ) :
    Module.Finite R ((weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom) := by
  by_cases hd : Antitone d
  · have := Module.Finite.of_basis (dualWeylLattice.standardBasis R ⟨d, hd⟩)
    exact Module.Finite.equiv (dualWeylLatticeEquiv ⟨d, hd⟩)
  · have := subsingleton_rightWeightSubcomodule_weightGroupLike_of_not_antitone (R := R) hd
    infer_instance

/-- **The Weyl dimension formula for the functions of a dominant weight.** For a dominant weight
`λ` of `GLₙ`, the rank of the module of the functions on `GLₙ` of right weight the character
`b ↦ ∏ᵢ bᵢᵢ ^ λᵢ` of the upper-triangular subgroup is the Weyl dimension of `λ`. -/
theorem finrank_rightWeightSubcomodule_weightGroupLike [StrongRankCondition R]
    (l : DominantWeight n) :
    Module.finrank R
        ((weightGroupLike R n l.val).rightWeightSubcomodule (coordinateMap R n).hom) =
      weylDimension l := by
  rw [← (dualWeylLatticeEquiv l).finrank_eq, dualWeylLattice.finrank_eq_weylDimension]

/-! ### The induced comodules -/

/-- **Induction from a non-dominant character vanishes.** If the integer vector `d` is not weakly
increasing, the comodule induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular
subgroup of `GLₙ` is zero: its functions satisfy `f(g b) = (∏ᵢ bᵢᵢ ^ dᵢ)⁻¹ f(g)`. -/
theorem induced_weightGroupLike_eq_bot_of_not_monotone {d : Fin n → ℤ} (hd : ¬Monotone d) :
    letI := Comodule.groupLike (R := R) (C := coordinateHopfAlgebra R n) (M := R)
      (weightGroupLike R n d)
    Comodule.induced (coordinateMap R n).hom.toCoalgHom R = ⊥ := by
  rw [Comodule.induced_groupLike_eq_bot_iff, ← weightGroupLike_neg]
  exact rightWeightSubcomodule_weightGroupLike_eq_bot_of_not_antitone fun h ↦
    hd fun i j hij ↦ neg_le_neg_iff.mp (h hij)

/-- **The dominance criterion for induction.** Over a nonzero ring, the comodule induced from
the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup of `GLₙ` is nonzero exactly
when the integer vector `d` is weakly increasing. -/
theorem induced_weightGroupLike_ne_bot_iff [Nontrivial R] {d : Fin n → ℤ} :
    letI := Comodule.groupLike (R := R) (C := coordinateHopfAlgebra R n) (M := R)
      (weightGroupLike R n d)
    Comodule.induced (coordinateMap R n).hom.toCoalgHom R ≠ ⊥ ↔ Monotone d := by
  rw [ne_eq, Comodule.induced_groupLike_eq_bot_iff, ← weightGroupLike_neg, ← ne_eq,
    rightWeightSubcomodule_weightGroupLike_ne_bot_iff]
  exact ⟨fun h i j hij ↦ neg_le_neg_iff.mp (h hij), fun h ↦ h.neg⟩

end TauCeti.GeneralLinear.UpperTriangular
