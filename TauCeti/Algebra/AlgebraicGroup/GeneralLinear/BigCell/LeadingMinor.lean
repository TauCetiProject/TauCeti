/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BigCell.InducedSocle
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Character
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Character
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# Leading minors as highest weight vectors of the modules induced to `GLₙ`

Let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a
strictly increasing ranking `w` of the indices, let `B⁺` be the subgroup of upper triangular
matrices and `U⁺` its subgroup of upper unitriangular matrices. An integer vector `d` gives the
character `χ_d : b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` and of `B⁺`. The module induced from `χ_d` is

```text
∇(d) = {F ∈ O(GLₙ) | F(b g) = χ_d(b) F(g) for b in B⁻},
```

on which `GLₙ` acts by right translation (`GroupLike.leftWeightSubcomodule`); the antipode
identifies it with the functions `f(g b) = χ_d(b)⁻¹ f(g)` under left translation.

For a weakly decreasing `d`, write `d = c + e` with `e` a constant and `c` a partition, and let
`Δ_c = ∏ₐ Δₐ ^ (cₐ - cₐ₊₁)` be the product of the leading principal minors `Δₐ` of the generic
matrix with weight `c` (`TauCeti.leadingMinorProd`). The function

```text
F_d = Δ_c · det ^ e
```

(`TauCeti.GeneralLinear.leadingMinorFunction`) satisfies `F_d(b g u) = χ_d(b) F_d(g) χ_d(u)` for
`b` in `B⁻` and `u` in `B⁺`, and `F_d(1) = 1`: it is a highest weight vector of `∇(d)`, of weight
`d`, and it is fixed by `U⁺`. This file proves these statements over every commutative ring and
deduces, over a field, the highest weight theory of `∇(d)` for a dominant weight `d`: it is
nonzero, its `U⁺`-fixed vectors are the line through `F_d`, and it has a unique simple
subrepresentation, which contains `F_d` and lies in every nonzero subrepresentation. In
particular every dominant weight is the highest weight of a simple `GLₙ`-module.

The weight computation is the multiplicativity of leading principal minors: for a lower
triangular `L` and an upper triangular `U`, the value of `Δ_c` at `L * Z * U` is
`∏ⱼ (L j j * U j j) ^ cⱼ` times its value at `Z` (`TauCeti.aeval_leadingMinorProd_mul_mul`),
applied to the comultiplication of `O(GLₙ)`, which evaluates a polynomial at a product of two
generic matrices (`TauCeti.GeneralLinear.map_comul_coordinateRingMap`).

## Main declarations

* `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular` and
  `TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular`:
  `Δ_c(x y) = χ_c(x) Δ_c(y)` for a lower triangular `x`, and `Δ_c(x y) = Δ_c(x) χ_c(y)` for an
  upper triangular `y`.
* `TauCeti.GeneralLinear.leadingMinorFunction`: the function `F_d = Δ_c · det ^ e`.
* `TauCeti.GeneralLinear.leadingMinorFunction_mem_leftWeightSubcomodule`: `F_d` lies in `∇(d)`.
* `TauCeti.GeneralLinear.leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike` and
  `TauCeti.GeneralLinear.leadingMinorFunction_mem_rightWeightSubcomodule_one`: `F_d` has weight
  `d` for `B⁺`, and it is fixed by `U⁺`.
* `TauCeti.GeneralLinear.leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot`: over a
  nonzero ring, `∇(d)` is nonzero for a weakly decreasing `d`.
* `TauCeti.GeneralLinear.eq_counit_smul_leadingMinorFunction`: over an integral domain, every
  `U⁺`-fixed vector `v` of `∇(d)` is the multiple `v(1) • F_d`.
* `TauCeti.GeneralLinear.finrank_fixedSubcomodule_leftWeightSubcomodule_of_antitone`: over a
  field, the `U⁺`-fixed vectors of `∇(d)` form a line.
* `TauCeti.GeneralLinear.existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone` and
  `TauCeti.GeneralLinear.leadingMinorFunction_mem_of_le_leftWeightSubcomodule`: `∇(d)` has a
  unique simple subrepresentation, and `F_d` lies in every nonzero subrepresentation.
* `TauCeti.GeneralLinear.exists_isAtom_exists_mem_rightWeightSubcomodule_weightGroupLike`: every
  dominant weight is the highest weight of a simple `GLₙ`-module.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.2.2 to II.2.6.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2, Definition 22.21 and Proposition 22.27.
-/

public section

open scoped TensorProduct

namespace TauCeti.UpperUnitriangular

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The determinant of `GLₙ` restricts to the trivial character of the upper-unitriangular
subgroup. -/
theorem mapGroupLike_coordinateMap_determinantGroupLike :
    (coordinateMap R n).hom.mapGroupLike (GeneralLinear.determinantGroupLike R n) = 1 := by
  refine GroupLike.val_injective ?_
  have hdet : ((coordinateMap R n).hom : GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
      coordinateHopfAlgebra R (Fin n)) (GeneralLinear.genericMatrix R n).det =
      ((GeneralLinear.genericMatrix R n).map (coordinateMap R n).hom).det := by
    rw [AlgHom.map_det]
    rfl
  rw [BialgHom.val_mapGroupLike, ← GeneralLinear.det_genericMatrix]
  exact hdet.trans (isUpperUnitriangular_map_coordinateMap_genericMatrix R n).det_eq_one

end TauCeti.UpperUnitriangular

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {n : ℕ} {α : Type*} [LinearOrder α] {w : Fin n → α}

section Comul

variable {R} {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- **Leading minors at a product with a lower triangular left factor.** Let `f` and `g` be
algebra maps out of the coordinate algebra of `GLₙ`, with the image of the generic matrix under
`f` lower triangular. The image under `f ⊗ g` of the comultiplication of the product `Δ_c` of
leading principal minors is `∏ⱼ f(xⱼⱼ) ^ cⱼ ⊗ g(Δ_c)`: on points, `Δ_c(x y) = χ_c(x) Δ_c(y)` for a
lower triangular matrix `x`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular
    {f : coordinateHopfAlgebra R n →ₐ[R] A}
    (hf : ((genericMatrix R n).map f).IsLowerTriangular)
    (g : coordinateHopfAlgebra R n →ₐ[R] B) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      (∏ j, f (genericMatrix R n j j) ^ leadingMinorWeight m j) ⊗ₜ[R]
        g (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) := by
  have h := aeval_leadingMinorProd_mul_mul (R := R)
    (hf.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)))
    (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)).IsUpperTriangular)
    (((genericMatrix R n).map g).map (Algebra.TensorProduct.includeRight (R := R))) m
  have hdiag : ∏ j, (((genericMatrix R n).map f).map
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) j j *
        (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)) j j) ^ leadingMinorWeight m j =
      Algebra.TensorProduct.includeLeft (R := R) (S := R)
        (∏ j, f (genericMatrix R n j j) ^ leadingMinorWeight m j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hZ : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ ((genericMatrix R n).map g).map
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) ij.1 ij.2)
        (leadingMinorProd R m) = Algebra.TensorProduct.includeRight (R := R) (g
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) :=
    congr($(MvPolynomial.algHom_ext (f := MvPolynomial.aeval _)
      (g := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).comp (g.comp
        ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n))))
      fun ij ↦ by simp) (leadingMinorProd R m))
  rw [Matrix.mul_one] at h
  rw [map_comul_coordinateRingMap, h, hdiag, hZ, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

/-- **Leading minors at a product with an upper triangular right factor.** Let `f` and `g` be
algebra maps out of the coordinate algebra of `GLₙ`, with the image of the generic matrix under
`g` upper triangular. The image under `f ⊗ g` of the comultiplication of the product `Δ_c` of
leading principal minors is `f(Δ_c) ⊗ ∏ⱼ g(xⱼⱼ) ^ cⱼ`: on points, `Δ_c(x y) = Δ_c(x) χ_c(y)` for
an upper triangular matrix `y`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular
    (f : coordinateHopfAlgebra R n →ₐ[R] A) {g : coordinateHopfAlgebra R n →ₐ[R] B}
    (hg : ((genericMatrix R n).map g).IsUpperTriangular) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      f (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) ⊗ₜ[R]
        ∏ j, g (genericMatrix R n j j) ^ leadingMinorWeight m j := by
  have h := aeval_leadingMinorProd_mul_mul (R := R)
    (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)).IsLowerTriangular)
    (hg.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)))
    (((genericMatrix R n).map f).map (Algebra.TensorProduct.includeLeft (R := R) (S := R))) m
  have hdiag : ∏ j, ((1 : Matrix (Fin n) (Fin n) (A ⊗[R] B)) j j *
      ((genericMatrix R n).map g).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)) j j) ^
          leadingMinorWeight m j =
      Algebra.TensorProduct.includeRight (R := R)
        (∏ j, g (genericMatrix R n j j) ^ leadingMinorWeight m j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  have hZ : MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ ((genericMatrix R n).map f).map
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)) ij.1 ij.2)
        (leadingMinorProd R m) = Algebra.TensorProduct.includeLeft (R := R) (S := R) (f
          (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) :=
    congr($(MvPolynomial.algHom_ext (f := MvPolynomial.aeval _)
      (g := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).comp (f.comp
        ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n))))
      fun ij ↦ by simp) (leadingMinorProd R m))
  rw [Matrix.one_mul] at h
  rw [map_comul_coordinateRingMap, h, hdiag, hZ, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

end Comul

/-! ### The highest weight vectors -/

/-- The function `g ↦ det(g) ^ e ∏ₐ Δₐ(g) ^ mₐ` on `GLₙ`, where `Δₐ` is the leading principal
minor on the indices `≤ a`: the product of leading principal minors with exponents `m`, times the
power `det ^ e` of the determinant, for an integer `e`. It is the highest weight vector of weight
`j ↦ ∑_{a ≥ j} mₐ + e` of the module induced from the lower triangular Borel subgroup. -/
noncomputable def leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) : coordinateHopfAlgebra R n :=
  coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
    ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n)

/-- The defining formula of `TauCeti.GeneralLinear.leadingMinorFunction`. -/
theorem leadingMinorFunction_def (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
        ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) :=
  (rfl)

/-- The functions `Δ_c · det ^ e` take the value `1` at the identity matrix. -/
@[simp]
theorem counit_leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) :
    Coalgebra.counit (R := R) (leadingMinorFunction R m e) = 1 := by
  rw [leadingMinorFunction_def, ← Bialgebra.counitAlgHom_apply, map_mul,
    Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    (GroupLike.isGroupLikeElem_val _).counit_eq_one, mul_one,
    counit_coordinateHopfAlgebraAlgEquiv_coordinateRingMap, eval_leadingMinorProd_one]

/-- Over a nonzero ring, the functions `Δ_c · det ^ e` are nonzero. -/
theorem leadingMinorFunction_ne_zero [Nontrivial R] (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ≠ 0 := fun h ↦
  one_ne_zero ((counit_leadingMinorFunction R m e).symm.trans (by rw [h, map_zero]))

/-- **Leading minors are induced functions.** Let `B⁻` be the Borel subgroup of lower triangular
matrices of `GLₙ`, the weight parabolic of a strictly increasing ranking `w`. The function
`F = Δ_c · det ^ e` satisfies `F(b g) = χ_d(b) F(g)` for `b` in `B⁻`, where `d = c + e` and
`χ_d(b) = ∏ᵢ bᵢᵢ ^ dᵢ`: it lies in the module induced from the character `χ_d` of `B⁻`. -/
theorem leadingMinorFunction_mem_leftWeightSubcomodule (hw : StrictMono w) (m : Fin n → ℕ)
    (e : ℤ) :
    leadingMinorFunction R m e ∈
      (weightParabolicWeightGroupLike R hw.injective
        fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
          (weightParabolicCoordinateMap R w).hom.toCoalgHom := by
  rw [weightParabolicWeightGroupLike_add_const]
  refine GroupLike.mul_mem_leftWeightSubcomodule ?_
    (GroupLike.val_mem_leftWeightSubcomodule_mapGroupLike _ _)
  rw [GroupLike.mem_leftWeightSubcomodule_iff_map_comul,
    map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular
      (isLowerTriangular_map_weightParabolicCoordinateMap_genericMatrix R hw),
    val_weightParabolicWeightGroupLike_natCast]
  rfl

/-- **The weight of the leading minors.** The function `F = Δ_c · det ^ e` on `GLₙ` satisfies
`F(g b) = F(g) χ_d(b)` for `b` in the subgroup of upper triangular matrices, where `d = c + e`
and `χ_d(b) = ∏ᵢ bᵢᵢ ^ dᵢ`: under right translation it is a weight vector of weight `d` for the
upper triangular Borel subgroup. -/
theorem leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈
      (UpperTriangular.weightGroupLike R n
        fun i ↦ (leadingMinorWeight m i : ℤ) + e).rightWeightSubcomodule
          (UpperTriangular.coordinateMap R n).hom := by
  refine (UpperTriangular.mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff _ e).mpr ?_
  rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul,
    map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular _
      (UpperTriangular.isUpperTriangular_map_coordinateMap_genericMatrix R n),
    UpperTriangular.val_weightGroupLike_natCast]
  rfl

/-- **Leading minors are fixed by the upper unitriangular subgroup.** The function
`F = Δ_c · det ^ e` on `GLₙ` satisfies `F(g u) = F(g)` for `u` in the subgroup `U⁺` of upper
unitriangular matrices. -/
theorem leadingMinorFunction_mem_rightWeightSubcomodule_one (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ∈
      (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R (Fin n))).rightWeightSubcomodule
        (UpperUnitriangular.coordinateMap R n).hom := by
  have h : coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) ∈
      (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R
        (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap R n).hom := by
    have hU := UpperUnitriangular.isUpperUnitriangular_map_coordinateMap_genericMatrix R n
    rw [GroupLike.mem_rightWeightSubcomodule_iff_map_comul,
      map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular _ hU.isUpperTriangular,
      GroupLike.val_one]
    exact congrArg _ (Finset.prod_eq_one fun j _ ↦
      (congrArg (· ^ leadingMinorWeight m j) (hU.apply_diag j)).trans (one_pow _))
  have h' := (GroupLike.mul_val_mem_rightWeightSubcomodule_iff (determinantGroupLike R n ^ e)).mpr h
  rwa [map_zpow, UpperUnitriangular.mapGroupLike_coordinateMap_determinantGroupLike, one_zpow,
    mul_one] at h'

/-! ### The induced modules of dominant weights -/

/-- **Induction from a dominant character is nonzero.** Over a nonzero ring, let `B⁻` be the
Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`. For a weakly decreasing integer vector `d`, there is a nonzero function
`F` on `GLₙ` with `F(b g) = (∏ᵢ bᵢᵢ ^ dᵢ) F(g)` for `b` in `B⁻`: the product of leading principal
minors of weight `d`, twisted by a power of the determinant. -/
theorem leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot [Nontrivial R]
    (hw : StrictMono w) {d : Fin n → ℤ} (hd : Antitone d) :
    (weightParabolicWeightGroupLike R hw.injective d).leftWeightSubcomodule
      (weightParabolicCoordinateMap R w).hom.toCoalgHom ≠ ⊥ := by
  obtain ⟨m, e, hme⟩ := exists_leadingMinorWeight_add_eq hd
  obtain rfl : (fun i ↦ (leadingMinorWeight m i : ℤ) + e) = d := funext hme
  exact Subcomodule.ne_bot_iff.mpr ⟨leadingMinorFunction R m e,
    leadingMinorFunction_mem_leftWeightSubcomodule R hw m e, leadingMinorFunction_ne_zero R m e⟩

/-- **The highest weight line of the induced module is spanned by the leading minors.** Over an
integral domain, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight
parabolic of a strictly increasing ranking `w`, and let `d = c + e`. Every vector `v` of the
module induced from the character `χ_d` of `B⁻` that is fixed by the upper unitriangular subgroup
`U⁺` is the multiple `v(1) • F` of the function `F = Δ_c · det ^ e`. -/
theorem eq_counit_smul_leadingMinorFunction [IsDomain R] (hw : StrictMono w) (m : Fin n → ℕ)
    (e : ℤ) {v : coordinateHopfAlgebra R n}
    (hv : v ∈ (weightParabolicWeightGroupLike R hw.injective
      fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
        (weightParabolicCoordinateMap R w).hom.toCoalgHom)
    (hvu : v ∈ (1 : GroupLike R (UpperUnitriangular.coordinateHopfAlgebra R
      (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap R n).hom) :
    v = Coalgebra.counit (R := R) v • leadingMinorFunction R m e := by
  have h := GroupLike.counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule
    (injective_map_weightParabolic_upperUnitriangular_comp_comul R hw.monotone)
    hv (GroupLike.mem_rightWeightSubcomodule.mp hvu)
    (leadingMinorFunction_mem_leftWeightSubcomodule R hw m e)
    (GroupLike.mem_rightWeightSubcomodule.mp
      (leadingMinorFunction_mem_rightWeightSubcomodule_one R m e))
  rwa [counit_leadingMinorFunction, one_smul] at h

section Field

variable (k : Type u) [Field k] (hw : StrictMono w)
include hw

/-- **Every nonzero subrepresentation of the induced module contains the leading minors.** Over a
field, let `B⁻` be the Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic
of a strictly increasing ranking `w`, and let `d = c + e`. The function `F = Δ_c · det ^ e` lies
in every nonzero subrepresentation `W` of the module induced from the character `χ_d` of `B⁻`; in
particular it lies in its simple socle, which therefore has highest weight `d`. -/
theorem leadingMinorFunction_mem_of_le_leftWeightSubcomodule (m : Fin n → ℕ) (e : ℤ)
    {W : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n)}
    (hW : W ≤ (weightParabolicWeightGroupLike k hw.injective
      fun i ↦ (leadingMinorWeight m i : ℤ) + e).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom)
    (hW₀ : W ≠ ⊥) : leadingMinorFunction k m e ∈ W :=
  GroupLike.mem_of_le_leftWeightSubcomodule_of_ne_bot
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw.monotone)
    (leadingMinorFunction_mem_leftWeightSubcomodule k hw m e)
    ((GroupLike.mem_rightWeightSubcomodule.mp
      (leadingMinorFunction_mem_rightWeightSubcomodule_one k m e)).trans
        (by rw [GroupLike.val_one])) hW hW₀

variable {d : Fin n → ℤ} (hd : Antitone d)
include hd

/-- **The highest weight line of a dominant induced module.** Over a field, let `B⁻` be the
Borel subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly
increasing ranking `w`. For a weakly decreasing integer vector `d`, the vectors of the module
induced from the character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` that are fixed by the upper unitriangular
subgroup `U⁺` form a line. -/
theorem finrank_fixedSubcomodule_leftWeightSubcomodule_of_antitone :
    letI : Comodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom) :=
      Comodule.Corestrict (UpperUnitriangular.coordinateMap k n).hom.toCoalgHom
    Module.finrank k
      (Comodule.fixedSubcomodule k (UpperUnitriangular.coordinateHopfAlgebra k (Fin n))
        ((weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
          (weightParabolicCoordinateMap k w).hom.toCoalgHom)) = 1 :=
  GroupLike.finrank_fixedSubcomodule_leftWeightSubcomodule_eq_one_of_ne_bot
    (UpperUnitriangular.unipotentCommHopfAlgProperty_coordinateHopfAlgebra n k)
    (injective_map_weightParabolic_upperUnitriangular_comp_comul k hw.monotone)
    (leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot k hw hd)

/-- **The simple socle of a dominant induced module.** Over a field, let `B⁻` be the Borel
subgroup of lower triangular matrices of `GLₙ`, the weight parabolic of a strictly increasing
ranking `w`. For a weakly decreasing integer vector `d`, the module induced from the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of `B⁻` has exactly one simple subrepresentation: the simple `GLₙ`-module of
highest weight `d`. -/
theorem existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone :
    ∃! S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n),
      IsAtom S ∧ S ≤ (weightParabolicWeightGroupLike k hw.injective d).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom :=
  existsUnique_isAtom_le_leftWeightSubcomodule_weightParabolic k hw.monotone
    (leftWeightSubcomodule_weightParabolicWeightGroupLike_ne_bot k hw hd)

end Field

/-- **A simple `GLₙ`-module of each dominant highest weight.** Over a field, for every weakly
decreasing integer vector `d` there is a simple subrepresentation `S` of the regular
representation of `GLₙ` containing a nonzero vector `v` that is fixed by the upper unitriangular
subgroup and has weight `d` for the upper triangular Borel subgroup: `v(g b) = v(g) ∏ᵢ bᵢᵢ ^ dᵢ`.
The vector is the product of leading principal minors of weight `d`, twisted by a power of the
determinant, and `S` is the socle of the module induced from the lower triangular Borel
subgroup. -/
theorem exists_isAtom_exists_mem_rightWeightSubcomodule_weightGroupLike (k : Type u) [Field k]
    {d : Fin n → ℤ} (hd : Antitone d) :
    ∃ S : Subcomodule k (coordinateHopfAlgebra k n) (coordinateHopfAlgebra k n), IsAtom S ∧
      ∃ v ∈ S, v ≠ 0 ∧
        v ∈ (UpperTriangular.weightGroupLike k n d).rightWeightSubcomodule
          (UpperTriangular.coordinateMap k n).hom ∧
        v ∈ (1 : GroupLike k (UpperUnitriangular.coordinateHopfAlgebra k
          (Fin n))).rightWeightSubcomodule (UpperUnitriangular.coordinateMap k n).hom := by
  obtain ⟨m, e, hme⟩ := exists_leadingMinorWeight_add_eq hd
  obtain rfl : (fun i ↦ (leadingMinorWeight m i : ℤ) + e) = d := funext hme
  have hw : StrictMono (id : Fin n → Fin n) := strictMono_id
  obtain ⟨S, ⟨hS, hSχ⟩, -⟩ := existsUnique_isAtom_le_leftWeightSubcomodule_of_antitone k hw hd
  exact ⟨S, hS, leadingMinorFunction k m e,
    leadingMinorFunction_mem_of_le_leftWeightSubcomodule k hw m e hSχ hS.1,
    leadingMinorFunction_ne_zero k m e,
    leadingMinorFunction_mem_rightWeightSubcomodule_weightGroupLike k m e,
    leadingMinorFunction_mem_rightWeightSubcomodule_one k m e⟩

end TauCeti.GeneralLinear
