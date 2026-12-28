/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.DynamicUnipotent
import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.HomogeneousComponent
import TauCeti.Algebra.MvPolynomial.CoordinateAxis
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Morphisms of representations of `SL₂` from vectors of largest weight

Let `R_d` be the representation of `SL₂` on the binary forms of degree `d` over a commutative ring,
and `R_d*` its dual. Classically `R_d` is the induced module `∇(d)` and `R_d*` the Weyl
module `Δ(d)`. The functional `δ_{xᵈ}` on `R_d` reads off the coefficient of `xᵈ`.

This file constructs morphisms to `R_d` and from `R_d*` for a representation `V`.

* If `V` is finitely generated and projective over the ring and no weight of `V*` is larger than
  `d`, then each functional `φ` of weight `d` on `V` is `δ_{xᵈ} ∘ p` for a morphism `p : V → R_d`
  (`exists_hom_binaryForms_coeff_eq`). There is only one such morphism (`binaryForms_hom_ext`).
* If `V` is finitely generated and projective over the ring and no weight of `V` is larger than `d`,
  then each vector `v` of weight `d` of `V` is the image of `δ_{xᵈ}` under a morphism `R_d* → V`
  (`exists_hom_dual_binaryForms_apply_eq`). There is only one such morphism
  (`dual_binaryForms_hom_ext`). Over a field this holds for every `V`, also of infinite dimension
  (`exists_hom_dual_binaryForms_apply_eq_of_field`).

For the first statement, the upper unipotent subgroup fixes the functional `φ`, because `d` is the
largest weight of `V*`. So `g ↦ φ(g⁻¹ v)` is a polynomial in the first column of `g`, for every
vector `v`. This gives a morphism from `V` to the polynomials in `x` and `y`, and `p` is its
component of degree `d`. The second statement is the first one for the dual of `V`. Over a field,
every vector of `V` lies in a finite-dimensional subrepresentation, to which it applies.

## Main results

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `exists_hom_binaryForms_coeff_eq`: the morphism `V → R_d` of a functional of largest weight, over
  every commutative ring.
* `binaryForms_hom_ext`: a morphism to `R_d` is determined by the coefficients of `xᵈ` of its
  values. This holds over every commutative ring.
* `exists_hom_dual_binaryForms_apply_eq`: the morphism `R_d* → V` of a vector of largest weight,
  over every commutative ring.
* `exists_hom_dual_binaryForms_apply_eq_of_field`: the same over a field, for `V` of any dimension.
* `dual_binaryForms_hom_ext`: a morphism out of `R_d*` is determined by its value at `δ_{xᵈ}`,
  over every commutative ring.
* `exists_coactComponent_lcoeff_comp_subtype_eq`: the functional `δ_{xᵈ}` generates `R_d*`,
  over every commutative ring.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.13 (the universal
  property of the Weyl modules).
-/

public section

open Module

namespace TauCeti.SpecialLinear

universe u v

attribute [local instance] standardComodule polynomialComodule Comodule.dual

/-! ### The binary forms as functions of the first column -/

section Column

variable {R : Type u} [CommRing R]

variable (R) in
/-- The map which sends a binary form `f` of degree `d` to the function `f(a, c)` of the first
column `(a, c)` of the generic matrix of `SL₂` has a linear left inverse, over every commutative
ring. -/
theorem exists_linearMap_columnOrbitHom_eq (d : ℕ) :
    ∃ r : coordinateHopfAlgebra R 2 →ₗ[R] binaryForms R d, ∀ f : binaryForms R d,
      r (letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
        columnOrbitHom R 2 0 (f : MvPolynomial (Fin 2) R)) = f := by
  -- Restrict to the points `[1, 0; T, 1]`: the first column is `(1, T)`.
  let g : Matrix.SpecialLinearGroup (Fin 2) (Polynomial R) := ⟨!![1, 0; Polynomial.X, 1], by simp⟩
  let q := ((pointsMulEquiv (R := R) (A := Polynomial R) 2).symm g).ofConv
  -- The linear map `R[T] → R_d` which sends `Tʲ` to `xᵈ⁻ʲ yʲ` for `j ≤ d` and to zero otherwise.
  let p : Polynomial R →ₗ[R] binaryForms R d := ∑ j ∈ Finset.range (d + 1),
    (Polynomial.lcoeff R j).smulRight (binaryFormsMonomial R d j)
  have hq (i : Fin 2) : q ((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom i 0) =
      g.val i 0 := by
    rw [← coe_pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
  refine ⟨p ∘ₗ q.toLinearMap, fun f ↦ ?_⟩
  suffices h : p ∘ₗ q.toLinearMap ∘ₗ (columnOrbitHom R 2 0).toLinearMap ∘ₗ
      SMulMemClass.subtype (binaryForms R d) = LinearMap.id from LinearMap.congr_fun h f
  refine (binaryFormsMonomialBasis R d).ext fun i ↦ ?_
  have hi : d - (i : ℕ) ≤ d := Nat.sub_le _ _
  have hX : q (columnOrbitHom R 2 0 (polynomialMonomial R d (d - i))) =
      Polynomial.X ^ (d - (i : ℕ)) := by
    rw [columnOrbitHom_apply, polynomialMonomial_of_le hi, map_mul, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul, map_pow, map_pow, hq, hq]
    simp [g]
  rw [binaryFormsMonomialBasis_apply]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, SMulMemClass.subtype_apply,
    coe_binaryFormsMonomial, AlgHom.toLinearMap_apply, Comodule.Hom.coe_toLinearMap, hX]
  simp only [p, LinearMap.sum_apply, LinearMap.smulRight_apply, Polynomial.lcoeff_apply,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (d - (i : ℕ))]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h

/-- **The matrix coefficients of the functional `δ_{xᵈ}`.** The function `g ↦ δ_{xᵈ}(g⁻¹ f)` is the
value of the binary form `f` at the first column of `g`. -/
theorem antipode_matrixCoefficient_lcoeff_comp_subtype {d : ℕ} (f : binaryForms R d) :
    HopfAlgebra.antipode R (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R 2)
      ((MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms R d)))
        f) =
      letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
      columnOrbitHom R 2 0 (f : MvPolynomial (Fin 2) R) := by
  -- The function `g ↦ f(g⁻¹ e₁)`, as a morphism to the regular comodule.
  let Φ := Comodule.Hom.antipodeOfLeftRegular
    (letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2);
      (columnOrbitHom R 2 0).comp (Subcomodule.subtype (binaryForms R d)))
  have hΦ (v : binaryForms R d) : Φ v = HopfAlgebra.antipode R
      (letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2);
        columnOrbitHom R 2 0 (v : MvPolynomial (Fin 2) R)) := by
    rw [Comodule.Hom.antipodeOfLeftRegular_apply]
    let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    rw [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
  -- Its value at the identity is `f(e₁)`, the coefficient of `xᵈ`.
  have hδ : (Coalgebra.counit (R := R) (A := coordinateHopfAlgebra R 2)).comp Φ.toLinearMap =
      (MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms R d)) :=
    LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap, hΦ, HopfAlgebra.counit_antipode,
        counit_columnOrbitHom, LinearMap.comp_apply, MvPolynomial.lcoeff_apply,
        SMulMemClass.subtype_apply, (mem_binaryForms.mp v.property).coeff_single_eq_eval]
  rw [← hδ, Comodule.matrixCoefficient_counit_comp, hΦ, HopfAlgebra.antipode_antipode]

/-- **The functional `δ_{xᵈ}` generates the dual binary forms** over every commutative ring: every
functional on the binary forms of degree `d` is a component of the coaction of `δ_{xᵈ}`. Over a
field, `TauCeti.SpecialLinear.eq_top_of_lcoeff_comp_subtype_mem` states this for
subrepresentations. -/
theorem exists_coactComponent_lcoeff_comp_subtype_eq {d : ℕ} (φ : Dual R (binaryForms R d)) :
    ∃ ℓ : coordinateHopfAlgebra R 2 →ₗ[R] R, Comodule.coactComponent ℓ
      ((MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms R d))) =
        φ := by
  obtain ⟨r, hr⟩ := exists_linearMap_columnOrbitHom_eq R d
  refine ⟨φ ∘ₗ r, LinearMap.ext fun f ↦ ?_⟩
  rw [LinearMap.coactComponent_dual_apply, ← LinearMap.apply_matrixCoefficient,
    LinearMap.comp_apply, antipode_matrixCoefficient_lcoeff_comp_subtype, LinearMap.comp_apply, hr]

end Column

/-! ### Functionals of largest weight -/

section Functional

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Comodule R (coordinateHopfAlgebra R 2) V]

/-- If no weight of `V*` is larger than `d`, then a functional of weight `d` on `V` is invariant
under the upper unipotent subgroup. -/
private theorem rootSubgroupCoordinateMap_matrixCoefficient_eq [Module.Finite R V]
    [Module.Projective R V] {d : ℤ} {φ : Dual R V}
    (hφ : φ ∈ torusWeightSpace (R := R) (Dual R V) d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := R) (Dual R V) n = ⊥) (v : V) :
    (rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom
      (Comodule.matrixCoefficient (C := coordinateHopfAlgebra R 2) φ v) =
        φ v • (1 : AdditiveGroup.coordinateHopfAlgebra R) := by
  set q := (rootSubgroupCoordinateMap (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom
  let ψ := (FunLike.evalAddMonoidHom (ULift.{u} (Fin 1) →₀ ℤ) (ULift.up 0)).toMultiplicative
  have hq (h : coordinateHopfAlgebra R 2)
      (hh : h ∈ ((diagonalTorusCoordinateMap 1 R).hom.cocharacter ψ).unipotentDefiningHopfIdeal) :
      (HopfAlgebra.antipode R ∘ₗ q.toLinearMap) h = 0 :=
    (congrArg (HopfAlgebra.antipode R)
      (rootSubgroupCoordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal
        (simpleCorootCocharacter_comp_coordinateMap 0) zero_ne_one (by simp)
        (simpleCorootCocharacter_def 1 R 0 ▸ hh))).trans (map_zero _)
  have h := BialgHom.lTensor_coact_eq_tmul_one_of_forall_pairing_le
    (diagonalTorusCoordinateMap 1 R).hom ψ hq hφ
    fun y hy ↦ by
      obtain ⟨n, rfl⟩ := SplitTorus.exists_weightCharacter_const_eq y
      rw [pairing_weightCharacter_simpleCoroot, pairing_weightCharacter_simpleCoroot]
      exact not_lt.mp fun hn ↦ hy (htop n hn)
  -- Read the invariance of `φ` in the dual comodule on the matrix coefficients of `φ`.
  have h' := congrArg (fun t ↦ dualTensorHom R V _ t v) h
  rw [Comodule.dual_coact, Comodule.dualTensorHom_lTensor_dualCoact_apply,
    dualTensorHom_apply] at h'
  simpa [BialgHomClass.map_antipode] using h'

/-- **Morphisms to the binary forms** are determined by the coefficients of `xᵈ` of their values.
This holds over every commutative ring and for every representation `V`. It is the uniqueness in
Frobenius reciprocity `Comodule.inducedEquiv`: `R_d` is induced from the upper-triangular subgroup
by `binaryFormsInducedHom`, and evaluation at the identity reads off the coefficient of `xᵈ`. -/
theorem binaryForms_hom_ext {R : Type u} [CommRing R] {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R 2) V] {d : ℕ}
    {f g : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d)}
    (h : ∀ v, (f v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d) =
      (g v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d)) : f = g := by
  let _ := Comodule.groupLike (R := R) (C := UpperTriangular.coordinateHopfAlgebra R 2) (M := R)
    (UpperTriangular.diagonalGroupLike R 2 0 ^ d)⁻¹
  let _ := Comodule.Corestrict (M := V) (UpperTriangular.coordinateMap R 2).hom.toCoalgHom
  let _ := Comodule.Corestrict
    (M := Comodule.induced (UpperTriangular.coordinateMap R 2).hom.toCoalgHom R)
    (UpperTriangular.coordinateMap R 2).hom.toCoalgHom
  have key : (binaryFormsInducedHom R d).comp f = (binaryFormsInducedHom R d).comp g := by
    apply (Comodule.inducedEquiv (UpperTriangular.coordinateMap R 2).hom.toCoalgHom).injective
    refine Comodule.Hom.ext fun v ↦ ?_
    rw [Comodule.inducedEquiv_apply, Comodule.inducedEquiv_apply, Comodule.Hom.comp_apply,
      Comodule.Hom.comp_apply, Comodule.corestrictHom_apply, Comodule.corestrictHom_apply,
      Comodule.Hom.comp_apply, Comodule.Hom.comp_apply,
      inducedEval_binaryFormsInducedHom_eq_coeff, inducedEval_binaryFormsInducedHom_eq_coeff, h]
  refine Comodule.Hom.ext fun v ↦ (binaryFormsInducedHom_bijective d).injective ?_
  simpa only [Comodule.Hom.comp_apply] using congrArg (· v) key

/-- **Morphisms to the binary forms.** Let `V` be a representation of `SL₂` over a commutative ring,
finitely generated and projective as a module, such that no weight of its dual is larger than `d`.
For every functional `φ` of weight `d` on `V` there is a morphism `p : V → R_d` such that `φ(v)` is
the coefficient of `xᵈ` in `p(v)`. It is unique by
`TauCeti.SpecialLinear.binaryForms_hom_ext`. -/
theorem exists_hom_binaryForms_coeff_eq [Module.Finite R V] [Module.Projective R V] {d : ℕ}
    {φ : Dual R V}
    (hφ : φ ∈ torusWeightSpace (R := R) (Dual R V) d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := R) (Dual R V) n = ⊥) :
    ∃ p : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d),
      ∀ v, (p v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d) = φ v := by
  -- The functions `g ↦ φ(g⁻¹ v)` are polynomials `p v` in the first column of `g`.
  obtain ⟨p, hp⟩ := exists_hom_polynomial_eval_eq
    (rootSubgroupCoordinateMap_matrixCoefficient_eq hφ htop)
  -- The coefficient of `xᵈ` in `p v` is `φ v`. It suffices to show this for weight vectors `v`.
  have hcoeff : (MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp p.toLinearMap = φ := by
    refine Submodule.hom_ext_of_iSup_eq_top (iSup_torusWeightSpace_eq_top (R := R) V)
      fun n v hv ↦ ?_
    rw [LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap, MvPolynomial.lcoeff_apply]
    have hw := mem_torusWeightSpace_mvPolynomial_iff.mp
      (DiagonalizableGroup.map_mem_weightSpace _ p hv)
    by_cases hn : n = -d
    · rw [← hp, MvPolynomial.eval_single_one_eq_coeff fun m hm ↦ ?_]
      simpa [hn] using hw _ hm
    · rw [mem_torusWeightSpace_dual_iff.mp hφ n hn v hv]
      by_contra h
      exact hn (by simpa using (hw _ (MvPolynomial.mem_support_iff.mpr h)).symm)
  -- The component of degree `d` has the same coefficient of `xᵈ`.
  let c := (Comodule.polynomialHomogeneousComponentHom (coordinateHopfAlgebra R 2)
    (Pi.basisFun R (Fin 2)) d).comp p
  have hc (v : V) : c v = MvPolynomial.homogeneousComponent d (p v) := by
    rw [Comodule.Hom.comp_apply, Comodule.polynomialHomogeneousComponentHom_apply]
  refine ⟨c.codRestrict _ fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hc, mem_binaryForms]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d _
  · rw [Comodule.Hom.codRestrict_apply, hc, MvPolynomial.coeff_homogeneousComponent, ← hcoeff]
    simp

end Functional

/-! ### Vectors of largest weight -/

/-- **Morphisms out of the dual binary forms** are determined by their values at the functional
`δ_{xᵈ}` which reads off the coefficient of `xᵈ`. This holds over every commutative ring. -/
theorem dual_binaryForms_hom_ext {R : Type u} [CommRing R] {W : Type*} [AddCommMonoid W]
    [Module R W] [Comodule R (coordinateHopfAlgebra R 2) W] {d : ℕ}
    {f g : Comodule.Hom R (coordinateHopfAlgebra R 2) (Dual R (binaryForms R d)) W}
    (h : f ((MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms R d))) =
      g ((MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms R d)))) : f = g := by
  refine Comodule.Hom.ext fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := exists_coactComponent_lcoeff_comp_subtype_eq φ
  rw [Comodule.Hom.map_coactComponent, Comodule.Hom.map_coactComponent, h]

/-- **Morphisms from the dual binary forms.** Let `V` be a representation of `SL₂` over a
commutative ring, finitely generated and projective as a module, such that no weight of `V` is
larger than `d`. For every vector `v` of weight `d` of `V` there is a morphism `R_d* → V` which
sends the functional `δ_{xᵈ}` to `v`. It is unique by
`TauCeti.SpecialLinear.dual_binaryForms_hom_ext`. Over a field, `V` can be infinite-dimensional: see
`TauCeti.SpecialLinear.exists_hom_dual_binaryForms_apply_eq_of_field`. -/
theorem exists_hom_dual_binaryForms_apply_eq {R : Type u} [CommRing R] {V : Type v}
    [AddCommGroup V] [Module R V] [Comodule R (coordinateHopfAlgebra R 2) V] [Module.Finite R V]
    [Module.Projective R V] {d : ℕ} {v : V} (hv : v ∈ torusWeightSpace (R := R) V d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := R) V n = ⊥) :
    ∃ p : Comodule.Hom R (coordinateHopfAlgebra R 2) (Dual R (binaryForms R d)) V,
      p ((MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms R d))) = v := by
  -- Transpose the morphism `V* → R_d` of the functional `φ ↦ φ v`, and identify `V` with `V**`.
  have hbij : Function.Bijective (Comodule.dualEval R (coordinateHopfAlgebra R 2) V) := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEval_toLinearMap]
    exact Module.bijective_dual_eval R V
  obtain ⟨p, hp⟩ := exists_hom_binaryForms_coeff_eq (V := Dual R V) (d := d)
    (DiagonalizableGroup.map_mem_weightSpace _
      (Comodule.dualEval R (coordinateHopfAlgebra R 2) V) hv) fun n hn ↦ by simp [htop n hn]
  refine ⟨((Comodule.dualEval R (coordinateHopfAlgebra R 2) V).inverse hbij).comp p.dualMap,
    hbij.1 (LinearMap.ext fun φ ↦ ?_)⟩
  rw [Comodule.Hom.comp_apply, Comodule.Hom.apply_inverse_apply]
  simpa using hp φ

/-- **Morphisms from the dual binary forms, over a field.** Let `V` be a representation of `SL₂`
over a field, of any dimension, such that no weight of `V` is larger than `d`. For every vector `v`
of weight `d` of `V` there is a morphism `R_d* → V` which sends the functional `δ_{xᵈ}` to `v`. -/
theorem exists_hom_dual_binaryForms_apply_eq_of_field {k : Type u} [Field k] {V : Type v}
    [AddCommGroup V] [Module k V] [Comodule k (coordinateHopfAlgebra k 2) V] {d : ℕ} {v : V}
    (hv : v ∈ torusWeightSpace (R := k) V d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := k) V n = ⊥) :
    ∃ p : Comodule.Hom k (coordinateHopfAlgebra k 2) (Dual k (binaryForms k d)) V,
      p ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms k d))) = v := by
  -- The vector `v` lies in a finite-dimensional subrepresentation `N`.
  obtain ⟨N, hN, hvN⟩ :=
    Subcomodule.exists_finite_subcomodule_mem (R := k) (C := coordinateHopfAlgebra k 2) v
  have : FiniteDimensional k N := hN
  have hNV := Subcomodule.subtype_injective N
  have hv' : (⟨v, hvN⟩ : N) ∈ torusWeightSpace (R := k) N d := by
    rwa [torusWeightSpace_eq_comap_of_injective hNV, Submodule.mem_comap,
      Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply]
  obtain ⟨q, hq⟩ := exists_hom_dual_binaryForms_apply_eq hv' fun n hn ↦
    torusWeightSpace_eq_bot_of_injective hNV (htop n hn)
  exact ⟨N.subtype.comp q, by rw [Comodule.Hom.comp_apply, hq, Subcomodule.subtype_apply]⟩

end TauCeti.SpecialLinear
