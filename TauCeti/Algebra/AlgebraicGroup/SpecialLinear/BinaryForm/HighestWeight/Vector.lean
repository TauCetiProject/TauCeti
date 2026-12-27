/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Dual
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.DynamicUnipotent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.IntegralCharacter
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
* If the ring is a field and no weight of `V` is larger than `d`, then each vector `v` of weight `d`
  of `V` is the image of `δ_{xᵈ}` under a morphism `R_d* → V`
  (`exists_hom_dual_binaryForms_apply_eq`). There is only one such morphism
  (`dual_binaryForms_hom_ext`).

For the first statement, the upper unipotent subgroup fixes the functional `φ`, because `d` is the
largest weight of `V*`. So `g ↦ φ(g⁻¹ v)` is a polynomial in the first column of `g`, for every
vector `v`. This gives a morphism from `V` to the polynomials in `x` and `y`, and `p` is its
component of degree `d`. The second statement is the first one for the dual of a finite-dimensional
subrepresentation of `V` which contains `v`.

## Main results

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `exists_hom_binaryForms_coeff_eq`: the morphism `V → R_d` of a functional of largest weight, over
  every commutative ring.
* `binaryForms_hom_ext`: a morphism to `R_d` is determined by the coefficients of `xᵈ` of its
  values. This holds over every commutative ring.
* `exists_hom_dual_binaryForms_apply_eq`: the morphism `R_d* → V` of a vector of largest weight.
* `dual_binaryForms_hom_ext`: a morphism out of `R_d*` is determined by its value at `δ_{xᵈ}`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.13 (the universal
  property of the Weyl modules).
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u v

attribute [local instance] standardComodule polynomialComodule Comodule.dual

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
This holds over every commutative ring and for every representation `V`: the value of `f v` at the
first column of `g` is the coefficient of `xᵈ` in `f (g⁻¹ v)`. -/
theorem binaryForms_hom_ext {R : Type u} [CommRing R] {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R 2) V] {d : ℕ}
    {f g : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d)}
    (h : ∀ v, (f v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d) =
      (g v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d)) : f = g := by
  -- The function `g ↦ (p v)(g⁻¹ e₀)` for a morphism `p : V → R_d`.
  let F (p : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d)) :
      Comodule.Hom R (coordinateHopfAlgebra R 2) V (coordinateHopfAlgebra R 2) :=
    letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    ((columnOrbitHom R 2 0).comp ((binaryForms R d).subtype.comp p)).antipodeOfLeftRegular
  have hF (p : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d)) (v : V) :
      F p v = HopfAlgebra.antipode R
        (letI := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
         columnOrbitHom R 2 0 (p v : MvPolynomial (Fin 2) R)) := by
    rw [Comodule.Hom.antipodeOfLeftRegular_apply]
    let _ := Comodule.leftRegular R (coordinateHopfAlgebra R 2)
    rw [Comodule.Hom.comp_apply, Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
  -- Its value at the identity is the coefficient of `xᵈ` in `p v`.
  have hε (p : Comodule.Hom R (coordinateHopfAlgebra R 2) V (binaryForms R d)) (v : V) :
      Coalgebra.counit (R := R) (F p v) =
        (p v : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 d) := by
    rw [hF, HopfAlgebra.counit_antipode, counit_columnOrbitHom]
    refine MvPolynomial.eval_single_one_eq_coeff fun n hn ↦ ?_
    simpa using (mem_binaryForms.mp (p v).property).add_eq_of_mem_support hn
  refine Comodule.Hom.ext fun v ↦ Subtype.ext (columnOrbitHom_two_zero_injective
    (Function.Involutive.injective (HopfAlgebra.antipode_antipode (R := R)) ?_))
  rw [← hF, ← hF, ← Comodule.matrixCoefficient_counit_comp (F f),
    ← Comodule.matrixCoefficient_counit_comp (F g)]
  congr 1
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap,
    Comodule.Hom.coe_toLinearMap, hε, hε, h w]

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

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [Comodule k (coordinateHopfAlgebra k 2) V]

/-- **Morphisms out of the dual binary forms** are determined by their values at the functional
`δ_{xᵈ}` which reads off the coefficient of `xᵈ`. -/
theorem dual_binaryForms_hom_ext {W : Type*} [AddCommMonoid W] [Module k W]
    [Comodule k (coordinateHopfAlgebra k 2) W] {d : ℕ}
    {f g : Comodule.Hom k (coordinateHopfAlgebra k 2) (Dual k (binaryForms k d)) W}
    (h : f ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms k d))) =
      g ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms k d)))) : f = g := by
  have htop := eq_top_of_lcoeff_comp_subtype_mem
    (Subcomodule.self_mem_cyclic (k := k) (C := coordinateHopfAlgebra k 2)
      ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms k d))))
  refine Comodule.Hom.ext fun φ ↦ ?_
  obtain ⟨ψ, rfl⟩ := Subcomodule.mem_cyclic.mp (htop ▸ Subcomodule.mem_top φ)
  rw [Comodule.Hom.map_coactComponent, Comodule.Hom.map_coactComponent, h]

/-- **Morphisms from the dual binary forms.** Let `V` be a representation of `SL₂` such that no
weight of `V` is larger than `d`. For every vector `v` of weight `d` of `V` there is a morphism
`R_d* → V` which sends the functional `δ_{xᵈ}` to `v`. It is unique by
`TauCeti.SpecialLinear.dual_binaryForms_hom_ext`. -/
theorem exists_hom_dual_binaryForms_apply_eq {d : ℕ} {v : V}
    (hv : v ∈ torusWeightSpace (R := k) V d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := k) V n = ⊥) :
    ∃ p : Comodule.Hom k (coordinateHopfAlgebra k 2) (Dual k (binaryForms k d)) V,
      p ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms k d))) = v := by
  -- The vector `v` lies in a finite-dimensional subrepresentation `N`, which is its own bidual.
  obtain ⟨N, hN, hvN⟩ :=
    Subcomodule.exists_finite_subcomodule_mem (R := k) (C := coordinateHopfAlgebra k 2) v
  have : FiniteDimensional k N := hN
  have hNV := Subcomodule.subtype_injective N
  have hv' : (⟨v, hvN⟩ : N) ∈ torusWeightSpace (R := k) N d := by
    rwa [torusWeightSpace_eq_comap_of_injective hNV, Submodule.mem_comap,
      Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply]
  have hbij : Function.Bijective (Comodule.dualEval k (coordinateHopfAlgebra k 2) N) := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEval_toLinearMap]
    exact Module.bijective_dual_eval k N
  obtain ⟨p, hp⟩ := exists_hom_binaryForms_coeff_eq (V := Dual k N) (d := d)
    (DiagonalizableGroup.map_mem_weightSpace _
      (Comodule.dualEval k (coordinateHopfAlgebra k 2) N) hv') fun n hn ↦ by
        simp [torusWeightSpace_eq_bot_of_injective hNV (htop n hn)]
  let q := ((Comodule.dualEval k (coordinateHopfAlgebra k 2) N).inverse hbij).comp p.dualMap
  have hq : q ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
      (SMulMemClass.subtype (binaryForms k d))) = ⟨v, hvN⟩ := by
    refine hbij.1 (LinearMap.ext fun φ ↦ ?_)
    rw [Comodule.Hom.comp_apply, Comodule.Hom.apply_inverse_apply]
    simpa using hp φ
  exact ⟨N.subtype.comp q, by rw [Comodule.Hom.comp_apply, hq, Subcomodule.subtype_apply]⟩

end TauCeti.SpecialLinear
