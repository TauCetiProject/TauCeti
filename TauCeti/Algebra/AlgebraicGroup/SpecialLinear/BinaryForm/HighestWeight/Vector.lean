/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Dual
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.DynamicUnipotent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.HomogeneousComponent
import TauCeti.Algebra.Coalgebra.Subcomodule.Cyclic

/-!
# Morphisms of representations of `SL₂` from vectors of largest weight

Let `k` be a field of any characteristic, `R_d` the binary forms of degree `d`, a representation of
`SL₂`, and `R_d*` its dual. Classically `R_d` is the induced module `∇(d)` and `R_d*` the Weyl
module `Δ(d)`. The functional `δ_{xᵈ}` on `R_d` reads off the coefficient of `xᵈ`.

This file constructs morphisms to `R_d` and from `R_d*` for a finite-dimensional representation `V`.

* If no weight of `V*` is larger than `d`, then each functional `φ` of weight `d` on `V` is
  `δ_{xᵈ} ∘ p` for a morphism `p : V → R_d` (`exists_hom_binaryForms_coeff_eq`).
* If no weight of `V` is larger than `d`, then each vector `v` of weight `d` of `V` is the image of
  `δ_{xᵈ}` under a morphism `R_d* → V` (`exists_hom_dual_binaryForms_apply_eq`). There is only one
  such morphism (`dual_binaryForms_hom_ext`).

For the first statement, the upper unipotent subgroup fixes the functional `φ`, because `d` is the
largest weight of `V*`. So `g ↦ φ(g⁻¹ v)` is a polynomial in the first column of `g`, for every
vector `v`. This gives a morphism from `V` to `k[x, y]`, and `p` is its component of degree `d`. The
second statement is the first one for the dual of `V`.

## Main results

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `exists_hom_binaryForms_coeff_eq`: the morphism `V → R_d` of a functional of largest weight.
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

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [Comodule k (coordinateHopfAlgebra k 2) V]

/-! ### Functionals of largest weight -/

/-- The character `diag(t, t⁻¹) ↦ tⁿ` pairs with the cocharacter `t ↦ diag(t, t⁻¹)` to `n`. -/
private theorem pairing_weightCharacter (n : ℤ) :
    DiagonalizableGroup.pairing (SplitTorus.weightCharacter fun _ : ULift.{u} (Fin 1) ↦ n)
      (SplitTorus.cocharEquiv.symm fun _ ↦ 1) = n := by
  rw [SplitTorus.weightCharacter_def, SplitTorus.pairing_ofAdd_cocharEquiv_symm]
  simp

/-- The cocharacter `t ↦ diag(t, t⁻¹)` of `SL₂`, included in `GL₂`. -/
private theorem cocharacter_comp_coordinateMap {ψ : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ) →*
      Multiplicative ℤ} (hψ : ψ = SplitTorus.cocharEquiv.symm fun _ ↦ 1) :
    ((diagonalTorusCoordinateMap 1 k).hom.cocharacter ψ).comp (coordinateMap k 2).hom =
      GeneralLinear.weightCocharacter ![1, -1] := by
  subst hψ
  rw [BialgHom.cocharacter_comp]
  refine GeneralLinear.coordinateHopfAlgebra_bialgHom_ext k 2 fun a b ↦ ?_
  rw [GeneralLinear.weightCocharacter_apply_X, ← BialgHom.cocharacter_id_comp, BialgHom.comp_apply,
    hom_diagonalTorusCoordinateMap_comp_hom_coordinateMap,
    GeneralLinear.weightTorusCoordinateBialgHom_X]
  split_ifs
  · rw [BialgHom.cocharacter_id_single]
    -- The standard weights are `1` and `-1`.
    have ha : diagonalTorusWeight.{u} 1 a = fun _ ↦ ![1, -1] a := by
      fin_cases a <;> simp
    rw [← SplitTorus.weightCharacter_def, ha, ← DiagonalizableGroup.pairing_def,
      pairing_weightCharacter, LaurentPolynomial.T]
  · rw [map_zero]

/-- If no weight of `V*` is larger than `d`, then a functional of weight `d` on `V` is invariant
under the upper unipotent subgroup. -/
private theorem rootSubgroupCoordinateMap_matrixCoefficient_eq [FiniteDimensional k V] {d : ℤ}
    {φ : Dual k V} (hφ : φ ∈ torusWeightSpace (R := k) (Dual k V) d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := k) (Dual k V) n = ⊥) (v : V) :
    (rootSubgroupCoordinateMap (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom
      (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k 2) φ v) =
        φ v • (1 : AdditiveGroup.coordinateHopfAlgebra k) := by
  set q := (rootSubgroupCoordinateMap (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom
  have hq (h : coordinateHopfAlgebra k 2)
      (hh : h ∈ ((diagonalTorusCoordinateMap 1 k).hom.cocharacter
        (SplitTorus.cocharEquiv.symm fun _ ↦ 1)).unipotentDefiningHopfIdeal) :
      (HopfAlgebra.antipode k ∘ₗ q.toLinearMap) h = 0 :=
    (congrArg (HopfAlgebra.antipode k)
      (rootSubgroupCoordinateMap_eq_zero_of_mem_unipotentDefiningHopfIdeal
        (cocharacter_comp_coordinateMap rfl) zero_ne_one (by simp) hh)).trans (map_zero _)
  have h := BialgHom.lTensor_coact_eq_tmul_one_of_forall_pairing_le
    (diagonalTorusCoordinateMap 1 k).hom (SplitTorus.cocharEquiv.symm fun _ ↦ 1) hq hφ
    fun y hy ↦ by
      obtain ⟨n, rfl⟩ := exists_weightCharacter_eq y
      rw [pairing_weightCharacter, pairing_weightCharacter]
      exact not_lt.mp fun hn ↦ hy (htop n hn)
  -- Read the invariance of `φ` in the dual comodule on the matrix coefficients of `φ`.
  have h' := congrArg (fun t ↦ dualTensorHom k V _ t v) h
  rw [Comodule.dual_coact, Comodule.dualTensorHom_lTensor_dualCoact_apply,
    dualTensorHom_apply] at h'
  simpa [BialgHomClass.map_antipode] using h'

/-- The value at `(1, 0)` of a polynomial whose monomials `xⁱ yʲ` have `j - i = -d` is the
coefficient of `xᵈ`. -/
private theorem eval_eq_coeff {f : MvPolynomial (Fin 2) k} {d : ℕ}
    (hf : ∀ s ∈ f.support, (s 1 : ℤ) - s 0 = -d) :
    MvPolynomial.eval (Pi.single 0 1) f = f.coeff (Finsupp.single 0 d) := by
  rw [MvPolynomial.eval_eq, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    fin_cases i <;> simp
  · intro s hs hsd
    have := hf s hs
    by_cases h1 : s 1 = 0
    · refine absurd (Finsupp.ext fun i ↦ ?_) hsd
      fin_cases i
      · simp; omega
      · simp [h1]
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h1) ?_)
      simp [h1]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

/-- **Morphisms to the binary forms.** Let `V` be a finite-dimensional representation of `SL₂` such
that no weight of its dual is larger than `d`. For every functional `φ` of weight `d` on `V` there
is a morphism `p : V → R_d` such that `φ(v)` is the coefficient of `xᵈ` in `p(v)`. -/
theorem exists_hom_binaryForms_coeff_eq [FiniteDimensional k V] {d : ℕ} {φ : Dual k V}
    (hφ : φ ∈ torusWeightSpace (R := k) (Dual k V) d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := k) (Dual k V) n = ⊥) :
    ∃ p : Comodule.Hom k (coordinateHopfAlgebra k 2) V (binaryForms k d),
      ∀ v, (p v : MvPolynomial (Fin 2) k).coeff (Finsupp.single 0 d) = φ v := by
  -- The morphism `v ↦ (g ↦ φ(g⁻¹ v))` to the functions on `SL₂`.
  let F := (Comodule.matrixCoefficientHom (C := coordinateHopfAlgebra k 2) φ).antipodeToLeftRegular
  let _ := Comodule.leftRegular k (coordinateHopfAlgebra k 2)
  have hFm (m : V) : F m = HopfAlgebra.antipode k
      (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k 2) φ m) := by
    rw [Comodule.Hom.antipodeToLeftRegular_apply, Comodule.matrixCoefficientHom_apply]
  -- Its values are polynomials in the first column.
  let p := F.codRestrictOfInjective (columnOrbitHom k 2 0) columnOrbitHom_two_zero_injective
    fun m ↦ by
      rw [hFm]
      exact antipode_matrixCoefficient_mem_range_columnOrbitHom
        (rootSubgroupCoordinateMap_matrixCoefficient_eq hφ htop) m
  have hp (v : V) : MvPolynomial.eval (Pi.single 0 1) (p v) = φ v := by
    rw [← counit_columnOrbitHom, Comodule.Hom.codRestrictOfInjective_comp_apply, hFm,
      HopfAlgebra.counit_antipode, Comodule.counit_matrixCoefficient]
  -- The coefficient of `xᵈ` and `φ` agree on the vectors of each weight.
  have hcoeff (v : V) : (p v).coeff (Finsupp.single 0 d) = φ v := by
    have hv : v ∈ ⨆ n, torusWeightSpace (R := k) V n :=
      iSup_torusWeightSpace_eq_top (R := k) V ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hx, hy, map_add]
    | mem n v hv =>
      have hw := mem_torusWeightSpace_mvPolynomial_iff.mp
        (DiagonalizableGroup.map_mem_weightSpace _ p hv)
      by_cases hn : n = -d
      · rw [← hp, eval_eq_coeff fun s hs ↦ (hw s hs).trans hn]
      · rw [mem_torusWeightSpace_dual_iff.mp hφ n hn v hv]
        by_contra h
        exact hn (by simpa using (hw _ (MvPolynomial.mem_support_iff.mpr h)).symm)
  -- The component of degree `d` has the same coefficient of `xᵈ`.
  let c := (Comodule.polynomialHomogeneousComponentHom (coordinateHopfAlgebra k 2)
    (Pi.basisFun k (Fin 2)) d).comp p
  have hc (v : V) : c v = MvPolynomial.homogeneousComponent d (p v) := by
    rw [Comodule.Hom.comp_apply, Comodule.polynomialHomogeneousComponentHom_apply]
  refine ⟨c.codRestrict _ fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hc, mem_binaryForms]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d _
  · rw [Comodule.Hom.codRestrict_apply, hc, MvPolynomial.coeff_homogeneousComponent, ← hcoeff]
    simp

/-! ### Vectors of largest weight -/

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

/-- **Morphisms from the dual binary forms.** Let `V` be a finite-dimensional representation of
`SL₂` such that no weight of `V` is larger than `d`. For every vector `v` of weight `d` of `V` there
is a morphism `R_d* → V` which sends the functional `δ_{xᵈ}` to `v`. It is unique by
`TauCeti.SpecialLinear.dual_binaryForms_hom_ext`. -/
theorem exists_hom_dual_binaryForms_apply_eq [FiniteDimensional k V] {d : ℕ} {v : V}
    (hv : v ∈ torusWeightSpace (R := k) V d)
    (htop : ∀ n : ℤ, d < n → torusWeightSpace (R := k) V n = ⊥) :
    ∃ p : Comodule.Hom k (coordinateHopfAlgebra k 2) (Dual k (binaryForms k d)) V,
      p ((MvPolynomial.lcoeff k (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms k d))) = v := by
  have hbij : Function.Bijective (Comodule.dualEval k (coordinateHopfAlgebra k 2) V) := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEval_toLinearMap]
    exact Module.bijective_dual_eval k V
  obtain ⟨p, hp⟩ := exists_hom_binaryForms_coeff_eq (V := Dual k V) (d := d)
    (DiagonalizableGroup.map_mem_weightSpace _
      (Comodule.dualEval k (coordinateHopfAlgebra k 2) V) hv) fun n hn ↦ by
        simp [htop n hn]
  refine ⟨((Comodule.dualEval k (coordinateHopfAlgebra k 2) V).inverse hbij).comp p.dualMap, ?_⟩
  refine hbij.1 (LinearMap.ext fun φ ↦ ?_)
  rw [Comodule.Hom.comp_apply, Comodule.Hom.apply_inverse_apply]
  simpa using hp φ

end TauCeti.SpecialLinear
