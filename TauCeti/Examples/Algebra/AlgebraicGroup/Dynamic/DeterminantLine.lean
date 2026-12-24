/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.DeterminantLine
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# Determinant lines in the standard representation of `GLₙ`

The determinant line of the whole standard representation `kⁿ` of `GLₙ` is `⋀ⁿ kⁿ`, on which `GLₙ`
acts through the determinant. Its weight for the diagonal torus is `(1, …, 1)`, the restriction of
the determinant.

For `GL₂` and the cocharacter `ψ(t) = diag(t, 1)` of the diagonal torus, whose dynamic parabolic
subgroup is the group of upper triangular matrices, the first basis vector `e₀` spans the sum of
the weight spaces of the weights `x` with `⟨x, ψ⟩ ≥ 1`. The determinant line of this line has the
weight `(1, 0)` and is spanned by a vector fixed by the dynamic unipotent subgroup of `ψ`.
-/

public section

open Module TauCeti.Cocharacter TauCeti.DiagonalizableGroup TauCeti.GeneralLinear
open scoped TensorProduct

namespace TauCeti.Examples

universe u

variable (k : Type u) [Field k]

attribute [local instance] standardComodule Comodule.exteriorPower

/-- The determinant line of the standard representation `kⁿ` of `GLₙ` has the diagonal-torus weight
`(1, …, 1)`. -/
theorem detWeight_standardComodule_top (n : ℕ) :
    detWeight (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
        (⊤ : Submodule k (Fin n → k)) = SplitTorus.weightCharacter fun _ ↦ 1 := by
  rw [detWeight_eq_prod ((Pi.basisFun k (Fin n)).map Submodule.topEquiv.symm)
    (x := fun i ↦ Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) fun i ↦ by
      simpa using single_mem_weightSpace_diagonalTorus i]
  apply Multiplicative.toAdd.injective
  ext ⟨j⟩
  simp [toAdd_prod, Finsupp.single_apply]

/-- The weight `(1, …, 1)` of the diagonal torus of `GLₙ` is the restriction of the determinant. -/
theorem diagonalTorusCoordinateMap_determinantGroupLike (n : ℕ) :
    ((diagonalTorusCoordinateMap (R := k) (N := n)).hom.mapGroupLike (determinantGroupLike k n) :
        MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) =
      MonoidAlgebra.single (SplitTorus.weightCharacter fun _ ↦ 1) 1 := by
  have h : (genericMatrix k n).map (diagonalTorusCoordinateMap (R := k) (N := n)).hom =
      Matrix.diagonal fun i ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 := by
    ext i j : 1
    rw [Matrix.map_apply, genericMatrix_apply, Matrix.diagonal_apply]
    exact diagonalTorusCoordinateMap_X i j
  have hprod : ∏ i : Fin n, Multiplicative.ofAdd (Finsupp.single (ULift.up.{u} i) (1 : ℤ)) =
      SplitTorus.weightCharacter fun _ ↦ 1 := by
    apply Multiplicative.toAdd.injective
    ext ⟨j⟩
    simp [toAdd_prod, Finsupp.single_apply]
  rw [val_mapGroupLike_determinantGroupLike, h, Matrix.det_diagonal, ← hprod]
  simp only [← MonoidAlgebra.of_apply, map_prod]

/-- The line of the first basis vector of the standard representation of `GL₂` has the determinant
weight `(1, 0)`. -/
theorem detWeight_standardComodule_span_single_zero :
    detWeight (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
        (k ∙ (Pi.single 0 1 : Fin 2 → k)) = SplitTorus.weightCharacter fun i ↦ ![1, 0] i.down := by
  rw [detWeight_eq_prod ((Basis.singleton Unit k).map
      (LinearEquiv.toSpanNonzeroSingleton k (Fin 2 → k) (Pi.single 0 1) (by simp)))
    (x := fun _ ↦ Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1)) fun _ ↦ by
      simpa using single_mem_weightSpace_diagonalTorus (0 : Fin 2)]
  apply Multiplicative.toAdd.injective
  ext ⟨j⟩
  fin_cases j <;> simp

/-- For the cocharacter `ψ(t) = diag(t, 1)`, the sum of the weight spaces of the standard
representation of `GL₂` of the weights `x` with `⟨x, ψ⟩ ≥ 1` is the line of the first basis
vector. -/
theorem iSup_weightSpace_standardComodule_eq_span_single_zero :
    ⨆ (x) (_ : 1 ≤ pairing x (SplitTorus.cocharEquiv.symm fun i : ULift.{u} (Fin 2) ↦
        ![1, 0] i.down)),
      weightSpace (Fin 2 → k) (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom x =
        k ∙ Pi.single 0 1 := by
  have h₀ : (Pi.single 0 1 : Fin 2 → k) ∈
      (weightCocharacter ![1, 0]).cocharacterWeightSpace (Fin 2 → k) 1 :=
    single_mem_cocharacterWeightSpace_weightCocharacter ![1, 0] 0
  have h₁ : (Pi.single 1 1 : Fin 2 → k) ∈
      (weightCocharacter ![1, 0]).cocharacterWeightSpace (Fin 2 → k) 0 :=
    single_mem_cocharacterWeightSpace_weightCocharacter ![1, 0] 1
  rw [← BialgHom.weightFiltration_cocharacter,
    cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm]
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · have hdecomp : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      simpa only [Fin.sum_univ_two] using pi_eq_sum_univ' v
    -- The component of `v` of weight `0` is `v₁ e₁`, and it vanishes.
    have h := (BialgHom.mem_weightFiltration_iff _).mp hv 0 (by decide)
    rw [hdecomp, map_add, map_smul, map_smul,
      BialgHom.cocharacterWeightProj_of_mem_of_ne _ (by decide) h₀,
      BialgHom.cocharacterWeightProj_of_mem _ h₁, smul_zero, zero_add] at h
    rw [hdecomp, h, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact BialgHom.cocharacterWeightSpace_le_weightFiltration _ _ le_rfl h₀

/-- The determinant line of `k e₀` in the standard representation of `GL₂` is spanned by a highest
weight vector of weight `(1, 0)` for the cocharacter `ψ(t) = diag(t, 1)`: a nonzero vector of this
weight, fixed by the dynamic unipotent subgroup of `ψ`. -/
theorem exists_ne_zero_range_exteriorPower_map_span_single_zero_eq_span_singleton :
    let π := (diagonalTorusCoordinateMap (R := k) (N := 2)).hom
    let ψ := SplitTorus.cocharEquiv.symm fun i : ULift.{u} (Fin 2) ↦ ![1, 0] i.down
    let N := k ∙ (Pi.single 0 1 : Fin 2 → k)
    ∃ w ≠ 0, LinearMap.range (exteriorPower.map (finrank k N) N.subtype) = k ∙ w ∧
      w ∈ weightSpace (⋀[k]^(finrank k N) (Fin 2 → k)) π.toCoalgHom
        (SplitTorus.weightCharacter fun i ↦ ![1, 0] i.down) ∧
      (CommHopfAlgCat.mkQuotient (.of k (coordinateHopfAlgebra k 2))
          (π.cocharacter ψ).unipotentDefiningHopfIdeal).hom.toLinearMap.lTensor _
        (Comodule.coact w) = w ⊗ₜ[k] 1 := by
  intro π ψ N
  let := Comodule.Corestrict (M := Fin 2 → k) (CommHopfAlgCat.mkQuotient
    (.of k (coordinateHopfAlgebra k 2))
    (parabolicDefiningHopfIdeal (π.cocharacter ψ))).hom.toCoalgHom
  let N' := (π.cocharacter ψ).parabolicWeightFiltration (Fin 2 → k) 1
  have hN : N'.toSubmodule = N :=
    ((π.cocharacter ψ).parabolicWeightFiltration_toSubmodule _ 1).trans
      ((π.weightFiltration_cocharacter _ ψ 1).trans
        (iSup_weightSpace_standardComodule_eq_span_single_zero k))
  have key := BialgHom.exists_ne_zero_range_exteriorPower_map_eq_span_singleton
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
    (BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal (π.cocharacter ψ)) N'
  rwa [hN, detWeight_standardComodule_span_single_zero] at key

end TauCeti.Examples
