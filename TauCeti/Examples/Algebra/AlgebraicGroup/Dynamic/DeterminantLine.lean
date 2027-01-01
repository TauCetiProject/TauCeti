/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.DeterminantLine
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Determinant
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# Determinant lines in the standard representation of `GLₙ`

The determinant line of the whole standard representation `kⁿ` of `GLₙ` is `⋀ⁿ kⁿ`, on which `GLₙ`
acts through the determinant. Its weight for the diagonal torus is `(1, …, 1)`, the restriction of
the determinant (`TauCeti.GeneralLinear.diagonalTorusCoordinateMap_determinantGroupLike`).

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
      simpa using single_mem_weightSpace_diagonalTorus i,
    ← SplitTorus.prod_ofAdd_single_eq_weightCharacter]
  exact Fintype.prod_equiv Equiv.ulift.symm _ _ fun _ ↦ rfl

/-- The line of the first basis vector of the standard representation of `GL₂` has the determinant
weight `(1, 0)`. -/
theorem detWeight_standardComodule_span_single_zero :
    detWeight (diagonalTorusCoordinateMap (R := k) (N := 2)).hom.toCoalgHom
        (k ∙ (Pi.single 0 1 : Fin 2 → k)) = SplitTorus.weightCharacter fun i ↦ ![1, 0] i.down := by
  rw [detWeight_span_singleton (by simp) (single_mem_weightSpace_diagonalTorus (0 : Fin 2))]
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
  have h : {i : Fin 2 | (1 : ℤ) ≤ ![1, 0] i} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [← BialgHom.weightFiltration_cocharacter,
    cocharacter_diagonalTorusCoordinateMap_cocharEquiv_symm, weightFiltration_weightCocharacter, h,
    Set.image_singleton]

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
