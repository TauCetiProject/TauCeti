/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Coordinate
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal
public import TauCeti.Algebra.DirectSum.Internal

/-!
# Descent of cocharacters of the general linear group

Let `k → K` be a homomorphism of commutative rings. A cocharacter `l : 𝔾ₘ → GL_{n,K}`, given on
coordinate rings as a bialgebra morphism `K ⊗[k] O(GL_{n,k}) → K[T;T⁻¹]`, grades the standard
representation `K ⊗[k] kⁿ` by its weight spaces, on which `t ∈ 𝔾ₘ` acts by `t ^ m`. This file
proves that `l` is the base change of a cocharacter of `GL_{n,k}` exactly when this grading is
defined over `k`: there is an internal grading `W` of `kⁿ` by `k`-submodules whose base change
is the weight decomposition of `l`. The descended cocharacter has `W m` as its `m`-weight space,
so it acts on `W m` by `t ↦ t ^ m`.

The proof rests on two facts. Weight spaces commute with base change of a cocharacter
(`BialgHom.weightSpace_baseChangeCocharacter`), which gives one direction. Conversely, a
morphism `K ⊗[k] O(GL_{n,k}) → K[X]` into a group algebra is determined by the weight spaces of
the standard representation (`TauCeti.GeneralLinear.eq_of_forall_weightSpace_eq`): these
determine the coaction, whose coefficient matrix in the standard basis is the image of the generic
matrix. A grading `W` of `kⁿ` is a comodule over `k[Multiplicative ℤ]`
(`DirectSum.IsInternal.monoidAlgebraComodule`), whose coordinate morphism is the descended
cocharacter.

This is the descent criterion for the weight of a Hodge structure: the weight cocharacter of a
homomorphism `S → GL(V)_ℝ` from the Deligne torus is defined over `ℚ` exactly when the real
weight decomposition of `V_ℝ` comes from a rational grading of `V`.

## Main results

* `TauCeti.GeneralLinear.eq_of_forall_weightSpace_eq`: a morphism
  `K ⊗[k] O(GL_{n,k}) → K[X]` is determined by the weight spaces of `K ⊗[k] kⁿ`.
* `TauCeti.GeneralLinear.exists_baseChangeCocharacter_eq_iff`: **a cocharacter of `GL_{n,K}` is
  the base change of a cocharacter of `GL_{n,k}` exactly when its weight decomposition is the base
  change of an internal grading of `kⁿ`.**
* `TauCeti.GeneralLinear.exists_baseChangeCocharacter_eq_and_weightSpace_eq`: the cocharacter
  descended from such a grading `W` has `W m` as its `m`-weight space.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a and §12.c.
* J. S. Milne, *Introduction to Shimura varieties*, §2, *Homomorphisms `S → GL(V)`*, p. 26.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

variable {k : Type u} {K : Type v} [CommRing k] [CommRing K] [Algebra k K] {n : ℕ}

attribute [local instance] standardComodule

/-- The coaction of `1 ⊗ eⱼ` in the standard representation `K ⊗[k] kⁿ`, pushed along a coalgebra
morphism `f`, is the `j`-th column of the image under `f` of the generic matrix. -/
private theorem map_baseChangeCoact_one_tmul_single {C : Type*} [AddCommGroup C] [Module K C]
    [Coalgebra K C] (f : K ⊗[k] coordinateHopfAlgebra k n →ₗc[K] C) (j : Fin n) :
    TensorProduct.map LinearMap.id f.toLinearMap
        (Comodule.baseChangeCoact (R := k) (H := coordinateHopfAlgebra k n) K
          (1 ⊗ₜ[k] (Pi.single j 1 : Fin n → k))) =
      ∑ i, (1 ⊗ₜ[k] (Pi.single i 1 : Fin n → k)) ⊗ₜ[K] f (1 ⊗ₜ[k] genericMatrix k n i j) := by
  let _ := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
  let _ : Comodule K C (K ⊗[k] (Fin n → k)) := Comodule.Corestrict f
  have h := Comodule.coact_basis_eq_sum_coefficientMatrix (C := C)
    ((Pi.basisFun k (Fin n)).baseChange K) j
  rw [Comodule.coefficientMatrix_corestrict, Comodule.coefficientMatrix_baseChange,
    coefficientMatrix_basisFun] at h
  simpa [Module.Basis.baseChange_apply] using h

/-- **A morphism into a group algebra is determined by its weight spaces.** Two bialgebra
morphisms `f g : K ⊗[k] O(GL_{n,k}) → K[X]` whose weight spaces on the standard representation
`K ⊗[k] kⁿ` coincide are equal. -/
theorem eq_of_forall_weightSpace_eq {X : Type*} [Monoid X]
    {f g : K ⊗[k] coordinateHopfAlgebra k n →ₐc[K] MonoidAlgebra K X}
    (h : ∀ x,
      letI := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
      DiagonalizableGroup.weightSpace (K ⊗[k] (Fin n → k)) f.toCoalgHom x =
        DiagonalizableGroup.weightSpace (K ⊗[k] (Fin n → k)) g.toCoalgHom x) :
    f = g := by
  classical
  let _ := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
  -- The weight spaces determine the pushed-forward coactions.
  have hcoact (v : K ⊗[k] (Fin n → k)) :
      TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (Comodule.coact v) =
        TensorProduct.map LinearMap.id g.toCoalgHom.toLinearMap (Comodule.coact v) := by
    have hv : v ∈ ⨆ x, DiagonalizableGroup.weightSpace (K ⊗[k] (Fin n → k)) f.toCoalgHom x := by
      rw [(DiagonalizableGroup.isInternal_weightSpace _ _).submodule_iSup_eq_top]
      trivial
    refine Submodule.iSup_induction _ (motive := fun v ↦
      TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (Comodule.coact v) =
        TensorProduct.map LinearMap.id g.toCoalgHom.toLinearMap (Comodule.coact v)) hv
      (fun x w hw ↦ ?_) (by simp) (fun w w' hw hw' ↦ by simp only [map_add, hw, hw'])
    rw [DiagonalizableGroup.mem_weightSpace.mp hw,
      DiagonalizableGroup.mem_weightSpace.mp ((h x).le hw)]
  -- Reading off coefficients in the standard basis gives agreement on the generic matrix.
  have hX (i j : Fin n) :
      f (1 ⊗ₜ[k] genericMatrix k n i j) = g (1 ⊗ₜ[k] genericMatrix k n i j) := by
    have hj := hcoact (1 ⊗ₜ[k] Pi.single j 1)
    rw [Comodule.baseChange_coact, map_baseChangeCoact_one_tmul_single,
      map_baseChangeCoact_one_tmul_single] at hj
    have hcoord := congrArg (TensorProduct.lid K (MonoidAlgebra K X) ∘
      LinearMap.rTensor (MonoidAlgebra K X) (((Pi.basisFun k (Fin n)).baseChange K).coord i)) hj
    simpa [Module.Basis.baseChange_apply, Pi.single_apply, BialgHom.toCoalgHom_apply] using
      hcoord
  refine BialgHom.coe_toAlgHom_injective
    (coordinateHopfAlgebra_baseChange_algHom_ext k K n fun i j ↦ ?_)
  simpa [genericMatrix_apply] using hX i j

/-- Restricting the standard representation of `GL_{n,k}` along the coordinate morphism of a
comodule `ρ` on `kⁿ` over a group algebra recovers the weight spaces of `ρ`. -/
private theorem weightSpace_coordinateBialgHom {X : Type*} [CommGroup X]
    (ρ : Comodule k (MonoidAlgebra k X) (Fin n → k)) (x : X) :
    DiagonalizableGroup.weightSpace (Fin n → k)
        (Comodule.coordinateBialgHom (H := MonoidAlgebra k X) (Pi.basisFun k (Fin n))).toCoalgHom
        x =
      Comodule.weightSpace k X (Fin n → k) x := by
  let b := Pi.basisFun k (Fin n)
  have hρ : corestrictStandardComodule k n
      (Comodule.coordinateBialgHom (H := MonoidAlgebra k X) b) = ρ := by
    refine Comodule.ext (b.ext fun j ↦ ?_)
    have h := b.comoduleOfCoordinateBialgHom_coact_basis
      (Comodule.coordinateBialgHom (H := MonoidAlgebra k X) b) j
    rw [b.comoduleOfCoordinateBialgHom_coordinateBialgHom] at h
    rw [h]
    simp [b, standardComodule_coact, genericMatrix_apply, BialgHom.toCoalgHom_apply]
  -- `corestrictStandardComodule` is by definition the corestriction defining the left side.
  rw [DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace]
  conv_rhs => rw [← hρ]

/-- **A rational grading descends a cocharacter of the general linear group.** If the weight
decomposition of the standard representation `K ⊗[k] kⁿ` for a cocharacter
`l : K ⊗[k] O(GL_{n,k}) → K[T;T⁻¹]` is the base change of an internal grading `W` of `kⁿ`, then
`l` is the base change of a cocharacter `μ` of `GL_{n,k}` whose `m`-weight space is `W m`, so
that `μ(t)` acts on `W m` by `t ^ m`. -/
theorem exists_baseChangeCocharacter_eq_and_weightSpace_eq
    (l : K ⊗[k] coordinateHopfAlgebra k n →ₐc[K] LaurentPolynomial K)
    {W : ℤ → Submodule k (Fin n → k)} (hW : DirectSum.IsInternal W)
    (hWl : ∀ m,
      letI := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
      (W m).baseChange K = DiagonalizableGroup.weightSpace (K ⊗[k] (Fin n → k))
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l).toCoalgHom)
        (Multiplicative.ofAdd m)) :
    ∃ μ : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
      μ.baseChangeCocharacter K = l ∧ ∀ m,
        DiagonalizableGroup.weightSpace (Fin n → k)
          (((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp μ).toCoalgHom)
          (Multiplicative.ofAdd m) = W m := by
  let _ := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
  let ρ := (hW.comp_equiv Multiplicative.toAdd).monoidAlgebraComodule
  let μ : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k :=
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).symm.toBialgHom.comp
      (Comodule.coordinateBialgHom (H := MonoidAlgebra k (Multiplicative ℤ))
        (Pi.basisFun k (Fin n)))
  have hμ : (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp μ =
      Comodule.coordinateBialgHom (H := MonoidAlgebra k (Multiplicative ℤ))
        (Pi.basisFun k (Fin n)) := by
    ext c
    simp [μ]
  -- The `m`-weight space of `μ` is `W m`.
  have hμW (m : ℤ) : DiagonalizableGroup.weightSpace (Fin n → k)
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp μ).toCoalgHom)
      (Multiplicative.ofAdd m) = W m := by
    rw [hμ, weightSpace_coordinateBialgHom ρ,
      DirectSum.IsInternal.weightSpace_monoidAlgebraComodule, Function.comp_apply, toAdd_ofAdd]
  refine ⟨μ, ?_, hμW⟩
  have key : (AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp
      (μ.baseChangeCocharacter K) =
        (AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l := by
    refine eq_of_forall_weightSpace_eq fun x ↦ ?_
    rw [← ofAdd_toAdd x, BialgHom.weightSpace_baseChangeCocharacter, ← hWl, hμW]
  exact BialgHom.ext fun c ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).injective
    (DFunLike.congr_fun key c)

/-- **Descent of cocharacters of the general linear group.** A cocharacter
`l : K ⊗[k] O(GL_{n,k}) → K[T;T⁻¹]` of `GL_{n,K}` is the base change of a cocharacter of
`GL_{n,k}` exactly when its weight decomposition of the standard representation `K ⊗[k] kⁿ` is
the base change of an internal grading `W` of `kⁿ` by `k`-submodules.

For a descended cocharacter `μ`, `W m` is the `m`-weight space of `μ`, on which `μ(t)` acts by
`t ^ m`; conversely, the cocharacter descended from `W` has `W m` as its `m`-weight space
(`TauCeti.GeneralLinear.exists_baseChangeCocharacter_eq_and_weightSpace_eq`). -/
theorem exists_baseChangeCocharacter_eq_iff
    (l : K ⊗[k] coordinateHopfAlgebra k n →ₐc[K] LaurentPolynomial K) :
    (∃ μ : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k, μ.baseChangeCocharacter K = l) ↔
      ∃ W : ℤ → Submodule k (Fin n → k), DirectSum.IsInternal W ∧ ∀ m,
        letI := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
        (W m).baseChange K = DiagonalizableGroup.weightSpace (K ⊗[k] (Fin n → k))
          (((AddMonoidAlgebra.toMultiplicativeBialgEquiv K K ℤ).toBialgHom.comp l).toCoalgHom)
          (Multiplicative.ofAdd m) := by
  let _ := Comodule.baseChange (R := k) (H := coordinateHopfAlgebra k n) (M := Fin n → k) K
  constructor
  · rintro ⟨μ, rfl⟩
    refine ⟨fun m ↦ DiagonalizableGroup.weightSpace (Fin n → k)
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp μ).toCoalgHom)
      (Multiplicative.ofAdd m), ?_, fun m ↦
        (BialgHom.weightSpace_baseChangeCocharacter K (Fin n → k) μ m).symm⟩
    refine DirectSum.IsInternal.comp_equiv (A := DiagonalizableGroup.weightSpace (Fin n → k)
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp μ).toCoalgHom) ?_
        Multiplicative.ofAdd
    -- The weight decomposition is stated with classical decidable equality on the characters.
    convert DiagonalizableGroup.isInternal_weightSpace (Fin n → k) _
  · rintro ⟨W, hW, hWl⟩
    exact (exists_baseChangeCocharacter_eq_and_weightSpace_eq l hW hWl).imp fun _ ↦ And.left

end TauCeti.GeneralLinear
