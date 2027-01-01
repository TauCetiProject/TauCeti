/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential

/-!
# Derivatives of cocharacters through a diagonalizable group

Let `π : D(X) → G` be a homomorphism from the diagonalizable group with character group `X` to an
affine group `G` over a commutative ring `R`. A homomorphism `y : X → ℤ` defines the cocharacter
`λ_y` of `G`, the composite of `π` with the cocharacter `𝔾ₘ → D(X)` dual to `y`. This file studies
its derivative at `1`, an element of the Lie algebra of `G` which is additive in `y`. It is the
image under the differential of `π` of the tangent vector of `D(X)` that differentiates each
character `x` to the integer `y x`.

On every representation of `G` the eigenspaces of the derivative of `λ_y` at the integers span. Over
a domain of characteristic zero, if the representation is torsion-free, its eigenspace at `n` is the
space of vectors of weight `n` for `λ_y`. In characteristic `p` the eigenspace at `n` contains the
vectors of all weights congruent to `n` modulo `p`.

## Main definitions

* `BialgHom.cocharacterTangent`: the derivative of `λ_y`, as an additive map of `y`.

## Main results

* `BialgHom.cocharacterTangent_eq_derivationComp`: it is the differential of the cocharacter `λ_y`
  at the unit tangent vector of `𝔾ₘ`.
* `BialgHom.cocharacterTangent_injective`: in characteristic zero, `y` is determined by the
  derivative of `λ_y`, if `D(X)` is a closed subgroup.
* `BialgHom.lie_cocharacterTangent_cocharacterTangent`: these derivatives commute.
* `BialgHom.span_range_cocharacterTangent`: these derivatives span the image of the differential of
  `π`, if `X` is finitely generated and free. `BialgHom.range_tangentVector_eq_span` is the same
  statement in the dual of the cotangent space.
* `BialgHom.iSup_eigenspace_cocharacterTangent`: on a representation, the eigenspaces of the
  derivative of `λ_y` at the integers span.
* `BialgHom.cocharacterWeightSpace_eq_eigenspace_cocharacterTangent`: over a domain of
  characteristic zero, these eigenspaces are the weight spaces of `λ_y`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §8.17.
-/

public section

open Module TauCeti

namespace BialgHom

variable {R H X : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))

/-- The derivative at `1` of the cocharacter of `G` attached to a homomorphism `π : D(X) → G` and an
additive map `y : X → ℤ`, as an additive map of `y`. -/
noncomputable def cocharacterTangent :
    Dual ℤ X →+ Derivation R H (Bialgebra.CounitAlgebra R H R) :=
  ((Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap ∘ₗ
    tangentVector π).toAddMonoidHom.comp
      (LinearMap.compRight ℤ (Algebra.linearMap ℤ R)).toAddMonoidHom

/-- The derivative of the cocharacter attached to `y` is the image under the differential of
`π : D(X) → G` of the tangent vector of `D(X)` which differentiates the character `x` to `y x`. -/
theorem cocharacterTangent_apply (y : Dual ℤ X) :
    cocharacterTangent π y =
      Derivation.cotangentLinearEquiv (B := R) (tangentVector π (Algebra.linearMap ℤ R ∘ₗ y)) :=
  (rfl)

/-- `cocharacterTangent π y` is the differential of the cocharacter attached to `y`, at the unit
tangent vector of `𝔾ₘ`. -/
theorem cocharacterTangent_eq_derivationComp (y : Dual ℤ X) :
    cocharacterTangent π y =
      derivationComp (B := R) (π.cocharacter (AddMonoidHom.toMultiplicative y.toAddMonoidHom))
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1) := by
  rw [cocharacterTangent_apply, cotangentLinearEquiv_tangentVector, ← cocharacter_id_comp,
    derivationComp_comp, LinearMap.comp_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [DiagonalizableGroup.tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply,
    coe_toAlgHom, cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T, zsmul_one,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, Function.comp_apply, toAdd_ofAdd,
    toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, Algebra.linearMap_apply,
    eq_intCast]

/-- In characteristic zero, a cocharacter through a closed subgroup `D(X)` is determined by its
derivative. -/
theorem cocharacterTangent_injective [CharZero R] (hπ : Function.Surjective π) :
    Function.Injective (cocharacterTangent π) := fun y y' h ↦ by
  rw [cocharacterTangent_apply, cocharacterTangent_apply, EmbeddingLike.apply_eq_iff_eq] at h
  exact LinearMap.ext fun x ↦ Int.cast_injective (α := R)
    (LinearMap.congr_fun (tangentVector_injective π hπ h) x)

/-- The derivatives of cocharacters through `D(X)` commute, since `D(X)` is commutative. -/
@[simp]
theorem lie_cocharacterTangent_cocharacterTangent (y y' : Dual ℤ X) :
    ⁅cocharacterTangent π y, cocharacterTangent π y'⁆ = 0 := by
  rw [cocharacterTangent_apply, cocharacterTangent_apply, ← Derivation.cotangentLinearEquiv_bracket,
    lie_tangentVector_tangentVector, map_zero]

/-- The image of the differential of `π : D(X) → G`, in the dual of the cotangent space, is spanned
by the derivatives of the cocharacters, if `X` is a finitely generated free group. This holds in
every characteristic. -/
theorem range_tangentVector_eq_span [Module.Free ℤ X] [Module.Finite ℤ X] :
    LinearMap.range (tangentVector π) = Submodule.span R
      (Set.range fun y : Dual ℤ X ↦ tangentVector π (Algebra.linearMap ℤ R ∘ₗ y)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩))
  rintro _ ⟨c, rfl⟩
  let b := Free.chooseBasis ℤ X
  have hc : c = ∑ i, c (b i) • (Algebra.linearMap ℤ R ∘ₗ b.coord i) := b.ext fun j ↦ by
    simp [Finsupp.single_apply, apply_ite]
  rw [hc, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord i, rfl⟩)

/-- The derivatives of the cocharacters through `D(X)` span the image of the differential of
`π : D(X) → G`, if `X` is a finitely generated free group. This holds in every characteristic. -/
theorem span_range_cocharacterTangent [Module.Free ℤ X] [Module.Finite ℤ X] :
    Submodule.span R (Set.range (cocharacterTangent π)) =
      LinearMap.range (derivationComp (B := R) π) := by
  have h := congrArg (Submodule.map (Derivation.cotangentLinearEquiv (R := R) (A := H)
    (B := R)).toLinearMap) (range_tangentVector_eq_span π)
  rw [Submodule.map_span, ← Set.range_comp] at h
  refine (congrArg (fun f ↦ Submodule.span R (Set.range f))
    (funext (cocharacterTangent_apply π))).trans (h.symm.trans (Submodule.ext fun d ↦ ?_))
  simp only [Submodule.mem_map, LinearMap.mem_range, exists_exists_eq_and,
    LinearEquiv.coe_toLinearMap, cotangentLinearEquiv_tangentVector]
  rw [← (DiagonalizableGroup.tangentLinearEquiv R X R).symm.surjective.exists
    (p := fun c ↦ derivationComp (B := R) π c = d)]
  exact LinearMap.mem_range.symm

variable (V : Type*) [AddCommGroup V] [Module R V] [Comodule R H V]

/-- Over a domain of characteristic zero, the weight spaces on a torsion-free representation of the
cocharacter attached to `y` are the eigenspaces of its derivative at the integers. -/
theorem cocharacterWeightSpace_eq_eigenspace_cocharacterTangent [IsDomain R] [CharZero R]
    [Module.IsTorsionFree R V] (y : Dual ℤ X) (n : ℤ) :
    (π.cocharacter (AddMonoidHom.toMultiplicative y.toAddMonoidHom)).cocharacterWeightSpace V n =
      (Comodule.differential (R := R) (H := H) (M := V) (cocharacterTangent π y)).eigenspace
        (n : R) := by
  rw [cocharacterWeightSpace_eq_eigenspace, cocharacterTangent_eq_derivationComp]

/-- On every representation, the eigenspaces of the derivative of a cocharacter at the integers
span. -/
theorem iSup_eigenspace_cocharacterTangent (y : Dual ℤ X) :
    ⨆ n : ℤ, (Comodule.differential (R := R) (H := H) (M := V)
      (cocharacterTangent π y)).eigenspace (n : R) = ⊤ := by
  classical
  refine top_le_iff.mp ((DiagonalizableGroup.isInternal_weightSpace V
    π.toCoalgHom).submodule_iSup_eq_top.ge.trans (iSup_le fun x ↦ le_iSup_of_le (y x.toAdd) ?_))
  intro v hv
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [cocharacterTangent_apply, cotangentLinearEquiv_tangentVector, End.mem_eigenspace_iff,
    DiagonalizableGroup.differential_of_mem_weightSpace V π _ hv,
    DiagonalizableGroup.algEquivSelf_tangentLinearEquiv_symm_single]
  simp

end BialgHom
