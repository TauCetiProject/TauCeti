/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Module.GradedModule.BaseChange

/-!
# The internal grading by the weights of a cocharacter

The weight spaces of a cocharacter `l` with coordinate map `H →ₐc[R] LaurentPolynomial R` form an
internal grading of every `H`-comodule `V` (`BialgHom.weightGrading`). This makes the general
results on `TauCeti.InternalGrading` available for weights. Its homogeneous components are the
projections `BialgHom.cocharacterWeightProj` (`BialgHom.coe_decompose_weightGrading`), also after
extension of scalars (`BialgHom.coe_decompose_baseChange_weightGrading`). Homomorphisms of comodules
have degree zero (`BialgHom.isHomogeneous_weightGrading`).

Linear maps out of `A ⊗[R] V` that agree on the scalar extension of every weight space are equal
(`BialgHom.linearMap_ext_of_baseChange_cocharacterWeightSpace`).
-/

public section

open TauCeti
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)

/-- The grading of a comodule by the weight spaces of a cocharacter. -/
noncomputable def weightGrading (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V] :
    InternalGrading R V ℤ :=
  ⟨l.cocharacterWeightSpace V, l.isInternal_cocharacterWeightSpace V⟩

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The piece of degree `a` is the weight space of weight `a`. -/
@[simp]
theorem weightGrading_piece (a : ℤ) :
    (l.weightGrading V).piece a = l.cocharacterWeightSpace V a :=
  (rfl)

/-- The homogeneous component of degree `a` is the component of weight `a`. -/
@[simp]
theorem coe_decompose_weightGrading (v : V) (a : ℤ) :
    (DirectSum.decompose (l.weightGrading V).piece v a : V) = l.cocharacterWeightProj V a v := by
  have h := (l.weightGrading V).map_eq_map_decompose
    (l.cocharacterWeightProj V a).toAddMonoidHom (i := a)
    (fun j x hx hj ↦ l.cocharacterWeightProj_of_mem_of_ne hj.symm
      (by simpa only [weightGrading_piece] using hx)) v
  exact (h.trans (l.cocharacterWeightProj_of_mem (by
    simpa only [weightGrading_piece] using
      (DirectSum.decompose (l.weightGrading V).piece v a).property))).symm

/-- The homogeneous component of degree `a` in `A ⊗[R] V` is the scalar extension of the projection
to weight `a`. -/
@[simp]
theorem coe_decompose_baseChange_weightGrading {A : Type*} [CommSemiring A] [Algebra R A]
    (x : A ⊗[R] V) (a : ℤ) :
    (DirectSum.decompose ((l.weightGrading V).baseChange A).piece x a : A ⊗[R] V) =
      (l.cocharacterWeightProj V a).baseChange A x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hx, hy]
  | tmul b v =>
    rw [InternalGrading.coe_decompose_baseChange_tmul, coe_decompose_weightGrading,
      LinearMap.baseChange_tmul]

/-- A homomorphism of comodules has degree zero for the gradings by weights. -/
theorem isHomogeneous_weightGrading {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R H W]
    (f : Comodule.Hom R H V W) :
    LinearMap.IsHomogeneous f.toLinearMap (l.weightGrading V).piece (l.weightGrading W).piece 0 :=
  LinearMap.isHomogeneous_def.mpr fun a v hv ↦ by
    rw [weightGrading_piece] at hv
    rw [add_zero, weightGrading_piece, Comodule.Hom.coe_toLinearMap]
    exact l.map_mem_cocharacterWeightSpace f hv

/-- Linear maps out of `A ⊗[R] V` are equal if they agree on the scalar extension of every weight
space. -/
theorem linearMap_ext_of_baseChange_cocharacterWeightSpace {A N : Type*} [CommSemiring A]
    [Algebra R A] [AddCommMonoid N] [Module A N] {f g : A ⊗[R] V →ₗ[A] N}
    (h : ∀ a, ∀ x ∈ (l.cocharacterWeightSpace V a).baseChange A, f x = g x) : f = g :=
  ((l.weightGrading V).baseChange A).linearMap_ext fun a x hx ↦
    h a x (by rwa [InternalGrading.baseChange_piece, weightGrading_piece] at hx)

end BialgHom
