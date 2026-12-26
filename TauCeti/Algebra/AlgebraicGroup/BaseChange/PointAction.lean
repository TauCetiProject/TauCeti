/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Group.End

/-!
# Scalar automorphisms on points of a form after base change

A choice of isomorphism from the base change of the coordinate bialgebra
to a model over the larger ring gives a scalar action on the points of
that model. On functions coming from the smaller ring the action is just
application of the scalar automorphism to the value. Replacing the model
transports the action through the isomorphism on points.

For an algebraic closure this gives the Galois action on the points of
a chosen geometric model. This is the action used to transport the
Borel pair in the definition of the L-group [Buzzard–Gee, §2.1].
-/

public section

noncomputable section

open scoped TensorProduct

namespace BialgEquiv

variable {k K A B : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra K B]
  (e : K ⊗[k] A ≃ₐc[K] B)

section

variable (R : Type*) [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

/-- Restrict the points of the given model to the original coordinate algebra. -/
def restrictPointsMulEquiv : WithConv (B →ₐ[K] R) ≃* WithConv (A →ₐ[k] R) :=
  (e.mapDomainMulEquiv (A := R)).trans
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm

variable {R}

@[simp] theorem restrictPointsMulEquiv_apply (x : WithConv (B →ₐ[K] R)) (a : A) :
    (e.restrictPointsMulEquiv R x).ofConv a = x.ofConv (e (1 ⊗ₜ[k] a)) := by
  rw [restrictPointsMulEquiv, MulEquiv.trans_apply,
    TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply,
    mapDomainMulEquiv_apply, BialgHom.mapDomain_apply_apply, BialgEquiv.coe_toBialgHom]

/-- The inverse equivalence extends a point by scalar linearity. -/
@[simp] theorem restrictPointsMulEquiv_symm_apply_tmul (y : WithConv (A →ₐ[k] R))
    (r : K) (a : A) :
    ((e.restrictPointsMulEquiv R).symm y).ofConv (e (r ⊗ₜ[k] a)) = r • y.ofConv a := by
  have hr : r ⊗ₜ[k] a = r • ((1 : K) ⊗ₜ[k] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul, ← restrictPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

end

/-- Evaluation on the elements defined over the base determines a point. -/
theorem point_ext {R : Type*} [CommSemiring R] [Algebra K R] {x y : WithConv (B →ₐ[K] R)}
    (h : ∀ a : A, x.ofConv (e (1 ⊗ₜ[k] a)) = y.ofConv (e (1 ⊗ₜ[k] a))) : x = y := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  let : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq' rfl
  apply (e.restrictPointsMulEquiv R).injective
  ext a
  simpa only [restrictPointsMulEquiv_apply] using h a

variable (R : Type*) [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

/-- The action on the model transported from the scalar action on the original points. -/
def scalarActionOnPoints : (R ≃ₐ[k] R) →* MulAut (WithConv (B →ₐ[K] R)) where
  toFun σ := (e.restrictPointsMulEquiv R).mulAutCongr.symm (AlgEquiv.mapValueMulEquiv σ)
  map_one' := by
    rw [← map_one (e.restrictPointsMulEquiv R).mulAutCongr.symm]
    congr 1
    ext x a
    simp [AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply]
  map_mul' σ τ := by
    rw [← map_mul]
    congr 1
    ext x a
    simp [AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply]

variable {R}

/-- Restricting to the original algebra intertwines the transported action with
postcomposition on values. -/
@[simp] theorem restrictPointsMulEquiv_scalarActionOnPoints (σ : R ≃ₐ[k] R)
    (x : WithConv (B →ₐ[K] R)) :
    e.restrictPointsMulEquiv R (e.scalarActionOnPoints R σ x) =
      AlgEquiv.mapValueMulEquiv σ (e.restrictPointsMulEquiv R x) := by
  rw [scalarActionOnPoints, MonoidHom.coe_mk, OneHom.coe_mk,
    MulEquiv.mulAutCongr_symm_apply_apply, MulEquiv.apply_symm_apply]

/-- The action is determined by applying the scalar automorphism to each value on the
original algebra. -/
theorem scalarActionOnPoints_apply_one_tmul (σ : R ≃ₐ[k] R)
    (x : WithConv (B →ₐ[K] R)) (a : A) :
    (e.scalarActionOnPoints R σ x).ofConv (e (1 ⊗ₜ[k] a)) = σ (x.ofConv (e (1 ⊗ₜ[k] a))) := by
  rw [← restrictPointsMulEquiv_apply, restrictPointsMulEquiv_scalarActionOnPoints,
    AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, restrictPointsMulEquiv_apply]

/-- Changing the value algebra commutes with the transported actions whenever the
algebra map intertwines the two scalar automorphisms. -/
theorem scalarActionOnPoints_mapValue {S : Type*} [CommSemiring S] [Algebra K S]
    [Algebra k S] [IsScalarTower k K S] (f : R →ₐ[K] S)
    (σ : R ≃ₐ[k] R) (τ : S ≃ₐ[k] S) (hf : Function.Semiconj f σ τ)
    (x : WithConv (B →ₐ[K] R)) :
    e.scalarActionOnPoints S τ (AlgHom.mapValue f x) =
      AlgHom.mapValue f (e.scalarActionOnPoints R σ x) := by
  apply e.point_ext
  intro a
  simp only [scalarActionOnPoints_apply_one_tmul, AlgHom.mapValue_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply]
  exact (hf _).symm

/-- The action on values fixes the coefficient of a pure tensor in the source. -/
@[simp] theorem scalarActionOnPoints_apply_tmul (σ : R ≃ₐ[k] R)
    (x : WithConv (B →ₐ[K] R)) (r : K) (a : A) :
    (e.scalarActionOnPoints R σ x).ofConv (e (r ⊗ₜ[k] a)) =
      r • σ (x.ofConv (e (1 ⊗ₜ[k] a))) := by
  have hr : r ⊗ₜ[k] a = r • ((1 : K) ⊗ₜ[k] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul, scalarActionOnPoints_apply_one_tmul]

/-- On a tensor product the formula applies directly to the embedded algebra. -/
theorem scalarActionOnPoints_refl_apply_one_tmul (σ : R ≃ₐ[k] R)
    (x : WithConv (K ⊗[k] A →ₐ[K] R)) (a : A) :
    ((BialgEquiv.refl K (K ⊗[k] A)).scalarActionOnPoints R σ x).ofConv (1 ⊗ₜ[k] a) =
      σ (x.ofConv (1 ⊗ₜ[k] a)) := by
  simpa only [BialgEquiv.refl_apply] using
    (BialgEquiv.refl K (K ⊗[k] A)).scalarActionOnPoints_apply_one_tmul σ x a

/-- Evaluation on pure tensors in the scalar extension itself. -/
@[simp] theorem scalarActionOnPoints_refl_apply_tmul (σ : R ≃ₐ[k] R)
    (x : WithConv (K ⊗[k] A →ₐ[K] R)) (r : K) (a : A) :
    ((BialgEquiv.refl K (K ⊗[k] A)).scalarActionOnPoints R σ x).ofConv (r ⊗ₜ[k] a) =
      r • σ (x.ofConv (1 ⊗ₜ[k] a)) := by
  simpa only [BialgEquiv.refl_apply] using
    (BialgEquiv.refl K (K ⊗[k] A)).scalarActionOnPoints_apply_tmul σ x r a

/-- Changing the identification of the model conjugates the action on its points. -/
theorem mapDomainMulEquiv_scalarActionOnPoints {C : Type*} [Semiring C] [Bialgebra K C]
    (f : B ≃ₐc[K] C) (σ : R ≃ₐ[k] R) (x : WithConv (C →ₐ[K] R)) :
    f.mapDomainMulEquiv ((e.trans f).scalarActionOnPoints R σ x) =
      e.scalarActionOnPoints R σ (f.mapDomainMulEquiv x) := by
  apply e.point_ext
  intro a
  rw [scalarActionOnPoints_apply_one_tmul, mapDomainMulEquiv_apply, mapDomainMulEquiv_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  simpa only [BialgEquiv.coe_toBialgHom, BialgEquiv.trans_apply] using
    (e.trans f).scalarActionOnPoints_apply_one_tmul σ x a

end BialgEquiv
