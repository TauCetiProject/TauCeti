/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.AlgEquiv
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

variable (R) in
@[simp] theorem restrictPointsMulEquiv_refl :
    (BialgEquiv.refl K (K ⊗[k] A)).restrictPointsMulEquiv R =
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm := by
  ext x a
  rw [restrictPointsMulEquiv_apply, BialgEquiv.refl_apply,
    TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- The inverse equivalence extends a point by scalar linearity. -/
@[simp] theorem restrictPointsMulEquiv_symm_apply_tmul (y : WithConv (A →ₐ[k] R))
    (r : K) (a : A) :
    ((e.restrictPointsMulEquiv R).symm y).ofConv (e (r ⊗ₜ[k] a)) = r • y.ofConv a := by
  rw [TensorProduct.tmul_eq_smul_one_tmul r a, map_smul, map_smul,
    ← restrictPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

end

/-- Evaluation on the elements defined over the base determines a point. -/
theorem point_ext {R : Type*} [Semiring R] [Algebra K R] {x y : WithConv (B →ₐ[K] R)}
    (h : ∀ a : A, x.ofConv (e (1 ⊗ₜ[k] a)) = y.ofConv (e (1 ⊗ₜ[k] a))) : x = y :=
  WithConv.ofConv_injective (e.toAlgEquiv.algHom_ext h)

variable (R : Type*) [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R]

/-- The action on the model transported from the scalar action on the original points. -/
def scalarActionOnPoints : (R ≃ₐ[k] R) →* MulAut (WithConv (B →ₐ[K] R)) :=
  MonoidHom.mk' (fun σ ↦
    (e.restrictPointsMulEquiv R).mulAutCongr.symm (AlgEquiv.mapValueMulEquiv σ)) fun σ τ ↦ by
    rw [← map_mul]
    congr 1
    ext x a
    simp

variable {R}

/-- Restricting to the original algebra intertwines the transported action with
postcomposition on values. -/
@[simp] theorem restrictPointsMulEquiv_scalarActionOnPoints (σ : R ≃ₐ[k] R)
    (x : WithConv (B →ₐ[K] R)) :
    e.restrictPointsMulEquiv R (e.scalarActionOnPoints R σ x) =
      AlgEquiv.mapValueMulEquiv σ (e.restrictPointsMulEquiv R x) := by
  rw [scalarActionOnPoints, MonoidHom.mk'_apply,
    MulEquiv.mulAutCongr_symm_apply_apply, MulEquiv.apply_symm_apply]

/-- The action is determined by applying the scalar automorphism to each value on the
original algebra. -/
theorem scalarActionOnPoints_apply_one_tmul (σ : R ≃ₐ[k] R)
    (x : WithConv (B →ₐ[K] R)) (a : A) :
    (e.scalarActionOnPoints R σ x).ofConv (e (1 ⊗ₜ[k] a)) = σ (x.ofConv (e (1 ⊗ₜ[k] a))) := by
  rw [← restrictPointsMulEquiv_apply, restrictPointsMulEquiv_scalarActionOnPoints]
  simp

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
  rw [TensorProduct.tmul_eq_smul_one_tmul r a, map_smul, map_smul,
    scalarActionOnPoints_apply_one_tmul]

/-- Semilinear evaluation of a transported point when the action on the value
algebra restricts to the given action on the scalar extension. -/
theorem scalarActionOnPoints_apply_smul_of_commutes (σ : K ≃ₐ[k] K) (τ : R ≃ₐ[k] R)
    (h : ∀ r, τ (algebraMap K R r) = algebraMap K R (σ r))
    (x : WithConv (B →ₐ[K] R)) (a : K ⊗[k] A) :
    (e.scalarActionOnPoints R τ x).ofConv (e (σ • a)) = τ (x.ofConv (e a)) := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TauCeti.ScalarAut.smul_add_tensor, map_add, ha, hb]
  | tmul r a =>
    rw [TauCeti.ScalarAut.smul_tmul, scalarActionOnPoints_apply_tmul,
      TensorProduct.tmul_eq_smul_one_tmul r a, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def, map_mul, h]

/-- Acting on a point with values in the extension and on a function of the scalar
extension by the same automorphism acts on the value by that automorphism. -/
@[simp↓]
theorem scalarActionOnPoints_apply_smul (σ : K ≃ₐ[k] K)
    (x : WithConv (B →ₐ[K] K)) (a : K ⊗[k] A) :
    (e.scalarActionOnPoints K σ x).ofConv (e (σ • a)) = σ (x.ofConv (e a)) := by
  exact e.scalarActionOnPoints_apply_smul_of_commutes σ σ (fun _ ↦ rfl) x a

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
