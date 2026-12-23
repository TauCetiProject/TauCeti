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
def restrictPointEquiv : WithConv (B →ₐ[K] R) ≃* WithConv (A →ₐ[k] R) :=
  (e.mapDomainMulEquiv (A := R)).trans
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm

variable {R}

@[simp] theorem restrictPointEquiv_apply (x : WithConv (B →ₐ[K] R)) (a : A) :
    (e.restrictPointEquiv R x).ofConv a = x.ofConv (e (1 ⊗ₜ[k] a)) := by
  rw [restrictPointEquiv, MulEquiv.trans_apply, TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply,
    mapDomainMulEquiv_apply, BialgHom.mapDomain_apply_apply]
  rfl

/-- Evaluation on the elements defined over the base determines a point. -/
theorem point_ext {x y : WithConv (B →ₐ[K] R)}
    (h : ∀ a : A, x.ofConv (e (1 ⊗ₜ[k] a)) = y.ofConv (e (1 ⊗ₜ[k] a))) : x = y := by
  apply (e.restrictPointEquiv R).injective
  ext a
  simpa only [restrictPointEquiv_apply] using h a

end

/-- The action on the model transported from the scalar action on the original points. -/
def scalarActionOnPoints : (K ≃ₐ[k] K) →* MulAut (WithConv (B →ₐ[K] K)) where
  toFun σ := (e.restrictPointEquiv K).mulAutCongr.symm (AlgEquiv.mapValueMulEquiv σ)
  map_one' := by
    rw [← map_one (e.restrictPointEquiv K).mulAutCongr.symm]
    congr 1
    ext x a
    simp [AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply]
  map_mul' σ τ := by
    rw [← map_mul]
    congr 1
    ext x a
    simp [AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply]

/-- The action is determined by applying the scalar automorphism to each value on the
original algebra. -/
@[simp] theorem scalarActionOnPoints_apply (σ : K ≃ₐ[k] K)
    (x : WithConv (B →ₐ[K] K)) (a : A) :
    (e.scalarActionOnPoints σ x).ofConv (e (1 ⊗ₜ[k] a)) = σ (x.ofConv (e (1 ⊗ₜ[k] a))) := by
  rw [← restrictPointEquiv_apply, scalarActionOnPoints, MonoidHom.coe_mk,
    OneHom.coe_mk, MulEquiv.mulAutCongr_symm_apply_apply, MulEquiv.apply_symm_apply,
    AlgEquiv.mapValueMulEquiv_apply, AlgHom.mapValue_apply]
  exact congrArg σ (e.restrictPointEquiv_apply x a)

/-- Changing the identification of the model conjugates the action on its points. -/
theorem mapDomain_scalarActionOnPoints {C : Type*} [Semiring C] [Bialgebra K C]
    (f : B ≃ₐc[K] C) (σ : K ≃ₐ[k] K) (x : WithConv (C →ₐ[K] K)) :
    f.mapDomainMulEquiv ((e.trans f).scalarActionOnPoints σ x) =
      e.scalarActionOnPoints σ (f.mapDomainMulEquiv x) := by
  apply e.point_ext
  intro a
  rw [scalarActionOnPoints_apply, mapDomainMulEquiv_apply, mapDomainMulEquiv_apply,
    BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  exact (e.trans f).scalarActionOnPoints_apply σ x a

end BialgEquiv
