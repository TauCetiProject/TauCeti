/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
public import TauCeti.Algebra.AlgebraicGroup.RepresentationAlgebra.Basic

/-!
# Base change of the representation algebra

Extending scalars of the representation algebra gives the representation algebra with
the base-changed affine group as target. The comparison is characterized by transport of
representations along `TauCeti.AlgHom.baseChangePointsMulEquiv` on every test algebra.
-/

public noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti.RepresentationAlgebra

variable {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [HopfAlgebra R A] {ι : Type*} [Finite ι] {rels : Set (FreeGroup ι)}

local notation "X" => S ⊗[R] RepresentationAlgebra R A rels
local notation "Y" => RepresentationAlgebra S (S ⊗[R] A) rels

/-- The two candidate coordinate algebras have the same points over every test algebra. -/
private def baseChangeHomEquiv (B : Type*) [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] : (X →ₐ[S] B) ≃ (Y →ₐ[S] B) :=
  (AlgHom.liftEquiv R S (RepresentationAlgebra R A rels) B).symm.trans <|
    pointsEquiv.trans <|
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := A)
        (R := B)).monoidHomCongrRightEquiv.trans pointsEquiv.symm

private theorem specialize_baseChangeHomEquiv {B : Type*} [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] (f : X →ₐ[S] B) :
    specialize (baseChangeHomEquiv B f) =
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := A) (R := B)).toMonoidHom.comp
        (specialize ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight)) := by
  simp only [baseChangeHomEquiv, Equiv.trans_apply, pointsEquiv_apply,
    pointsEquiv_symm_apply, specialize_lift, MulEquiv.monoidHomCongrRightEquiv_apply]
  congr 2

private theorem baseChangeHomEquiv_natural {B C : Type*} [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] [CommRing C] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
    (f : X →ₐ[S] B) (g : B →ₐ[S] C) :
    baseChangeHomEquiv C (g.comp f) = g.comp (baseChangeHomEquiv B f) := by
  apply specialize_injective
  rw [specialize_baseChangeHomEquiv, specialize_comp, specialize_baseChangeHomEquiv]
  have h : ((g.comp f).restrictScalars R).comp Algebra.TensorProduct.includeRight =
      (g.restrictScalars R).comp
        ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight) := (rfl)
  rw [h, specialize_comp]
  apply MonoidHom.ext
  intro γ
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact (AlgHom.mapValue_baseChangePointsMulEquiv g _).symm

variable (S)

/-- The canonical comparison between scalar extension of the representation algebra and
the algebra representing homomorphisms to the base-changed affine group. -/
def baseChangeAlgEquiv : X ≃ₐ[S] Y := by
  let f := (baseChangeHomEquiv Y).symm (AlgHom.id S Y)
  let g := baseChangeHomEquiv X (AlgHom.id S X)
  have h : baseChangeHomEquiv Y f = AlgHom.id S Y := (baseChangeHomEquiv Y).apply_symm_apply _
  have hf : f.comp g = AlgHom.id S Y := by
    have hnat := baseChangeHomEquiv_natural (R := R) (S := S) (A := A) (rels := rels)
      (B := X) (C := Y) (AlgHom.id S X) f
    rw [AlgHom.comp_id, h] at hnat
    exact hnat.symm
  have hg : g.comp f = AlgHom.id S X := by
    apply (baseChangeHomEquiv X).injective
    rw [baseChangeHomEquiv_natural, h, AlgHom.comp_id]
  exact AlgEquiv.ofAlgHom f g hf hg

/-- On points the base change comparison extends each point in the image of the representation
along the base change of the coordinate Hopf algebra. -/
theorem specialize_baseChangeAlgEquiv {B : Type*} [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] (f : Y →ₐ[S] B) :
    specialize f =
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := A) (R := B)).toMonoidHom.comp
        (specialize (((f.comp (baseChangeAlgEquiv S).toAlgHom).restrictScalars R).comp
          Algebra.TensorProduct.includeRight)) := by
  let e : X ≃ₐ[S] Y := baseChangeAlgEquiv S
  have h : baseChangeHomEquiv B (f.comp e.toAlgHom) = f := by
    rw [baseChangeHomEquiv_natural]
    have h' : baseChangeHomEquiv Y e.toAlgHom = AlgHom.id S Y :=
      (baseChangeHomEquiv Y).apply_symm_apply _
    rw [h', AlgHom.comp_id]
  rw [← specialize_baseChangeHomEquiv, h]

end TauCeti.RepresentationAlgebra
