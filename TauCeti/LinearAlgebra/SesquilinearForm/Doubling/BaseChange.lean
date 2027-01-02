/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Scalar extension of the doubling embeddings

In the unitary doubling construction of Eischen, Harris, Li and Skinner
(*p-adic L-functions for unitary groups*, §4.1.1), two copies of a space carry opposite forms.
The canonical distributivity map `TensorProduct.prodRight` identifies the scalar extension of
this doubled space with the double of the extended space. It intertwines the block actions of
both the product of isometry groups and the equal-multiplier fibre product of similitude groups.
The common multiplier extends along the ground-ring map independently of the action.
-/

public noncomputable section

open TensorProduct

namespace LinearMap

variable {K L V : Type*} [CommRing K] [CommRing L] [Algebra K L]

section

variable [AddCommMonoid V] [Module K V] {σ : K →+* K} {τ : L →+* L}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (h : ∀ k, τ (algebraMap K L k) = algebraMap K L (σ k))

/-- Extend both isometries, identifying the extended opposite form with the opposite form
on the extended space. -/
def doubledIsometryBaseChange :
    B.isometryGroup × (-B).isometryGroup →*
      (B.baseChangeSesq L τ h).isometryGroup × (-(B.baseChangeSesq L τ h)).isometryGroup :=
  (B.isometryGroupBaseChangeSesq h).prodMap
    ((MulEquiv.subgroupCongr (congrArg isometryGroup (baseChangeSesq_neg h B))).toMonoidHom.comp
      ((-B).isometryGroupBaseChangeSesq h))

@[simp]
theorem doubledIsometryBaseChange_apply (p : B.isometryGroup × (-B).isometryGroup) :
    B.doubledIsometryBaseChange h p =
      (B.isometryGroupBaseChangeSesq h p.1,
        MulEquiv.subgroupCongr (congrArg isometryGroup (baseChangeSesq_neg h B))
          ((-B).isometryGroupBaseChangeSesq h p.2)) := (rfl)

end

variable [AddCommGroup V] [Module K V] {σ : K →+* K} {τ : L →+* L}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (h : ∀ k, τ (algebraMap K L k) = algebraMap K L (σ k))

/-- Tensor distributivity is an isometry between the two orders of doubling and extending. -/
theorem doubled_baseChangeSesq_prodRight (u v : L ⊗[K] (V × V)) :
    (B.baseChangeSesq L τ h).doubled (prodRight K L L V V u) (prodRight K L L V V v) =
      B.doubled.baseChangeSesq L τ h u v := by
  let e := (prodRight K L L V V).toLinearMap
  have he : (((B.baseChangeSesq L τ h).doubled.comp e).compl₂ e) =
      B.doubled.baseChangeSesq L τ h := by
    apply ext_one_tmul₂
    intros
    simp [e]
  exact congr_fun₂ he u v

/-- The isometry embedding intertwines scalar extension on the two factors and on the double. -/
theorem prodRight_isometryGroupBaseChangeSesq_doubledIsometryHom
    (p : B.isometryGroup × (-B).isometryGroup) (u : L ⊗[K] (V × V)) :
    prodRight K L L V V ((B.doubled.isometryGroupBaseChangeSesq h
      (B.doubledIsometryHom p)).val u) =
      ((B.baseChangeSesq L τ h).doubledIsometryHom (B.doubledIsometryBaseChange h p)).val
        (prodRight K L L V V u) := by
  have hp : (B.doubledIsometryHom p).val = p.1.val.prodCongr p.2.val :=
    LinearEquiv.ext (B.doubledIsometryHom_apply p)
  rw [coe_isometryGroupBaseChangeSesq, hp, LinearEquiv.baseChange_prodCongr]
  simp [Prod.map]

variable {S : Type*} (T : Type*) [CommSemiring S] [CommSemiring T] [Algebra S K]
  [Algebra S T] [Algebra S L] [Algebra T L] [IsScalarTower S K L] [IsScalarTower S T L]

/-- Scalar extension on the equal-multiplier fibre product. -/
def doubledSimilitudeDomainBaseChange :
    B.doubledSimilitudeDomain S →* (B.baseChangeSesq L τ h).doubledSimilitudeDomain T :=
  let f := (B.similitudeGroupBaseChangeSesq (S := S) h T).prodMap
    ((MulEquiv.subgroupCongr (congrArg (fun C ↦ similitudeGroup C T)
      (baseChangeSesq_neg h B))).toMonoidHom.comp
        ((-B).similitudeGroupBaseChangeSesq (S := S) h T))
  (f.comp (B.doubledSimilitudeDomain S).subtype).codRestrict _ fun p ↦ by
    have hc := B.similitudeMultiplier_eq_of_doubledSimilitudeDomain S p
    simp only [similitudeMultiplier_apply] at hc
    simp [f, hc]

@[simp]
theorem coe_doubledSimilitudeDomainBaseChange (p : B.doubledSimilitudeDomain S) :
    (B.doubledSimilitudeDomainBaseChange h T p).val =
      (B.similitudeGroupBaseChangeSesq h T p.val.1,
        MulEquiv.subgroupCongr (congrArg (fun C ↦ similitudeGroup C T) (baseChangeSesq_neg h B))
          ((-B).similitudeGroupBaseChangeSesq h T p.val.2)) := (rfl)

/-- Extending a doubled similitude acts blockwise under tensor distributivity. -/
theorem prodRight_similitudeGroupBaseChangeSesq_doubledSimilitudeHom
    (p : B.doubledSimilitudeDomain S) (u : L ⊗[K] (V × V)) :
    prodRight K L L V V ((B.doubled.similitudeGroupBaseChangeSesq h T
      (B.doubledSimilitudeHom S p)).val.1 u) =
      ((B.baseChangeSesq L τ h).doubledSimilitudeHom T
        (B.doubledSimilitudeDomainBaseChange h T p)).val.1 (prodRight K L L V V u) := by
  simp [LinearEquiv.baseChange_prodCongr, LinearEquiv.prodCongr_apply, Prod.map]

end LinearMap
