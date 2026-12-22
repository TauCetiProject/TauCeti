/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic

/-!
# Base change of the representation scheme

Let `G` be an affine group scheme over `k` with coordinate Hopf algebra `A`, let `Γ` be a group with
a finite generating family `s`, and let `K` be a commutative `k`-algebra. The representation scheme
commutes with the extension of scalars from `k` to `K`: `Hom(Γ, G)_K = Hom(Γ, G_K)`. On coordinate
rings this is the isomorphism `baseChangeEquiv` between `K ⊗[k] RepresentationAlgebra k A s` and
`RepresentationAlgebra K (K ⊗[k] A) s`. It carries `1 ⊗ u(γ)(a)` to `u'(γ)(1 ⊗ a)`, where `u` and
`u'` are the universal homomorphisms, and it is the only homomorphism of `K`-algebras that does.
-/

public section

open HopfAlgebra PiTensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

namespace RepresentationScheme

variable {k A : Type*} (K : Type*) [CommRing k] [CommRing A] [_root_.HopfAlgebra k A] [CommRing K]
  [Algebra k K] {Γ S : Type*} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤)

/-- Two homomorphisms of `K`-algebras out of the base change of the representing algebra are equal
when they agree on the values of the universal homomorphism. -/
private theorem baseChange_algHom_ext {R : Type*} [CommRing R] [Algebra K R]
    {f g : K ⊗[k] RepresentationAlgebra k A s →ₐ[K] R}
    (h : ∀ γ a, f (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      g (1 ⊗ₜ (universalHom k A hs γ).ofConv a)) : f = g := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  apply (AlgHom.liftEquiv k K _ R).symm.injective
  exact algHom_ext_universalHom hs fun γ a ↦ by simpa using h γ a

/-- Two homomorphisms of `K`-algebras out of the representing algebra of the base change of `G` are
equal when they agree on the values of the universal homomorphism at functions defined over `k`. -/
private theorem algHom_ext_one_tmul {R : Type*} [CommRing R] [Algebra K R]
    {f g : RepresentationAlgebra K (K ⊗[k] A) s →ₐ[K] R}
    (h : ∀ γ a, f ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      g ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a))) : f = g := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  refine algHom_ext_universalHom hs fun γ x ↦ ?_
  have hγ : f.comp (universalHom K (K ⊗[k] A) hs γ).ofConv =
      g.comp (universalHom K (K ⊗[k] A) hs γ).ofConv :=
    Algebra.TensorProduct.ext' fun c a ↦ by
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
      exact congrArg (c • ·) (h γ a)
  exact AlgHom.congr_fun hγ x

private noncomputable def baseChangeHom :
    K ⊗[k] RepresentationAlgebra k A s →ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s :=
  letI : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) :=
    Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  AlgHom.liftEquiv k K _ _ <| ofHom s <|
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A)
      (R := RepresentationAlgebra K (K ⊗[k] A) s)).symm.toMonoidHom.comp
        (universalHom K (K ⊗[k] A) hs)

private theorem baseChangeHom_one_tmul (γ : Γ) (a : A) :
    baseChangeHom K hs (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a) := by
  let : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  rw [baseChangeHom, AlgHom.liftEquiv_tmul, one_smul, ofHom_universalHom]
  exact AlgHom.baseChangePointsMulEquiv_symm_apply _ a

private noncomputable def baseChangeInv :
    RepresentationAlgebra K (K ⊗[k] A) s →ₐ[K] K ⊗[k] RepresentationAlgebra k A s :=
  ofHom s <| (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A)
      (R := K ⊗[k] RepresentationAlgebra k A s)).toMonoidHom.comp
    ((AlgHom.mapValue Algebra.TensorProduct.includeRight).comp (universalHom k A hs))

private theorem baseChangeInv_universalHom (γ : Γ) (a : A) :
    baseChangeInv K hs ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      1 ⊗ₜ (universalHom k A hs γ).ofConv a := by
  rw [baseChangeInv, ofHom_universalHom]
  refine (AlgHom.baseChangePointsMulEquiv_apply_tmul (k := k) (K := K) _ 1 a).trans ?_
  simp

/-- **The representation scheme commutes with base change**: `Hom(Γ, G)_K = Hom(Γ, G_K)`. -/
noncomputable def baseChangeEquiv :
    K ⊗[k] RepresentationAlgebra k A s ≃ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s :=
  AlgEquiv.ofAlgHom (baseChangeHom K hs) (baseChangeInv K hs)
    (algHom_ext_one_tmul K hs fun γ a ↦ by
      rw [AlgHom.comp_apply, baseChangeInv_universalHom, baseChangeHom_one_tmul, AlgHom.id_apply])
    (baseChange_algHom_ext K hs fun γ a ↦ by
      rw [AlgHom.comp_apply, baseChangeHom_one_tmul, baseChangeInv_universalHom, AlgHom.id_apply])

/-- The base change isomorphism on the values of the universal homomorphism. -/
@[simp]
theorem baseChangeEquiv_one_tmul (γ : Γ) (a : A) :
    baseChangeEquiv K hs (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a) :=
  baseChangeHom_one_tmul K hs γ a

/-- The inverse of the base change isomorphism on the values of the universal homomorphism. -/
@[simp]
theorem baseChangeEquiv_symm_universalHom (γ : Γ) (a : A) :
    (baseChangeEquiv K hs).symm ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      1 ⊗ₜ (universalHom k A hs γ).ofConv a :=
  baseChangeInv_universalHom K hs γ a

/-- The base change isomorphism is the only homomorphism of `K`-algebras compatible with the
universal homomorphisms. -/
theorem eq_baseChangeEquiv
    {f : K ⊗[k] RepresentationAlgebra k A s →ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s}
    (hf : ∀ γ a, f (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) :
    f = (baseChangeEquiv K hs).toAlgHom :=
  baseChange_algHom_ext K hs fun γ a ↦ (hf γ a).trans (baseChangeEquiv_one_tmul K hs γ a).symm

end RepresentationScheme

end TauCeti
