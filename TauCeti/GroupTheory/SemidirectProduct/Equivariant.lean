/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Equivariant semidirect products with a linear action

An equivariant homomorphism from a group to the linear automorphisms of a module
induces an action on its multiplicative copy via `MulDistribMulActionHom.toMulAut`.
Equivariance makes the diagonal action on the semidirect product multiplicative.
`MulDistribMulActionHom.semidirectProductAction` bundles this action by automorphisms.
-/

public section

open Multiplicative (ofAdd toAdd)
open scoped LinearEquiv SemidirectProduct

variable {G L V M : Type*} [Group G] [Semiring L] [MulAction G L]

namespace MulDistribMulActionHom

section

variable [AddCommMonoid V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

variable [Monoid M] [MulDistribMulAction G M]

/-- The action of `M` on the multiplicative copy of `V` through a `G`-equivariant homomorphism
`φ : M → GL(V)`. -/
def toMulAut (φ : M →*[G] (V ≃ₗ[L] V)) : M →* MulAut (Multiplicative V) :=
  (MulDistribMulAction.toMulAut (V ≃ₗ[L] V) (Multiplicative V)).comp φ.toMonoidHom

/-- The element `x` of `M` sends `v` to `φ x v`. -/
@[simp]
theorem toMulAut_apply (φ : M →*[G] (V ≃ₗ[L] V)) (x : M) (v : Multiplicative V) :
    φ.toMulAut x v = ofAdd (φ x v.toAdd) :=
  (rfl)

end

variable [Group M] [MulDistribMulAction G M] [AddCommGroup V] [Module L V]
  [DistribMulAction G V] [SMulDistribClass G L V]

/-- The diagonal action by automorphisms on the semidirect product. -/
def semidirectProductAction (φ : M →*[G] (V ≃ₗ[L] V)) :
    G →* MulAut (Multiplicative V ⋊[φ.toMulAut] M) :=
  SemidirectProduct.congrHom φ.toMulAut
    (MulDistribMulAction.toMulAut G (Multiplicative V)) (MulDistribMulAction.toMulAut G M)
    fun g x v ↦ by
      apply toAdd.injective
      simp only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        toMulAut_apply, Multiplicative.toAdd_smul, toAdd_ofAdd]
      rw [map_smulₛₗ φ g x, MonoidHom.id_apply, LinearEquiv.conj_smul_apply, inv_smul_smul]

/-- The group `G` acts on `V ⋊ M` through its actions on `V` and on `M`. -/
instance (φ : M →*[G] (V ≃ₗ[L] V)) :
    MulDistribMulAction G (Multiplicative V ⋊[φ.toMulAut] M) :=
  MulDistribMulAction.compHom _ φ.semidirectProductAction

variable (φ : M →*[G] (V ≃ₗ[L] V))

/-- The bundled diagonal action evaluates to scalar multiplication on the semidirect product. -/
@[simp]
theorem semidirectProductAction_apply (g : G) (x : Multiplicative V ⋊[φ.toMulAut] M) :
    φ.semidirectProductAction g x = g • x :=
  (rfl)

/-- The coordinate in `V` of `g • x`. -/
@[simp]
theorem smul_left (g : G) (x : Multiplicative V ⋊[φ.toMulAut] M) : (g • x).left = g • x.left := by
  rw [← semidirectProductAction_apply φ g x]
  simp only [semidirectProductAction, SemidirectProduct.congrHom_apply,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]

/-- The coordinate in `M` of `g • x`. -/
@[simp]
theorem smul_right (g : G) (x : Multiplicative V ⋊[φ.toMulAut] M) :
    (g • x).right = g • x.right := by
  rw [← semidirectProductAction_apply φ g x]
  simp only [semidirectProductAction, SemidirectProduct.congrHom_apply,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]

open SemidirectProduct (inl inr)

/-- The inclusion of the kernel commutes with the diagonal action. -/
@[simp]
theorem smul_inl (g : G) (v : Multiplicative V) :
    g • (inl v : Multiplicative V ⋊[φ.toMulAut] M) = inl (g • v) :=
  SemidirectProduct.ext (smul_left φ g (inl v)) ((smul_right φ g (inl v)).trans (smul_one g))

/-- The canonical section commutes with the diagonal action. -/
@[simp]
theorem smul_inr (g : G) (m : M) :
    g • (inr m : Multiplicative V ⋊[φ.toMulAut] M) = inr (g • m) :=
  SemidirectProduct.ext ((smul_left φ g (inr m)).trans (smul_one g)) (smul_right φ g (inr m))

end MulDistribMulActionHom
