/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Bases over a product of rings

Let `V₁` be an `E₁`-module and `V₂` an `E₂`-module. The product ring `E₁ × E₂` acts on `V₁ × V₂`
componentwise (`TauCeti.prodModule`). If `V₁` and `V₂` have bases `b₁`, `b₂` indexed by the same
finite type `ι`, then `(b₁ i, b₂ i)` is a basis of `V₁ × V₂` over `E₁ × E₂`
(`Module.Basis.prodModule`), so `V₁ × V₂` is free over `E₁ × E₂` when `V₁` and `V₂` are free of the
same finite rank.

## Main definitions

* `TauCeti.prodModule`: the componentwise module structure of `V₁ × V₂` over `E₁ × E₂`.
* `Module.Basis.prodModule b₁ b₂`: the basis `(b₁ i, b₂ i)` of `V₁ × V₂` over `E₁ × E₂`.

## Main results

* `TauCeti.prodModule_smul`: `(c₁, c₂) • (v₁, v₂) = (c₁ • v₁, c₂ • v₂)`.
* `TauCeti.smulCommClass_prodModule`: the componentwise action commutes with commuting actions on
  the factors.
* `Module.Basis.prodModule_apply`, `Module.Basis.prodModule_repr_apply`: the vectors and
  coordinates of `Module.Basis.prodModule b₁ b₂`.
-/

public section

namespace TauCeti

variable {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] {V₁ V₂ : Type*} [AddCommMonoid V₁]
  [AddCommMonoid V₂] [Module E₁ V₁] [Module E₂ V₂]

variable (E₁ E₂ V₁ V₂) in
/-- The product ring `E₁ × E₂` acts on `V₁ × V₂` componentwise: `(c₁, c₂) • (v₁, v₂) =
(c₁ • v₁, c₂ • v₂)`. This is the product module, with `E₁ × E₂` acting on `V₁` and `V₂` through
the projections. -/
@[instance_reducible]
def prodModule : Module (E₁ × E₂) (V₁ × V₂) :=
  letI := Module.compHom V₁ (RingHom.fst E₁ E₂)
  letI := Module.compHom V₂ (RingHom.snd E₁ E₂)
  Prod.instModule

attribute [local instance] prodModule

@[simp]
theorem prodModule_smul (c : E₁ × E₂) (v : V₁ × V₂) : c • v = (c.1 • v.1, c.2 • v.2) :=
  (rfl)

theorem smulCommClass_prodModule {k : Type*} [Semiring k] [Module k V₁] [Module k V₂]
    [SMulCommClass E₁ k V₁] [SMulCommClass E₂ k V₂] : SMulCommClass (E₁ × E₂) k (V₁ × V₂) :=
  ⟨fun c a v ↦ Prod.ext (smul_comm c.1 a v.1) (smul_comm c.2 a v.2)⟩

end TauCeti

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule

namespace Module.Basis

variable {E₁ E₂ : Type*} [Semiring E₁] [Semiring E₂] {V₁ V₂ : Type*} [AddCommMonoid V₁]
  [AddCommMonoid V₂] [Module E₁ V₁] [Module E₂ V₂] {ι : Type*} [Finite ι]

/-- The basis `(b₁ i, b₂ i)` of `V₁ × V₂` over `E₁ × E₂`, for bases `b₁` of `V₁` and `b₂` of `V₂`
with the same finite index type. -/
noncomputable def prodModule (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) :
    Basis ι (E₁ × E₂) (V₁ × V₂) :=
  .ofEquivFun
    { toFun v i := (b₁.equivFun v.1 i, b₂.equivFun v.2 i)
      invFun w := (b₁.equivFun.symm fun i ↦ (w i).1, b₂.equivFun.symm fun i ↦ (w i).2)
      map_add' v w := by ext <;> simp
      map_smul' c v := by ext <;> simp
      left_inv v := by simp only [LinearEquiv.symm_apply_apply]
      right_inv w := by ext <;> simp only [LinearEquiv.apply_symm_apply] }

@[simp]
theorem prodModule_repr_apply (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) (v : V₁ × V₂) (i : ι) :
    (b₁.prodModule b₂).repr v i = (b₁.repr v.1 i, b₂.repr v.2 i) := by
  simp [prodModule]

@[simp]
theorem prodModule_apply (b₁ : Basis ι E₁ V₁) (b₂ : Basis ι E₂ V₂) (i : ι) :
    b₁.prodModule b₂ i = (b₁ i, b₂ i) := by
  classical
  have := Fintype.ofFinite ι
  ext <;> simp [prodModule, Pi.single_apply, apply_ite]

end Module.Basis
