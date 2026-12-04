/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul

/-!
# The determinant of a scalar action over a product of rings

Let `V₁` be an `E₁`-module and `V₂` an `E₂`-module, both with a commuting action of a semiring `k`.
The product ring `E₁ × E₂` acts on `V₁ × V₂` componentwise (`TauCeti.prodModule`), commuting with
the diagonal action of `k`. If `V₁` and `V₂` are free of the same finite rank `n`, then `V₁ × V₂` is
free of rank `n` over `E₁ × E₂` (`Module.Basis.prodModule`), and the determinant of the scalar
action is computed componentwise:

`det_{E₁ × E₂}(a | V₁ × V₂) = (det_{E₁}(a | V₁), det_{E₂}(a | V₂))`

(`TauCeti.smulDet_prodModule`). If the ranks differ, `V₁ × V₂` is not free over `E₁ × E₂` and its
determinant is the junk value `1`; the equal-rank hypothesis excludes this.

## Main definitions

* `TauCeti.prodModule`: the componentwise module structure of `V₁ × V₂` over `E₁ × E₂`.
* `Module.Basis.prodModule b₁ b₂`: the basis `(b₁ i, b₂ i)` of `V₁ × V₂` over `E₁ × E₂`.

## Main results

* `TauCeti.det_prodModule`: the determinant of an `(E₁ × E₂)`-linear map acting componentwise.
* `TauCeti.smulDet_prodModule`: the determinant of the scalar action is computed componentwise.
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

namespace TauCeti

variable {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂] {V₁ V₂ : Type*} [AddCommGroup V₁]
  [AddCommGroup V₂] [Module E₁ V₁] [Module E₂ V₂]

/-- **The determinant over a product of rings.** If `V₁` and `V₂` are free of the same finite rank,
an `(E₁ × E₂)`-linear map `f` of `V₁ × V₂` with components `f₁`, `f₂` (`f v = (f₁ v.1, f₂ v.2)`) has
determinant `(det f₁, det f₂)`. -/
theorem det_prodModule [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
    [Module.Free E₂ V₂] [Module.Finite E₂ V₂] (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (f : V₁ × V₂ →ₗ[E₁ × E₂] V₁ × V₂) (f₁ : V₁ →ₗ[E₁] V₁) (f₂ : V₂ →ₗ[E₂] V₂)
    (hf : ∀ v, f v = (f₁ v.1, f₂ v.2)) :
    LinearMap.det f = (LinearMap.det f₁, LinearMap.det f₂) := by
  classical
  let b₁ := Module.finBasisOfFinrankEq E₁ V₁ rfl
  let b₂ := Module.finBasisOfFinrankEq E₂ V₂ h.symm
  let b := b₁.prodModule b₂
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂]
  refine Prod.ext ((RingHom.map_det (RingHom.fst E₁ E₂) _).trans ?_)
    ((RingHom.map_det (RingHom.snd E₁ E₂) _).trans ?_) <;>
  · congr 1
    ext i j
    simp [b, LinearMap.toMatrix_apply, hf]

variable {k : Type*} [Semiring k] [Module k V₁] [Module k V₂] [SMulCommClass E₁ k V₁]
  [SMulCommClass E₂ k V₂]

/-- **The determinant of the scalar action over a product of rings.** If `V₁` and `V₂` are free of
the same finite rank over nontrivial `E₁` and `E₂`, then for `a ∈ k`,
`det_{E₁ × E₂}(a | V₁ × V₂) = (det_{E₁}(a | V₁), det_{E₂}(a | V₂))`. -/
theorem smulDet_prodModule [Nontrivial E₁] [Nontrivial E₂] [Module.Free E₁ V₁] [Module.Finite E₁ V₁]
    [Module.Free E₂ V₂] [Module.Finite E₂ V₂] (h : Module.finrank E₁ V₁ = Module.finrank E₂ V₂)
    (a : k) :
    smulDet (E₁ × E₂) k (V₁ × V₂) a = (smulDet E₁ k V₁ a, smulDet E₂ k V₂ a) := by
  have : SMulCommClass k E₁ V₁ := .symm E₁ k V₁
  have : SMulCommClass k E₂ V₂ := .symm E₂ k V₂
  have : SMulCommClass k (E₁ × E₂) (V₁ × V₂) := .symm (E₁ × E₂) k (V₁ × V₂)
  rw [smulDet_apply, smulDet_apply, smulDet_apply]
  exact det_prodModule h _ _ _ fun v ↦ by simp [Prod.smul_def]

end TauCeti
