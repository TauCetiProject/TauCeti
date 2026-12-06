/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.ProdRing
public import TauCeti.LinearAlgebra.Determinant.SMul

/-!
# The determinant of a scalar action over a product of rings

Let `V₁` be an `E₁`-module and `V₂` an `E₂`-module, both with a commuting action of a semiring `k`.
The product ring `E₁ × E₂` acts on `V₁ × V₂` componentwise (`TauCeti.prodModule`), commuting with
the diagonal action of `k`. If `V₁` and `V₂` are free of the same finite rank `n`, then `V₁ × V₂` is
free over `E₁ × E₂` (`TauCeti.free_prodModule`, with basis `Module.Basis.prodModule`), and the
determinant of the scalar action is computed componentwise:

`det_{E₁ × E₂}(a | V₁ × V₂) = (det_{E₁}(a | V₁), det_{E₂}(a | V₂))`

(`TauCeti.smulDet_prodModule`). If the ranks differ, `V₁ × V₂` is not free over `E₁ × E₂` and its
determinant is the junk value `1`; the equal-rank hypothesis excludes this.

## Main results

* `TauCeti.det_prodModule`: the determinant of an `(E₁ × E₂)`-linear map acting componentwise.
* `TauCeti.smulDet_prodModule`: the determinant of the scalar action is computed componentwise.
-/

public section

attribute [local instance] TauCeti.prodModule TauCeti.smulCommClass_prodModule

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
