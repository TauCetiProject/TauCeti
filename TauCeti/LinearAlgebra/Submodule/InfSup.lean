/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearPMap

/-!
# The exact sequence of two submodules, their intersection and their sum

Two submodules `U` and `W` of a module `V` sit in the exact sequence

`0 → U ⊓ W → U × W → V → V ⧸ (U ⊔ W) → 0`,

whose maps are the diagonal `x ↦ (x, x)` (`Submodule.infToProd`), the difference
`(u, w) ↦ u - w` (`Submodule.prodSub`) and the quotient map. When `U ⊔ W = V` the sequence is short
exact. The difference map follows the convention `(ξ, η) ↦ α ξ - β η` of the transverse fibre
products of `Orientation.fiberProduct`.

## Main definitions

* `Submodule.infToProd`, `Submodule.prodSub`: the first two maps of the sequence.

## Main results

* `Submodule.infToProd_injective`: the diagonal is injective.
* `Submodule.exact_infToProd_prodSub`, `Submodule.exact_prodSub_mkQ`: exactness of the sequence.
* `Submodule.range_prodSub`: the range of the difference map is `U ⊔ W`.
* `Submodule.prodSub_surjective_of_sup_eq_top`: the difference map is onto when `U ⊔ W = V`.
* `LinearMap.exists_sup_apply_eq_and_apply_eq_zero`: a linear map on `U` that vanishes on `U ⊓ W`
  extends to `U ⊔ W` by zero on `W`.
-/

public section

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (U W : Submodule R V)

/-- The diagonal embedding `x ↦ (x, x)` of the intersection `U ⊓ W` into `U × W`. -/
def infToProd : ↥(U ⊓ W) →ₗ[R] ↥U × ↥W :=
  (inclusion inf_le_left).prod (inclusion inf_le_right)

@[simp]
theorem infToProd_apply (x : ↥(U ⊓ W)) :
    infToProd U W x = (inclusion inf_le_left x, inclusion inf_le_right x) :=
  (rfl)

/-- The difference map `(u, w) ↦ u - w` from `U × W` to the ambient space. -/
def prodSub : ↥U × ↥W →ₗ[R] V :=
  U.subtype.coprod (-W.subtype)

@[simp]
theorem prodSub_apply (x : ↥U × ↥W) : prodSub U W x = (x.1 : V) - x.2 := by
  simp [prodSub, sub_eq_add_neg]

theorem infToProd_injective : Function.Injective (infToProd U W) := fun _ _ h ↦
  Subtype.ext (congrArg (fun z : ↥U × ↥W ↦ (z.1 : V)) h)

/-- The kernel of the difference map is the diagonal copy of `U ⊓ W`. -/
theorem exact_infToProd_prodSub : Function.Exact (infToProd U W) (prodSub U W) := by
  rintro ⟨u, w⟩
  simp only [prodSub_apply, sub_eq_zero, Set.mem_range, infToProd_apply]
  constructor
  · intro h
    exact ⟨⟨u, u.property, h ▸ w.property⟩,
      Prod.ext (Subtype.ext (coe_inclusion _ _)) (Subtype.ext ((coe_inclusion _ _).trans h))⟩
  · rintro ⟨x, hx⟩
    simp only [Prod.ext_iff, Subtype.ext_iff, coe_inclusion] at hx
    rw [← hx.1, ← hx.2]

/-- The range of the difference map is `U ⊔ W`. -/
theorem range_prodSub : LinearMap.range (prodSub U W) = U ⊔ W := by
  rw [prodSub, LinearMap.range_coprod, range_subtype, LinearMap.range_neg, range_subtype]

/-- The cokernel of the difference map is the quotient by `U ⊔ W`. -/
theorem exact_prodSub_mkQ : Function.Exact (prodSub U W) (U ⊔ W).mkQ :=
  LinearMap.exact_iff.2 (by rw [ker_mkQ, range_prodSub])

/-- The difference map is onto when `U` and `W` span the whole space. -/
theorem prodSub_surjective_of_sup_eq_top (h : U ⊔ W = ⊤) : Function.Surjective (prodSub U W) :=
  LinearMap.range_eq_top.1 ((range_prodSub U W).trans h)

end Submodule

/-- A linear map on `U` that vanishes on `U ⊓ W` extends to a linear map on `U ⊔ W` that is zero on
`W`. -/
theorem LinearMap.exists_sup_apply_eq_and_apply_eq_zero {R S V N : Type*} [Ring R] [Ring S]
    {σ : R →+* S} [AddCommGroup V] [Module R V] [AddCommGroup N] [Module S N] {U W : Submodule R V}
    (g : U →ₛₗ[σ] N) (hg : ∀ x : U, (x : V) ∈ W → g x = 0) :
    ∃ φ : ↥(U ⊔ W) →ₛₗ[σ] N, (∀ x (hx : x ∈ U), φ ⟨x, Submodule.mem_sup_left hx⟩ = g ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ W), φ ⟨x, Submodule.mem_sup_right hx⟩ = 0 := by
  let f₁ : V →ₛₗ.[σ] N := ⟨U, g⟩
  let f₂ : V →ₛₗ.[σ] N := ⟨W, 0⟩
  have hf (x : f₁.domain) (y : f₂.domain) (hxy : (x : V) = y) : f₁ x = f₂ y :=
    (hg x (hxy ▸ y.property)).trans (LinearMap.zero_apply _).symm
  refine ⟨(f₁.sup f₂ hf).toFun, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (LinearPMap.sup_apply hf ⟨x, hx⟩ 0 _ (add_zero x)).trans (by simp [f₁, f₂])
  · exact (LinearPMap.sup_apply hf 0 ⟨x, hx⟩ _ (zero_add x)).trans (by simp [f₁, f₂])
