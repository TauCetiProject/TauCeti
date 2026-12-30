/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# The exact sequence of two submodules, their intersection and their sum

Two submodules `U` and `W` of a module `V` sit in the exact sequence

`0 → U ⊓ W → U × W → V → V ⧸ (U ⊔ W) → 0`,

whose maps are the diagonal `x ↦ (x, x)` (`Submodule.infToProd`), the difference
`(u, w) ↦ u - w` (`Submodule.prodSub`) and the quotient map. When `U ⊔ W = V` the sequence is short
exact. The difference map follows the convention `(ξ, η) ↦ α ξ - β η` of the transverse fibre
products of `Orientation.fiberProduct`.

For a semisimple module, a linear map on the ambient space selects the
second summand of each element of the sum.

## Main definitions

* `Submodule.infToProd`, `Submodule.prodSub`: the first two maps of the sequence.

## Main results

* `Submodule.exists_linearMap_mem_and_sub_mem` gives the linear choice of second summand.
* `Submodule.infToProd_injective`: the diagonal is injective.
* `Submodule.exact_infToProd_prodSub`, `Submodule.exact_prodSub_mkQ`: exactness of the sequence.
* `Submodule.range_prodSub`: the range of the difference map is `U ⊔ W`.
* `Submodule.prodSub_surjective_of_sup_eq_top`: the difference map is onto when `U ⊔ W = V`.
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

/-- In a semisimple module, there is a linear map `p` on the ambient module with values
in `W` such that `x - p x ∈ V` for every `x ∈ V ⊔ W`. The submodules need not be disjoint. -/
theorem Submodule.exists_linearMap_mem_and_sub_mem {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [IsSemisimpleModule R E] (V W : Submodule R E) :
    ∃ p : E →ₗ[R] E, (∀ x, p x ∈ W) ∧ ∀ x ∈ V ⊔ W, x - p x ∈ V := by
  obtain ⟨q, hq⟩ := (V.prodSub W).exists_comp_comp_eq_self
  refine ⟨-(W.subtype.comp ((LinearMap.snd R V W).comp q)), ?_, ?_⟩
  · intro x
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      Submodule.subtype_apply, Submodule.neg_mem_iff]
    exact (q x).2.property
  intro x hx
  rw [← V.range_prodSub W] at hx
  obtain ⟨z, rfl⟩ := hx
  have he := LinearMap.congr_fun hq z
  simp only [LinearMap.comp_apply] at he
  rw [V.prodSub_apply W (q _)] at he
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    Submodule.subtype_apply, sub_neg_eq_add]
  rw [← eq_add_of_sub_eq he]
  exact (q _).1.property
