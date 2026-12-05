/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Exact

/-!
# The fibre product of a kernel with a map as a kernel

Let `A : V × T → W` be a linear map and `δ : S → T` another. The fibre product of the source map
`ker A → T`, the projection to the second factor, and of `δ` consists of the pairs of `ξ ∈ ker A`
and `w ∈ S` with `ξ.2 = δ w`. It is the kernel of `A ∘ (id × δ) : V × S → W`: a vector `(v, w)`
lies in this kernel exactly when `(v, δ w)` lies in `ker A`. When `A` is onto and the source map
is transverse to `δ`, the map `A ∘ (id × δ)` is onto as well.

## Main definitions

* `LinearMap.fiberProductEquivKerCompProdMap`: the fibre product `ker A ×_T S` of the source map
  and `δ` is the kernel of `A ∘ (id × δ)`.

## Main results

* `LinearMap.surjective_comp_prodMap_of_surjective_coprod`: if `A` is onto and the source map is
  transverse to `δ`, then `A ∘ (id × δ)` is onto.
* `LinearMap.finrank_ker_comp_prodMap`: under transversality the kernel of `A ∘ (id × δ)` has
  dimension `dim (ker A) + dim S - dim T`.
-/

public section

namespace LinearMap

section Ring

variable {R V T S W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
  [AddCommGroup S] [Module R S] [AddCommMonoid W] [Module R W]

variable (A : V × T →ₗ[R] W) (δ : S →ₗ[R] T)

/-- A point `(ξ, w)` of the fibre product of the source map `ker A → T` and `δ` has
`ξ.2 = δ w`. -/
theorem snd_coe_fst_eq_apply_snd (x : ker ((snd R V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    (x.val.1 : V × T).2 = δ x.val.2 := by
  simpa [-map_coe_ker, add_neg_eq_zero] using mem_ker.1 x.property

/-- The fibre product `ker A ×_T S` of the source map `ker A → T`, the projection to the second
factor, and of `δ : S → T` is the kernel of `A ∘ (id × δ) : V × S → W`. A pair of `ξ ∈ ker A`
and `w ∈ S` with `ξ.2 = δ w` corresponds to `(ξ.1, w)`, and `(v, w)` to the pair of `(v, δ w)` and
`w`. -/
def fiberProductEquivKerCompProdMap :
    ker ((snd R V T ∘ₗ (ker A).subtype).coprod (-δ)) ≃ₗ[R]
      ker (A ∘ₗ (LinearMap.id : V →ₗ[R] V).prodMap δ) where
  toFun x := ⟨(x.val.1.val.1, x.val.2), by
    rw [mem_ker, comp_apply, prodMap_apply, id_apply, ← snd_coe_fst_eq_apply_snd A δ x]
    exact mem_ker.1 x.val.1.property⟩
  invFun z := ⟨(⟨(z.val.1, δ z.val.2), mem_ker.2 (mem_ker.1 z.property)⟩, z.val.2), by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext rfl (snd_coe_fst_eq_apply_snd A δ x).symm)) rfl)
  right_inv _ := rfl

/-- The point of `V × S` corresponding to `(ξ, w)` is `(ξ.1, w)`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_apply
    (x : ker ((snd R V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    (fiberProductEquivKerCompProdMap A δ x : V × S) = ((x.val.1 : V × T).1, x.val.2) :=
  (rfl)

/-- The `ker A`-component of the pair corresponding to `(v, w)` is `(v, δ w)`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_symm_apply_fst
    (z : ker (A ∘ₗ (LinearMap.id : V →ₗ[R] V).prodMap δ)) :
    (((fiberProductEquivKerCompProdMap A δ).symm z : ker A × S).1 : V × T) =
      ((z : V × S).1, δ (z : V × S).2) :=
  (rfl)

/-- The `S`-component of the pair corresponding to `(v, w)` is `w`. -/
@[simp]
theorem fiberProductEquivKerCompProdMap_symm_apply_snd
    (z : ker (A ∘ₗ (LinearMap.id : V →ₗ[R] V).prodMap δ)) :
    ((fiberProductEquivKerCompProdMap A δ).symm z : ker A × S).2 = (z : V × S).2 :=
  (rfl)

variable {A δ}

/-- If `A : V × T → W` is onto and the source map `ker A → T` is transverse to `δ : S → T`,
then `A ∘ (id × δ) : V × S → W` is onto. -/
theorem surjective_comp_prodMap_of_surjective_coprod (hA : Function.Surjective A)
    (h : Function.Surjective ((snd R V T ∘ₗ (ker A).subtype).coprod (-δ))) :
    Function.Surjective (A ∘ₗ (LinearMap.id : V →ₗ[R] V).prodMap δ) := by
  intro y
  obtain ⟨⟨v, t⟩, rfl⟩ := hA y
  -- Correct `(v, t)` by a vector `ξ` of `ker A` whose second component differs from `t` by a
  -- vector `-δ w` of the image of `δ`.
  obtain ⟨⟨ξ, w⟩, hξ⟩ := h t
  refine ⟨(v - (ξ : V × T).1, -w), ?_⟩
  have h₂ : δ (-w) = t - (ξ : V × T).2 := by
    rw [← hξ]
    simp
  have hpair : ((v - (ξ : V × T).1, δ (-w)) : V × T) + ξ = (v, t) :=
    Prod.ext (by simp) (by simp [h₂])
  rw [comp_apply, prodMap_apply, id_apply, ← hpair, map_add, mem_ker.1 ξ.property, add_zero]

end Ring

section DivisionRing

open Module

variable {K V T S W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup T]
  [Module K T] [AddCommGroup S] [Module K S] [AddCommMonoid W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K T] [FiniteDimensional K S]
  {A : V × T →ₗ[K] W} {δ : S →ₗ[K] T}

/-- If the source map `ker A → T` is transverse to `δ : S → T`, the kernel of
`A ∘ (id × δ) : V × S → W` has dimension `q` whenever `q + dim T = dim (ker A) + dim S`. -/
theorem finrank_ker_comp_prodMap
    (h : Function.Surjective ((snd K V T ∘ₗ (ker A).subtype).coprod (-δ))) {q : ℕ}
    (hq : q + finrank K T = finrank K (ker A) + finrank K S) :
    finrank K (ker (A ∘ₗ (LinearMap.id : V →ₗ[K] V).prodMap δ)) = q := by
  rw [← (fiberProductEquivKerCompProdMap A δ).finrank_eq]
  have := finrank_ker_coprod_neg_add h
  omega

end DivisionRing

end LinearMap
