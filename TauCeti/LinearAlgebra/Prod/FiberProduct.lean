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

Over a surjection `α : X → T` with kernel `U`, the fibre product of `α` with any `β : Y → T` is an
extension of `Y` by `U`: the pairs `(f u, 0)` form the kernel of its projection to `Y`, which is
onto because every `β η` lifts along `α`.

## Main definitions

* `LinearMap.fiberProductEquivKerCompProdMap`: the fibre product `ker A ×_T S` of the source map
  and `δ` is the kernel of `A ∘ (id × δ)`.
* `LinearMap.fiberProductInlOfComp`: for `f : U → X` with `α ∘ f = 0`, the map `u ↦ (f u, 0)`
  into the fibre product of `α` and `β`.

## Main results

* `LinearMap.surjective_comp_prodMap_of_surjective_coprod`: if `A` is onto and the source map is
  transverse to `δ`, then `A ∘ (id × δ)` is onto.
* `LinearMap.finrank_ker_comp_prodMap`: under transversality the kernel of `A ∘ (id × δ)` has
  dimension `dim (ker A) + dim S - dim T`.
* `LinearMap.exact_fiberProductInlOfComp`,
  `LinearMap.surjective_snd_comp_subtype_ker_coprod_neg`: over a surjection `α` with kernel `U`,
  the fibre product `X ×_T Y` of `α` and any `β` sits in the short exact sequence
  `0 → U → X ×_T Y → Y → 0`; `LinearMap.surjective_coprod_neg_of_surjective_left`: a surjection
  is transverse to every map.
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

/-! ### The fibre product over a surjection -/

section Surjection

variable {K U X Y T : Type*} [Ring K] [AddCommGroup U] [Module K U] [AddCommGroup X]
  [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T]
  {f : U →ₗ[K] X} {α : X →ₗ[K] T}

/-- For `f : U → X` with `α ∘ f = 0`, the map `u ↦ (f u, 0)` from `U` into the fibre product
`{(ξ, η) | α ξ = β η}` of `α` and `β`. -/
def fiberProductInlOfComp (β : Y →ₗ[K] T) (h : α ∘ₗ f = 0) : U →ₗ[K] ker (α.coprod (-β)) :=
  (inl K X Y ∘ₗ f).codRestrict _ fun u ↦ by
    simpa using LinearMap.congr_fun h u

@[simp]
theorem coe_fiberProductInlOfComp_apply (β : Y →ₗ[K] T) (h : α ∘ₗ f = 0) (u : U) :
    (fiberProductInlOfComp β h u : X × Y) = (f u, 0) :=
  (rfl)

theorem fiberProductInlOfComp_injective (β : Y →ₗ[K] T) (h : α ∘ₗ f = 0)
    (hf : Function.Injective f) : Function.Injective (fiberProductInlOfComp β h) :=
  fun _ _ huv ↦ hf (congrArg (fun z : ker (α.coprod (-β)) ↦ (z : X × Y).1) huv)

/-- If `0 → U → X → T` is exact, so is `0 → U → X ×_T Y → Y`, with the second map the projection
of the fibre product to `Y`. -/
theorem exact_fiberProductInlOfComp (β : Y →ₗ[K] T) (hfα : Function.Exact f α) :
    Function.Exact (fiberProductInlOfComp β hfα.linearMap_comp_eq_zero)
      (snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype) := by
  intro z
  constructor
  · intro hz
    have hz₂ : (z : X × Y).2 = 0 := hz
    have hz₁ : α (z : X × Y).1 = 0 := by
      have := mem_ker.1 z.property
      rw [coprod_apply, hz₂, map_zero, add_zero] at this
      exact this
    obtain ⟨u, hu⟩ := (hfα _).1 hz₁
    exact ⟨u, Subtype.ext (Prod.ext hu hz₂.symm)⟩
  · rintro ⟨u, rfl⟩
    rfl

/-- If `α` is onto, the projection of the fibre product of `α` and `β` to `Y` is onto. -/
theorem surjective_snd_comp_subtype_ker_coprod_neg (β : Y →ₗ[K] T) (hα : Function.Surjective α) :
    Function.Surjective (snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype) := by
  intro y
  obtain ⟨x, hx⟩ := hα (β y)
  exact ⟨⟨(x, y), by simp [hx]⟩, rfl⟩

/-- If `α` is onto, it is transverse to every `β`. -/
theorem surjective_coprod_neg_of_surjective_left (β : Y →ₗ[K] T) (hα : Function.Surjective α) :
    Function.Surjective (α.coprod (-β)) := by
  intro t
  obtain ⟨x, rfl⟩ := hα t
  exact ⟨(x, 0), by simp⟩

end Surjection

end LinearMap
