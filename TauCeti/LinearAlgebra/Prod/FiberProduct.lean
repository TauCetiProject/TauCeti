/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Prod

/-!
# Fibre products of linear maps

For linear maps `α : X → T` and `β : Y → T`, the fibre product `X ×_T Y` is realized as the
kernel `ker (α.coprod (-β)) = {(ξ, η) | α ξ = β η}`, and transversality of `α` and `β` is the
surjectivity of `α.coprod (-β)`. This file develops the symmetry, associativity, subspace
inclusions, and transversality preservation of linear fibre products, as well as the identification
of the fibre product `ker A ×_T S` of the source map `ker A → T` with a linear map `δ : S → T` as
the kernel of `A ∘ (id × δ) : V × S → W`.

Over a surjection `α : X → T` with kernel `U`, the fibre product of `α` with any `β : Y → T` is an
extension of `Y` by `U`: the pairs `(f u, 0)` form the kernel of its projection to `Y`, which is
onto because every `β η` lifts along `α`.

## Main definitions

* `LinearMap.fiberProductAssoc`: the reassociation `(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)` of iterated
  fibre products of linear maps, with its components `LinearMap.fiberProductAssoc_apply_fst`,
  `LinearMap.fiberProductAssoc_apply_snd` and those of its inverse
  `LinearMap.fiberProductAssoc_symm_apply_fst`, `LinearMap.fiberProductAssoc_symm_apply_snd`.
* `LinearMap.fiberProductInclusionLeft`, `LinearMap.fiberProductInclusionRight`: for a subspace
  of one factor, the inclusion of the smaller fibre product in the fibre product of `α` and `β`.
* `LinearMap.fiberProductEquivKerCompProdMap`: the fibre product `ker A ×_T S` of the source map
  and `δ` is the kernel of `A ∘ (id × δ)`.
* `LinearMap.fiberProductInlOfComp`: for `f : U → X` with `α ∘ f = 0`, the map `u ↦ (f u, 0)`
  into the fibre product of `α` and `β`.

## Main results

* `LinearMap.coprod_neg_comp_prodComm`, `LinearMap.map_prodComm_ker_coprod_neg`,
  `LinearMap.surjective_coprod_neg_comm`: the exchange of factors negates `(ξ, η) ↦ α ξ - β η`,
  identifies the fibre product `{(ξ, η) | α ξ = β η}` of `α` and `β` with that of `β` and `α`,
  and transversality is symmetric.
* `LinearMap.surjective_coprod_neg_assoc_outer` and
  `LinearMap.surjective_coprod_neg_assoc_symm_outer`: transversality of one bracketing of an
  iterated fibre product gives transversality of the outer fibre product of the other.
* `LinearMap.surjective_coprod_neg_of_comp_right`: transversality passes from `α` and `β ∘ h` to
  `α` and `β`.
* `LinearMap.surjective_comp_prodMap_of_surjective_coprod`: if `A` is onto and the source map is
  transverse to `δ`, then `A ∘ (id × δ)` is onto.
* `LinearMap.finrank_ker_comp_prodMap`: under transversality the kernel of `A ∘ (id × δ)` has
  dimension `dim (ker A) + dim S - dim T`.
* `LinearMap.finrank_ker_comp_subtype_coprod_neg_add_one`,
  `LinearMap.finrank_ker_coprod_neg_comp_subtype_add_one`: for a hyperplane of one factor, the
  smaller fibre product is a hyperplane of the fibre product.
* `LinearMap.exact_fiberProductInlOfComp`,
  `LinearMap.surjective_snd_comp_subtype_ker_coprod_neg`: over a surjection `α` with kernel `U`,
  the fibre product `X ×_T Y` of `α` and any `β` sits in the short exact sequence
  `0 → U → X ×_T Y → Y → 0`.
-/

public section

namespace LinearMap

section Symmetry

variable {R X Y T : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
  [Module R Y] [AddCommGroup T] [Module R T] (α : X →ₗ[R] T) (β : Y →ₗ[R] T)

/-- Precomposing `(η, ξ) ↦ β η - α ξ` with the exchange of factors gives the negative of
`(ξ, η) ↦ α ξ - β η`. -/
theorem coprod_neg_comp_prodComm :
    β.coprod (-α) ∘ₗ (LinearEquiv.prodComm R X Y).toLinearMap = -α.coprod (-β) := by
  rw [coprod_comp_prodComm]
  ext <;> simp

/-- The exchange of factors carries the fibre product `{(ξ, η) | α ξ = β η}` of `α` and `β`
onto that of `β` and `α`. -/
theorem map_prodComm_ker_coprod_neg :
    (ker (α.coprod (-β))).map (LinearEquiv.prodComm R X Y : X × Y →ₗ[R] Y × X) =
      ker (β.coprod (-α)) := by
  rw [Submodule.map_equiv_eq_comap_symm, ← ker_comp, LinearEquiv.symm_prodComm,
    coprod_neg_comp_prodComm]
  ext
  simp only [mem_ker, LinearMap.neg_apply, neg_eq_zero]

/-- Transversality of `α` and `β`, the surjectivity of `(ξ, η) ↦ α ξ - β η`, is symmetric. -/
theorem surjective_coprod_neg_comm (h : Function.Surjective (α.coprod (-β))) :
    Function.Surjective (β.coprod (-α)) := by
  intro z
  obtain ⟨w, hw⟩ := h (-z)
  refine ⟨LinearEquiv.prodComm R X Y w, ?_⟩
  have hw' := LinearMap.congr_fun (coprod_neg_comp_prodComm α β) w
  simp only [coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearMap.neg_apply] at hw'
  rw [hw', hw, neg_neg]

end Symmetry

section Assoc

variable {R X Y Z T S : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
  [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommGroup T] [Module R T] [AddCommGroup S]
  [Module R S] (α : X →ₗ[R] T) (β : Y →ₗ[R] T) (γ : Y →ₗ[R] S) (δ : Z →ₗ[R] S)

/-- The reassociation `(X ×_T Y) ×_S Z ≃ X ×_T (Y ×_S Z)` of iterated fibre products, for
`α : X → T`, `β : Y → T`, `γ : Y → S` and `δ : Z → S`: both sides consist of the triples
`(ξ, η, ζ)` with `α ξ = β η` and `γ η = δ ζ`, and the equivalence regroups them. On the left the
second fibre product is taken along `γ` restricted to `X ×_T Y`, and on the right the first is
taken along `β` restricted to `Y ×_S Z`. -/
def fiberProductAssoc :
    ker ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)) ≃ₗ[R]
      ker (α.coprod (-(β ∘ₗ fst R Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))) where
  -- Without `map_coe_ker`, `simp` unfolds each membership hypothesis instead of reducing it to
  -- `True` through the membership of an inner component.
  toFun r := ⟨(r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2),
      by simpa [-map_coe_ker] using mem_ker.1 r.property⟩),
    by simpa [-map_coe_ker] using mem_ker.1 r.val.1.property⟩
  invFun r := ⟨(⟨(r.val.1, r.val.2.val.1),
      by simpa [-map_coe_ker] using mem_ker.1 r.property⟩, r.val.2.val.2),
    by simpa [-map_coe_ker] using mem_ker.1 r.val.2.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {α β γ δ}

/-- The `X`-component of the reassociation of `((ξ, η), ζ)` is `ξ`. -/
@[simp]
theorem fiberProductAssoc_apply_fst
    (r : ker ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ))) :
    (fiberProductAssoc α β γ δ r).val.1 = r.val.1.val.1 :=
  (rfl)

/-- The `Y ×_S Z`-component of the reassociation of `((ξ, η), ζ)` is `(η, ζ)`. -/
@[simp]
theorem fiberProductAssoc_apply_snd
    (r : ker ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ))) :
    ((fiberProductAssoc α β γ δ r).val.2 : Y × Z) = (r.val.1.val.2, r.val.2) :=
  (rfl)

/-- The `X ×_T Y`-component of the inverse reassociation of `(ξ, (η, ζ))` is `(ξ, η)`. -/
@[simp]
theorem fiberProductAssoc_symm_apply_fst
    (r : ker (α.coprod (-(β ∘ₗ fst R Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))) :
    (((fiberProductAssoc α β γ δ).symm r).val.1 : X × Y) = (r.val.1, r.val.2.val.1) :=
  (rfl)

/-- The `Z`-component of the inverse reassociation of `(ξ, (η, ζ))` is `ζ`. -/
@[simp]
theorem fiberProductAssoc_symm_apply_snd
    (r : ker (α.coprod (-(β ∘ₗ fst R Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))) :
    ((fiberProductAssoc α β γ δ).symm r).val.2 = r.val.2.val.2 :=
  (rfl)

/-- The reassociation is the restriction of `(X × Y) × Z ≃ X × (Y × Z)`: viewed in `X × (Y × Z)`,
the image of `((ξ, η), ζ)` is `(ξ, (η, ζ))`. -/
theorem prodMap_subtype_fiberProductAssoc_apply
    (r : ker ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ))) :
    (LinearMap.id.prodMap (ker (γ.coprod (-δ))).subtype)
        (fiberProductAssoc α β γ δ r : X × ker (γ.coprod (-δ))) =
      LinearEquiv.prodAssoc R X Y Z
        ((ker (α.coprod (-β))).subtype.prodMap LinearMap.id (r : ker (α.coprod (-β)) × Z)) := by
  ext <;> simp

/-- Transversality of the left bracketing `(X ×_T Y) ×_S Z` gives transversality of the outer
fibre product `X ×_T (Y ×_S Z)` of the right bracketing: `α` and `β` restricted to `Y ×_S Z` are
transverse. -/
theorem surjective_coprod_neg_assoc_outer (h₁ : Function.Surjective (α.coprod (-β)))
    (h₁₂ : Function.Surjective
      ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ))) :
    Function.Surjective (α.coprod (-(β ∘ₗ fst R Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype))) := by
  -- Correct a solution `(ξ, η)` of `α ξ - β η = τ` by a point `(ξ₀, η₀)` of `X ×_T Y` with
  -- `γ η₀ - δ ζ₀ = -γ η`, so that `η + η₀` satisfies `γ (η + η₀) = δ ζ₀`.
  intro τ
  obtain ⟨⟨ξ, η⟩, hτ⟩ := h₁ τ
  obtain ⟨⟨⟨⟨ξ₀, η₀⟩, h₀⟩, ζ₀⟩, hw⟩ := h₁₂ (-γ η)
  simp only [coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg] at hτ
  simp only [mem_ker, coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at h₀
  simp only [coprod_apply, comp_apply, Submodule.subtype_apply, snd_apply, LinearMap.neg_apply,
    ← sub_eq_add_neg] at hw
  refine ⟨(ξ + ξ₀, ⟨(η + η₀, ζ₀), ?_⟩), ?_⟩
  · simp only [mem_ker, coprod_apply, LinearMap.neg_apply, map_add]
    have hw' : γ η₀ - δ ζ₀ + γ η = 0 := by rw [hw, neg_add_cancel]
    rw [← hw']
    abel
  · simp only [coprod_apply, comp_apply, Submodule.subtype_apply, fst_apply, LinearMap.neg_apply,
      map_add, h₀, ← hτ]
    abel

/-- Transversality of the right bracketing `X ×_T (Y ×_S Z)` gives transversality of the outer
fibre product `(X ×_T Y) ×_S Z` of the left bracketing: `γ` restricted to `X ×_T Y` and `δ` are
transverse. -/
theorem surjective_coprod_neg_assoc_symm_outer (h₂ : Function.Surjective (γ.coprod (-δ)))
    (h₂₂ : Function.Surjective
      (α.coprod (-(β ∘ₗ fst R Y Z ∘ₗ (ker (γ.coprod (-δ))).subtype)))) :
    Function.Surjective ((γ ∘ₗ snd R X Y ∘ₗ (ker (α.coprod (-β))).subtype).coprod (-δ)) := by
  -- Correct a solution `(η, ζ)` of `γ η - δ ζ = σ` by a point `(η₀, ζ₀)` of `Y ×_S Z` with
  -- `α ξ₀ - β η₀ = β η`, so that `η + η₀` satisfies `α ξ₀ = β (η + η₀)`.
  intro σ
  obtain ⟨⟨η, ζ⟩, hσ⟩ := h₂ σ
  obtain ⟨⟨ξ₀, ⟨⟨η₀, ζ₀⟩, h₀⟩⟩, hw⟩ := h₂₂ (β η)
  simp only [coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg] at hσ
  simp only [mem_ker, coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at h₀
  simp only [coprod_apply, comp_apply, Submodule.subtype_apply, fst_apply, LinearMap.neg_apply,
    ← sub_eq_add_neg] at hw
  refine ⟨(⟨(ξ₀, η + η₀), ?_⟩, ζ + ζ₀), ?_⟩
  · simp only [mem_ker, coprod_apply, LinearMap.neg_apply, map_add, ← hw]
    abel
  · simp only [coprod_apply, comp_apply, Submodule.subtype_apply, snd_apply, LinearMap.neg_apply,
      map_add,
      h₀, ← hσ]
    abel

end Assoc

section FiberProductInclusion

variable {R X Y T : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
  [Module R Y] [AddCommGroup T] [Module R T] (α : X →ₗ[R] T) (β : Y →ₗ[R] T)

/-- For a subspace `p` of `X`, the fibre product of `α ∘ p.subtype` and `β` lies in that of `α`
and `β`: the inclusion `p × Y → X × Y` restricts to the fibre products. -/
def fiberProductInclusionLeft (p : Submodule R X) :
    ker ((α ∘ₗ p.subtype).coprod (-β)) →ₗ[R] ker (α.coprod (-β)) :=
  (p.subtype.prodMap LinearMap.id).restrict fun z hz ↦ by simpa using hz

/-- For a subspace `p` of `Y`, the fibre product of `α` and `β ∘ p.subtype` lies in that of `α`
and `β`: the inclusion `X × p → X × Y` restricts to the fibre products. -/
def fiberProductInclusionRight (p : Submodule R Y) :
    ker (α.coprod (-(β ∘ₗ p.subtype))) →ₗ[R] ker (α.coprod (-β)) :=
  (LinearMap.id.prodMap p.subtype).restrict fun z hz ↦ by simpa using hz

variable {α β}

/-- The inclusion `p ×_T Y → X ×_T Y` is the inclusion `p × Y → X × Y` on underlying pairs. -/
@[simp]
theorem coe_fiberProductInclusionLeft_apply (p : Submodule R X)
    (z : ker ((α ∘ₗ p.subtype).coprod (-β))) :
    (fiberProductInclusionLeft α β p z : X × Y) = p.subtype.prodMap LinearMap.id z :=
  (rfl)

/-- The inclusion `X ×_T p → X ×_T Y` is the inclusion `X × p → X × Y` on underlying pairs. -/
@[simp]
theorem coe_fiberProductInclusionRight_apply (p : Submodule R Y)
    (z : ker (α.coprod (-(β ∘ₗ p.subtype)))) :
    (fiberProductInclusionRight α β p z : X × Y) = LinearMap.id.prodMap p.subtype z :=
  (rfl)

/-- The inclusion `p ×_T Y → X ×_T Y` is injective. -/
theorem fiberProductInclusionLeft_injective (p : Submodule R X) :
    Function.Injective (fiberProductInclusionLeft α β p) := fun _ _ h ↦
  Subtype.ext (Prod.ext (Subtype.ext congr(($h : X × Y).1)) congr(($h : X × Y).2))

/-- The inclusion `X ×_T p → X ×_T Y` is injective. -/
theorem fiberProductInclusionRight_injective (p : Submodule R Y) :
    Function.Injective (fiberProductInclusionRight α β p) := fun _ _ h ↦
  Subtype.ext (Prod.ext congr(($h : X × Y).1) (Subtype.ext congr(($h : X × Y).2)))

/-- A point of the fibre product of `α` and `β` lies in `p ×_T Y` exactly when its first
component lies in `p`. -/
theorem mem_range_fiberProductInclusionLeft {p : Submodule R X} {v : ker (α.coprod (-β))} :
    v ∈ range (fiberProductInclusionLeft α β p) ↔ (v : X × Y).1 ∈ p := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨⟨(⟨_, h⟩, (v : X × Y).2), ?_⟩, Subtype.ext (by simp)⟩⟩
  · rw [← hz, coe_fiberProductInclusionLeft_apply]
    exact (z : p × Y).1.property
  · have hv := mem_ker.1 v.property
    rw [coprod_apply] at hv
    simpa using hv

/-- A point of the fibre product of `α` and `β` lies in `X ×_T p` exactly when its second
component lies in `p`. -/
theorem mem_range_fiberProductInclusionRight {p : Submodule R Y} {v : ker (α.coprod (-β))} :
    v ∈ range (fiberProductInclusionRight α β p) ↔ (v : X × Y).2 ∈ p := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨⟨((v : X × Y).1, ⟨_, h⟩), ?_⟩, Subtype.ext (by simp)⟩⟩
  · rw [← hz, coe_fiberProductInclusionRight_apply]
    exact (z : X × p).2.property
  · have hv := mem_ker.1 v.property
    rw [coprod_apply] at hv
    simpa using hv

/-- Transversality of `α` and `β ∘ h` implies that of `α` and `β`. -/
theorem surjective_coprod_neg_of_comp_right {P : Type*} [AddCommMonoid P] [Module R P]
    {h : P →ₗ[R] Y} (H : Function.Surjective (α.coprod (-(β ∘ₗ h)))) :
    Function.Surjective (α.coprod (-β)) :=
  surjective_coprod_of_comp_right (h := h) (by rwa [← neg_comp] at H)

end FiberProductInclusion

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

/-! ### Boundaries of fibre products -/

section Boundary

open Module

variable {K X Y T : Type*} [DivisionRing K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y] [AddCommGroup T] [Module K T] [FiniteDimensional K X] [FiniteDimensional K Y]
  {α : X →ₗ[K] T} {β : Y →ₗ[K] T}

/-- For a hyperplane `p` of `X` with `α ∘ p.subtype` transverse to `β`, the fibre product
`p ×_T Y` has codimension one in `X ×_T Y`. -/
theorem finrank_ker_comp_subtype_coprod_neg_add_one {p : Submodule K X}
    (h : Function.Surjective ((α ∘ₗ p.subtype).coprod (-β)))
    (hp : finrank K p + 1 = finrank K X) :
    finrank K (ker ((α ∘ₗ p.subtype).coprod (-β))) + 1 = finrank K (ker (α.coprod (-β))) := by
  have := finrank_ker_coprod_neg_add h
  have := finrank_ker_coprod_neg_add (surjective_coprod_of_comp_left h)
  omega

/-- For a hyperplane `p` of `Y` with `α` transverse to `β ∘ p.subtype`, the fibre product
`X ×_T p` has codimension one in `X ×_T Y`. -/
theorem finrank_ker_coprod_neg_comp_subtype_add_one {p : Submodule K Y}
    (h : Function.Surjective (α.coprod (-(β ∘ₗ p.subtype))))
    (hp : finrank K p + 1 = finrank K Y) :
    finrank K (ker (α.coprod (-(β ∘ₗ p.subtype)))) + 1 = finrank K (ker (α.coprod (-β))) := by
  have := finrank_ker_coprod_neg_add h
  have := finrank_ker_coprod_neg_add (surjective_coprod_neg_of_comp_right h)
  omega

end Boundary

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
    have hz₂ : (z : X × Y).2 = 0 := by simpa using hz
    have hz₁ : α (z : X × Y).1 = 0 := by
      have := mem_ker.1 z.property
      rw [coprod_apply, hz₂, map_zero, add_zero] at this
      exact this
    obtain ⟨u, hu⟩ := (hfα _).1 hz₁
    exact ⟨u, Subtype.ext (Prod.ext hu hz₂.symm)⟩
  · rintro ⟨u, rfl⟩
    simp

/-- If `α` is onto, the projection of the fibre product of `α` and `β` to `Y` is onto. -/
theorem surjective_snd_comp_subtype_ker_coprod_neg (β : Y →ₗ[K] T) (hα : Function.Surjective α) :
    Function.Surjective (snd K X Y ∘ₗ (ker (α.coprod (-β))).subtype) := by
  intro y
  obtain ⟨x, hx⟩ := hα (β y)
  exact ⟨⟨(x, y), by simp [hx]⟩, rfl⟩

end Surjection

end LinearMap
