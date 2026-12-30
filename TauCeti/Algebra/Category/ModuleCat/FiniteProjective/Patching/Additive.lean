/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Patching
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Idempotents
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive

/-!
# Additivity of Milnor patching and idempotent images

Let `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q` be homomorphisms of possibly noncommutative rings, with
fibre product `D = A₁ ×_Q A₂`. The category of patching triples `(P₁, P₂, α)` is a categorical
pullback of additive functors, so it is an additive category in which direct sums are formed
componentwise and every idempotent splits componentwise
(`CategoryTheory.Limits.CategoricalPullback.instPreadditive`,
`CategoryTheory.Limits.CategoricalPullback.instHasBinaryBiproducts`,
`CategoryTheory.Limits.CategoricalPullback.isIdempotentComplete`). For the last point, idempotents
split in the categories of finitely generated projective modules because these are stable under
retracts (`CategoryTheory.ObjectProperty.isIdempotentComplete_fullSubcategory`).

This file shows that the patching functor `P ↦ (P ⊗_D A₁, P ⊗_D A₂, α_P)` and, when `π₁` or `π₂` is
surjective, the patched module functor `M(-)` in the other direction are additive. In particular
`M(T ⊞ T') ≅ M(T) ⊞ M(T')`, by `CategoryTheory.Functor.mapBiprod`. It also identifies the image of
the map of patched modules induced by an idempotent `(e₁, e₂)`, or by the inclusion of a direct
summand: it consists of the pairs whose components are fixed by the idempotents.

## Main results

* `RingHom.additive_patchingFunctor`, `RingHom.additive_patchedModuleFunctor`: the two functors
  are additive.
* `RingHom.isIdempotentComplete_patchingTriples`: idempotents of patching triples split.
* `RingHom.mem_range_patchedModuleFunctor_map_iff_of_idempotent`: for an idempotent endomorphism
  `e = (e₁, e₂)` of `T`, the image of `M(e)` is `{(x, y) ∈ M(T) | e₁ x = x, e₂ y = y}`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace RingHom

universe u

variable {A₁ A₂ Q : Type u} [Ring A₁] [Ring A₂] [Ring Q] (π₁ : A₁ →+* Q) (π₂ : A₂ →+* Q)

/-- **The patching functor is additive**, for every pair of ring homomorphisms. -/
instance additive_patchingFunctor : (patchingFunctor π₁ π₂).Additive :=
  -- The projections of the patching functor are by definition the two extensions of scalars.
  have : (patchingFunctor π₁ π₂ ⋙ CategoricalPullback.π₁ _ _).Additive :=
    inferInstanceAs (RingHom.op (π₁.pullbackFst π₂)).finiteProjectiveModulesExtendScalars.Additive
  have : (patchingFunctor π₁ π₂ ⋙ CategoricalPullback.π₂ _ _).Additive :=
    inferInstanceAs (RingHom.op (π₁.pullbackSnd π₂)).finiteProjectiveModulesExtendScalars.Additive
  Functor.additive_of_comp_π₁_of_comp_π₂ _

/-- **Idempotents of patching triples split**, componentwise. -/
instance isIdempotentComplete_patchingTriples : IsIdempotentComplete (π₁.PatchingTriples π₂) :=
  CategoricalPullback.isIdempotentComplete

variable (hπ : Function.Surjective π₁ ∨ Function.Surjective π₂)

/-- **The patched module functor `(P₁, P₂, α) ↦ M(P₁, P₂, α)` is additive**, as the inverse of the
patching equivalence. -/
instance additive_patchedModuleFunctor : (patchedModuleFunctor π₁ π₂ hπ).Additive :=
  have : (patchingEquivalence π₁ π₂ hπ).functor.Additive := additive_patchingFunctor π₁ π₂
  (patchingEquivalence π₁ π₂ hπ).inverse_additive

variable {π₁ π₂}

/-- Let `i : T ⟶ T'` and `r : T' ⟶ T` be morphisms of patching triples with `i ≫ r ≫ i = i`, for
instance the inclusion and the retraction of a direct summand. The image of `M(i) : M(T) → M(T')`
consists of the pairs `(x, y)` fixed by the two components of the idempotent `r ≫ i`. -/
theorem mem_range_patchedModuleFunctor_map_iff {T T' : π₁.PatchingTriples π₂} {i : T ⟶ T'}
    {r : T' ⟶ T} (h : i ≫ r ≫ i = i)
    {x : PatchedModule (op_pullback_comm_sq π₁ π₂) T'.gluing.toLinearMap} :
    x ∈ ((patchedModuleFunctor π₁ π₂ hπ).map i).hom.hom.range ↔
      i.fst.hom.hom (r.fst.hom.hom x.fst) = x.fst ∧
        i.snd.hom.hom (r.snd.hom.hom x.snd) = x.snd := by
  rw [patchedModuleFunctor_map_hom_hom]
  -- By definition the components of `i ≫ r ≫ i` apply those of `i`, `r` and `i` in turn.
  exact PatchedModule.mem_range_map_iff (PatchingTriples.gluing_map i)
    (PatchingTriples.gluing_map r) (fun x ↦ congr($(h).fst.hom.hom x))
    (fun x ↦ congr($(h).snd.hom.hom x))

/-- **Patched modules are compatible with idempotent images.** For an idempotent endomorphism
`e = (e₁, e₂)` of a patching triple `T`, the image of the idempotent `M(e)` of `M(T)` consists of
the pairs `(x, y)` with `e₁ x = x` and `e₂ y = y`, that is, the pairs in `M(T)` whose components lie
in the images of `e₁` and `e₂`. -/
theorem mem_range_patchedModuleFunctor_map_iff_of_idempotent {T : π₁.PatchingTriples π₂} {e : T ⟶ T}
    (he : e ≫ e = e) {x : PatchedModule (op_pullback_comm_sq π₁ π₂) T.gluing.toLinearMap} :
    x ∈ ((patchedModuleFunctor π₁ π₂ hπ).map e).hom.hom.range ↔
      e.fst.hom.hom x.fst = x.fst ∧ e.snd.hom.hom x.snd = x.snd := by
  rw [mem_range_patchedModuleFunctor_map_iff hπ (by rw [he, he])]
  -- By definition the components of `e ≫ e` apply those of `e` twice.
  exact and_congr (Eq.congr_left congr($(he).fst.hom.hom x.fst))
    (Eq.congr_left congr($(he).snd.hom.hom x.snd))

end RingHom
