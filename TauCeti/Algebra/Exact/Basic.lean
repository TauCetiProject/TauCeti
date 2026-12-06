/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

import Mathlib.GroupTheory.Index

/-!
# Exact pairs for group homomorphisms and semilinear equivalences

For a monoid homomorphism `f : G →* M` out of a group `G`, the kernel inclusion `f.ker.subtype`
and `f` form an exact pair (`MonoidHom.mulExact_subtype_ker_map`), with additive counterpart
`AddMonoidHom.exact_subtype_ker_map`. Exactness, stated as `range g = ker h'`, transports along a
surjection `e` with `f = e ∘ g` and `h' = h ∘ e` to `range f = ker h`
(`MonoidHom.range_eq_ker_of_comp_eq`, `AddMonoidHom.range_eq_ker_of_comp_eq`). For an exact pair
of additive group homomorphisms `A →+ B →+ C`, finiteness of `A` and `C` implies finiteness of `B`
(`Function.Exact.finite_of_finite`).

An exact pair of linear maps `M₁ → M₂ → M₃` stays exact after conjugating each term by a
semilinear equivalence over a ring isomorphism (`Function.Exact.conj_semilinearEquiv`); this
transports resolutions from one ring to an isomorphic one. Over a single ring, the conjugated pair
is exact exactly when the original one is (`LinearEquiv.symm_comp_comp_exact_iff_exact`).
-/

public section

namespace MonoidHom

/-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/
@[to_additive
  /-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/]
theorem mulExact_subtype_ker_map {G M : Type*} [Group G] [MulOneClass M] (f : G →* M) :
    Function.MulExact f.ker.subtype f :=
  fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩

/-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'` (`range g =
ker h'`) gives exactness of `f, h`. -/
@[to_additive /-- If `f = e ∘ g` and `h' = h ∘ e` with `e` surjective, then exactness of `g, h'`
(`range g = ker h'`) gives exactness of `f, h`. -/]
theorem range_eq_ker_of_comp_eq {G H K L : Type*} [Group G] [Group H] [Group K] [MulOneClass L]
    {f : G →* K} {g : G →* H} {e : H →* K} {h : K →* L} {h' : H →* L}
    (hf : f = e.comp g) (hh : h' = h.comp e) (hg : g.range = h'.ker)
    (he : Function.Surjective e) : f.range = h.ker := by
  rw [hf, MonoidHom.range_comp, hg, hh, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective he]

end MonoidHom

namespace Function.Exact

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [AddCommMonoid N₃] [Module R M₁] [Module R M₂] [Module R M₃] [Module S N₁] [Module S N₂]
  [Module S N₃]

/-- **Exactness transports along semilinear equivalences.** If `M₁ → M₂ → M₃` is exact and
`eᵢ : Mᵢ ≃ Nᵢ` are `σ`-semilinear equivalences, the conjugated pair `N₁ → N₂ → N₃` is exact. -/
theorem conj_semilinearEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : Exact f g)
    (e₁ : M₁ ≃ₛₗ[σ] N₁) (e₂ : M₂ ≃ₛₗ[σ] N₂) (e₃ : M₃ ≃ₛₗ[σ] N₃) :
    Exact (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap) :=
  of_ladder_addEquiv_of_exact e₁.toAddEquiv e₂.toAddEquiv e₃.toAddEquiv
    (f₁₂ := f.toAddMonoidHom) (f₂₃ := g.toAddMonoidHom)
    (g₁₂ := (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap).toAddMonoidHom)
    (g₂₃ := (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap).toAddMonoidHom) (by ext; simp)
    (by ext; simp) h

/-- If `f : A →+ B` and `g : B →+ C` form an exact pair of additive group homomorphisms with `A`
and `C` finite, then `B` is finite. -/
theorem finite_of_finite {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    {f : A →+ B} {g : B →+ C} (h : Exact f g) [Finite A] [Finite C] : Finite B :=
  g.finite_iff_finite_ker_range.mpr
    ⟨by rw [h.addMonoidHom_ker_eq]
        exact Finite.of_surjective _ f.rangeRestrict_surjective,
      inferInstance⟩

end Function.Exact

namespace LinearEquiv

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁]
  [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂] [AddCommMonoid N₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂] [Module R N₃]

/-- **Exactness is invariant under conjugation by linear equivalences.** For linear equivalences
`eᵢ : Mᵢ ≃ Nᵢ`, the pair `e₂⁻¹ ∘ f ∘ e₁`, `e₃⁻¹ ∘ g ∘ e₂` is exact exactly when `f : N₁ → N₂`,
`g : N₂ → N₃` is. -/
theorem symm_comp_comp_exact_iff_exact (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (e₃ : M₃ ≃ₗ[R] N₃)
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (e₂.symm.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap)
        (e₃.symm.toLinearMap ∘ₗ g ∘ₗ e₂.toLinearMap) ↔
      Function.Exact f g := by
  rw [← LinearMap.comp_assoc e₂.toLinearMap, conj_symm_exact_iff_exact, precomp_exact_iff_exact,
    postcomp_exact_iff_exact]

end LinearEquiv
