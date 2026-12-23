/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Maps obeying a set of relations

Let `A` be a semiring acting on a module `V`. A finitely supported `R : G →₀ A` is read as the
relation `∑_g R(g) • c(g) = 0` on maps `c : G → V`. For a commutative semiring `O` over which `A`
is an algebra, acting compatibly on `V`, the maps obeying every relation of a set `L` form an
`O`-submodule `TauCeti.obeying O V L` of `G → V`. For `A = Matrix n n O` acting on `V = Bⁿ`, these
are the maps `c : G → Bⁿ` with `∑_g R(g) c(g) = 0` for all `R ∈ L`, the linear conditions of the
Selmer module estimates.

## Main definitions

* `TauCeti.obeying`: the `O`-submodule of maps `G → V` obeying every relation in `L`.

## Main results

* `TauCeti.mem_obeying_iff`: membership.
* `TauCeti.obeying_anti`, `TauCeti.obeying_empty`, `TauCeti.obeying_union`,
  `TauCeti.obeying_iUnion`: more relations cut out a smaller submodule; unions give infima.
* `TauCeti.comp_mem_obeying`, `TauCeti.comp_mem_obeying_iff`: an `A`-linear map of coefficients
  preserves obeying, and an injective one reflects it.
* `TauCeti.mem_obeying_image_mapDomain_iff`: relations pushed forward along `f : H → G` are obeyed
  by `c` exactly when the original relations are obeyed by `c ∘ f`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`: `New.obeying`, `New.mem_obeying`,
`New.comp_mem_obeying_iff` and `New.comp_mem_obeying_iff_of_injective`, and the computation in
`New.Selmer.obeying_crysRelations` of `src/New/Congruences/LocalLoss/Basic.lean`. There the
coefficients are `Matrix n n O` acting on `Bⁿ` over a commutative ring `O`; here they form any
`O`-algebra `A` acting on any `A`-module `V`.
-/

public section

namespace TauCeti

variable {G : Type*} (O : Type*) {A : Type*} [CommSemiring O] [Semiring A] [Algebra O A]
  (V : Type*) [AddCommMonoid V] [Module A V] [Module O V] [IsScalarTower O A V]

/-- **The maps obeying a set of relations** `L ⊆ (G →₀ A)`: the `O`-submodule of the maps
`c : G → V` with `∑_g R(g) • c(g) = 0` for every `R ∈ L`. -/
def obeying (L : Set (G →₀ A)) : Submodule O (G → V) where
  carrier := {c | ∀ R ∈ L, Finsupp.linearCombination A c R = 0}
  add_mem' := by
    intro c c' hc hc' R hR
    have h₁ := hc R hR
    have h₂ := hc' R hR
    rw [Finsupp.linearCombination_apply] at h₁ h₂ ⊢
    simp only [Pi.add_apply, smul_add, Finsupp.sum_add, h₁, h₂, add_zero]
  zero_mem' := fun R _ ↦ by simp
  smul_mem' := by
    intro r c hc R hR
    have h := hc R hR
    rw [Finsupp.linearCombination_apply] at h ⊢
    simp only [Pi.smul_apply, smul_comm _ r, ← Finsupp.smul_sum, h, smul_zero]

variable {O V} {L L' : Set (G →₀ A)} {c : G → V}

/-- Membership in `TauCeti.obeying`: `c` obeys every relation of `L`. -/
@[simp]
theorem mem_obeying_iff : c ∈ obeying O V L ↔ ∀ R ∈ L, Finsupp.linearCombination A c R = 0 :=
  Iff.rfl

/-- More relations cut out a smaller submodule. -/
theorem obeying_anti (h : L ⊆ L') : obeying O V L' ≤ obeying O V L :=
  fun _ hc R hR ↦ hc R (h hR)

variable (O V) in
/-- Every map obeys the empty set of relations. -/
@[simp]
theorem obeying_empty : obeying O V (∅ : Set (G →₀ A)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hR ↦ absurd hR (Set.notMem_empty _)

variable (O V) in
/-- The maps obeying `L ∪ L'` are those obeying both `L` and `L'`. -/
theorem obeying_union (L L' : Set (G →₀ A)) :
    obeying O V (L ∪ L') = obeying O V L ⊓ obeying O V L' := by
  ext c
  simp only [Submodule.mem_inf, mem_obeying_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun R hR ↦ h R (.inl hR), fun R hR ↦ h R (.inr hR)⟩,
    fun h R hR ↦ hR.elim (h.1 R) (h.2 R)⟩

variable (O V) in
/-- The maps obeying a union of sets of relations are those obeying each of them. -/
theorem obeying_iUnion {ι : Sort*} (L : ι → Set (G →₀ A)) :
    obeying O V (⋃ i, L i) = ⨅ i, obeying O V (L i) := by
  ext c
  simp only [Submodule.mem_iInf, mem_obeying_iff, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i R hR ↦ h R i hR, fun h R i hR ↦ h i R hR⟩

section Map

variable {W : Type*} [AddCommMonoid W] [Module A W] [Module O W] [IsScalarTower O A W]
  (f : V →ₗ[A] W)

/-- Post-composition with an `A`-linear map `f : V → W` preserves obeying `L`. -/
theorem comp_mem_obeying (hc : c ∈ obeying O V L) : f ∘ c ∈ obeying O W L := fun R hR ↦ by
  rw [← Finsupp.apply_linearCombination, hc R hR, map_zero]

/-- For an injective `A`-linear map `f : V → W`, `f ∘ c` obeys `L` exactly when `c` does. -/
theorem comp_mem_obeying_iff (hf : Function.Injective f) :
    f ∘ c ∈ obeying O W L ↔ c ∈ obeying O V L := by
  refine ⟨fun h R hR ↦ hf ?_, comp_mem_obeying f⟩
  rw [map_zero, Finsupp.apply_linearCombination]
  exact h R hR

end Map

/-- Relations pushed forward along `f : H → G` are obeyed by `c : G → V` exactly when the original
relations are obeyed by `c ∘ f`; for `f` the inclusion of a subgroup, this compares conditions on
a group with conditions on its restriction to the subgroup. -/
theorem mem_obeying_image_mapDomain_iff {H : Type*} (f : H → G) (L : Set (H →₀ A)) :
    c ∈ obeying O V (Finsupp.mapDomain f '' L) ↔ c ∘ f ∈ obeying O V L := by
  simp only [mem_obeying_iff, Set.forall_mem_image, Finsupp.linearCombination_mapDomain]

end TauCeti
