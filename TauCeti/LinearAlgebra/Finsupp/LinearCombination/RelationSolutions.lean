/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Solutions of a set of relations

Let `A` be a semiring acting on a module `V`. A finitely supported `R : G →₀ A` is read as the
relation `∑_g R(g) • c(g) = 0` on maps `c : G → V`, that is `Finsupp.linearCombination A c R = 0`.
For a semiring `O` acting on `V` and commuting with `A`, the solutions of every relation of a set
`L` form an `O`-submodule `TauCeti.relationSolutions O V L` of `G → V`, the intersection of the
kernels of the `O`-linear maps `c ↦ Finsupp.bilinearCombination A O c R` for `R ∈ L`. For
`A = Matrix n n O` acting on `V = Bⁿ`, these are the maps `c : G → Bⁿ` with `∑_g R(g) c(g) = 0` for
all `R ∈ L`, the linear conditions of the Selmer modules of cocycles.

## Main definitions

* `TauCeti.relationSolutions`: the `O`-submodule of maps `G → V` solving every relation in `L`.

## Main results

* `TauCeti.mem_relationSolutions_iff`: membership.
* `TauCeti.relationSolutions_anti`, `TauCeti.relationSolutions_empty`,
  `TauCeti.relationSolutions_union`, `TauCeti.relationSolutions_iUnion`: more relations cut out a
  smaller submodule; unions give infima.
* `TauCeti.relationSolutions_span`: the solutions depend only on the `A`-submodule spanned by the
  relations.
* `TauCeti.comp_mem_relationSolutions`, `TauCeti.comp_mem_relationSolutions_iff`: an `A`-linear map
  of coefficients preserves solutions, and an injective one reflects them.
* `TauCeti.mem_relationSolutions_image_mapDomain_iff`: `c` solves the relations pushed forward along
  `f : H → G` exactly when `c ∘ f` solves the original relations.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`: `New.obeying`, `New.mem_obeying`,
`New.comp_mem_obeying_iff` and `New.comp_mem_obeying_iff_of_injective`, and the computation in
`New.Selmer.obeying_crysRelations` of `src/New/Congruences/LocalLoss/Basic.lean`. There the
coefficients are `Matrix n n O` acting on `Bⁿ` over a commutative ring `O`; here they form any
semiring `A` acting on any module `V`, with any commuting scalars `O`.
-/

public section

namespace TauCeti

variable {G : Type*} (O : Type*) {A : Type*} [Semiring O] [Semiring A]
  (V : Type*) [AddCommMonoid V] [Module A V] [Module O V] [SMulCommClass A O V]

/-- **The solutions of a set of relations** `L ⊆ (G →₀ A)`: the `O`-submodule of the maps
`c : G → V` with `∑_g R(g) • c(g) = 0` for every `R ∈ L`. -/
noncomputable def relationSolutions (L : Set (G →₀ A)) : Submodule O (G → V) :=
  ⨅ R ∈ L, LinearMap.ker ((Finsupp.bilinearCombination A O).flip R)

variable {O V} {L L' : Set (G →₀ A)} {c : G → V}

/-- Membership in `TauCeti.relationSolutions`: `c` solves every relation of `L`. -/
@[simp]
theorem mem_relationSolutions_iff :
    c ∈ relationSolutions O V L ↔ ∀ R ∈ L, Finsupp.linearCombination A c R = 0 := by
  simp [relationSolutions]

/-- More relations cut out a smaller submodule. -/
theorem relationSolutions_anti (h : L ⊆ L') : relationSolutions O V L' ≤ relationSolutions O V L :=
  biInf_mono h

variable (O V) in
/-- Every map solves the empty set of relations. -/
@[simp]
theorem relationSolutions_empty : relationSolutions O V (∅ : Set (G →₀ A)) = ⊤ :=
  iInf_emptyset

variable (O V) in
/-- The solutions of `L ∪ L'` are the maps solving both `L` and `L'`. -/
theorem relationSolutions_union (L L' : Set (G →₀ A)) :
    relationSolutions O V (L ∪ L') = relationSolutions O V L ⊓ relationSolutions O V L' :=
  iInf_union

variable (O V) in
/-- The solutions of a union of sets of relations are the maps solving each of them. -/
theorem relationSolutions_iUnion {ι : Sort*} (L : ι → Set (G →₀ A)) :
    relationSolutions O V (⋃ i, L i) = ⨅ i, relationSolutions O V (L i) :=
  iInf_iUnion _ _

variable (O V) in
/-- The solutions of `L` depend only on the `A`-submodule spanned by `L`. -/
@[simp]
theorem relationSolutions_span (L : Set (G →₀ A)) :
    relationSolutions O V (Submodule.span A L : Set (G →₀ A)) = relationSolutions O V L := by
  refine le_antisymm (relationSolutions_anti Submodule.subset_span) fun c hc ↦ ?_
  rw [mem_relationSolutions_iff] at hc ⊢
  exact fun R hR ↦ Submodule.span_le (p := LinearMap.ker (Finsupp.linearCombination A c)).2 hc hR

section Map

variable {W : Type*} [AddCommMonoid W] [Module A W] [Module O W] [SMulCommClass A O W]
  (f : V →ₗ[A] W)

/-- Post-composition with an `A`-linear map `f : V → W` preserves solutions of `L`. -/
theorem comp_mem_relationSolutions (hc : c ∈ relationSolutions O V L) :
    f ∘ c ∈ relationSolutions O W L := by
  rw [mem_relationSolutions_iff] at hc ⊢
  intro R hR
  rw [← Finsupp.apply_linearCombination, hc R hR, map_zero]

/-- For an injective `A`-linear map `f : V → W`, `f ∘ c` solves `L` exactly when `c` does. -/
theorem comp_mem_relationSolutions_iff (hf : Function.Injective f) :
    f ∘ c ∈ relationSolutions O W L ↔ c ∈ relationSolutions O V L := by
  refine ⟨fun h ↦ ?_, comp_mem_relationSolutions f⟩
  rw [mem_relationSolutions_iff] at h ⊢
  intro R hR
  apply hf
  rw [map_zero, Finsupp.apply_linearCombination]
  exact h R hR

end Map

/-- `c : G → V` solves the relations pushed forward along `f : H → G` exactly when `c ∘ f` solves
the original relations; for `f` the inclusion of a subgroup, this compares conditions on a group
with conditions on its restriction to the subgroup. -/
theorem mem_relationSolutions_image_mapDomain_iff {H : Type*} (f : H → G) (L : Set (H →₀ A)) :
    c ∈ relationSolutions O V (Finsupp.mapDomain f '' L) ↔ c ∘ f ∈ relationSolutions O V L := by
  simp only [mem_relationSolutions_iff, Set.forall_mem_image, Finsupp.linearCombination_mapDomain]

end TauCeti
