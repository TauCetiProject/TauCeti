/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Maps of coset spaces induced by a homomorphism

A homomorphism `ψ : G →* H` that maps a subgroup `A` of `G` into a subgroup `B` of `H` induces a map
of coset spaces `G ⧸ A → H ⧸ B`. Neither subgroup need be normal, which is what distinguishes it
from Mathlib's `QuotientGroup.map`. It is the composite of the projection
`Subgroup.quotientMapOfLE` to `G ⧸ ψ⁻¹(B)` and the injection `TauCeti.QuotientGroup.mapComap`.

## Main definitions

* `MonoidHom.cosetMap`: the map `G ⧸ A → H ⧸ B`, `[g] ↦ [ψ g]`, for `A ≤ ψ⁻¹(B)`.

## Main results

* `MonoidHom.cosetMap_smul`: it intertwines left translation by `g` and by `ψ g`.
* `MonoidHom.cosetMap_injective_iff`: it is injective exactly when `ψ⁻¹(B) ≤ A`. For injective `ψ`
  this holds when `B` is the image of `A`.
* `MonoidHom.mk_mem_range_cosetMap_iff`: if `B` lies in the range of `ψ`, then the range consists of
  the cosets of the elements of the range of `ψ`.
-/

public section

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H] (ψ : G →* H) {A : Subgroup G} {B : Subgroup H}

/-- For a homomorphism `ψ : G →* H` that maps the subgroup `A` into the subgroup `B`, the map of
coset spaces `G ⧸ A → H ⧸ B`, `[g] ↦ [ψ g]`. Neither subgroup need be normal. -/
def cosetMap (h : A ≤ B.comap ψ) : G ⧸ A → H ⧸ B :=
  TauCeti.QuotientGroup.mapComap ψ B ∘ Subgroup.quotientMapOfLE h

/-- The map induced by `ψ` on left cosets sends the coset of `g` to the coset of `ψ g`. -/
@[simp]
theorem cosetMap_mk (h : A ≤ B.comap ψ) (g : G) :
    ψ.cosetMap h (g : G ⧸ A) = (ψ g : H ⧸ B) := by
  simp [cosetMap]

/-- The map induced by `ψ` on left cosets intertwines left translation by `g` with left
translation by `ψ g`. -/
@[simp]
theorem cosetMap_smul (h : A ≤ B.comap ψ) (g : G) (q : G ⧸ A) :
    ψ.cosetMap h (g • q) = ψ g • ψ.cosetMap h q := by
  induction q using QuotientGroup.induction_on with
  | H x => simp [MulAction.Quotient.smul_mk]

/-- The map induced by `ψ` on left cosets is injective exactly when the preimage of `B` lies in
`A`. -/
theorem cosetMap_injective_iff (h : A ≤ B.comap ψ) :
    Function.Injective (ψ.cosetMap h) ↔ B.comap ψ ≤ A := by
  refine ⟨fun hinj g hg ↦ ?_, fun h' a b hab ↦ ?_⟩
  · have hg' : ((1 : G) : G ⧸ A) = g := hinj <| by
      rw [cosetMap_mk, cosetMap_mk, QuotientGroup.eq]
      simpa using hg
    simpa using QuotientGroup.eq.1 hg'
  · induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    rw [cosetMap_mk, cosetMap_mk, QuotientGroup.eq, ← map_inv, ← map_mul] at hab
    exact QuotientGroup.eq.2 (h' hab)

/-- If `B` lies in the range of `ψ`, then the coset of `x` modulo `B` comes from `G ⧸ A` exactly
when `x` lies in the range of `ψ`. -/
theorem mk_mem_range_cosetMap_iff (h : A ≤ B.comap ψ) (hB : B ≤ ψ.range) {x : H} :
    (x : H ⧸ B) ∈ Set.range (ψ.cosetMap h) ↔ x ∈ ψ.range := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with | H g =>
    rw [cosetMap_mk, QuotientGroup.eq] at hq
    exact (ψ.range.mul_mem_cancel_left (inv_mem ⟨g, rfl⟩)).1 (hB hq)
  · rintro ⟨g, rfl⟩
    exact ⟨g, ψ.cosetMap_mk h g⟩

end MonoidHom
