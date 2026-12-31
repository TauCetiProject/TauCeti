/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Multiplicities and admissible representations

For a representation `ρ` of a monoid `G` on a vector space `V` over a field `k`, the multiplicity
of a representation `σ` in `ρ` is the dimension of `Hom_G(σ, ρ)`, and `ρ` has finite
multiplicities when `Hom_G(σ, ρ)` is finite-dimensional for every irreducible `σ`. These are the
notions used for the `K`-action of a `(𝔤, K)`-module
(`TauCeti/RepresentationTheory/GKModule/Basic.lean`), where `K` is a maximal compact subgroup of a
real reductive group: such a module is *admissible* when its `K`-action has finite multiplicities.
This is not the admissibility of smooth representations of topological groups,
`Representation.IsAdmissible` (`TauCeti/RepresentationTheory/Smooth/Admissible.lean`), which asks
for finitely generated invariants under compact open subgroups.

## Main definitions

* `Representation.multiplicity ρ σ`: the dimension of `Hom_G(σ, ρ)` in `ℕ∞`, equal to `⊤` when it
  is infinite.
* `Representation.HasFiniteMultiplicities ρ`: `Hom_G(σ, ρ)` is finite-dimensional for every
  irreducible `σ`.

## Main statements

* `Representation.HasFiniteMultiplicities.finiteDimensional`: in a representation with finite
  multiplicities, `Hom_G(σ, ρ)` is finite-dimensional for every irreducible `σ`, in any universe.
* `Representation.HasFiniteMultiplicities.subrepresentation`,
  `Representation.HasFiniteMultiplicities.of_injective`,
  `Representation.HasFiniteMultiplicities.directSum`: finite multiplicities pass to
  subrepresentations, along injective intertwining maps and to finite direct sums.
* `Representation.hasFiniteMultiplicities_comp_iff_of_surjective`: finite multiplicities may be
  tested after restriction along a surjective homomorphism.
* `Representation.hasFiniteMultiplicities_of_finiteDimensional`: a finite-dimensional
  representation has finite multiplicities.
* `Representation.HasFiniteMultiplicities.finite_intertwiningMap`,
  `Representation.HasFiniteMultiplicities.isField_intertwiningMap_self`: over a finite field,
  `Hom_G(σ, ρ)` is finite for irreducible `σ` when `ρ` has finite multiplicities, and the
  endomorphism ring of an irreducible representation with finite multiplicities is a field.

## Implementation notes

For irreducible `σ` with `Hom_G(σ, ρ)` finite-dimensional, when `k` is not algebraically closed
the multiplicity is the number of copies of `σ` in the `σ`-isotypic component multiplied by the
dimension of the division algebra `End_G(σ)`. The predicate is quantified over the irreducible
subrepresentations of `V`, which avoids fixing a universe for `σ`: an irreducible representation
with a nonzero map to `V` is isomorphic to its image.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

open scoped MonoidAlgebra

namespace Representation

universe v w

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- The **multiplicity** of `σ` in `ρ`: the dimension of `Hom_G(σ, ρ)`, as an element of `ℕ∞`,
which is `⊤` when `Hom_G(σ, ρ)` is infinite-dimensional. -/
noncomputable def multiplicity : ℕ∞ :=
  (Module.rank k (IntertwiningMap σ ρ)).toENat

theorem multiplicity_def : ρ.multiplicity σ = (Module.rank k (IntertwiningMap σ ρ)).toENat :=
  (rfl)

/-- When `Hom_G(σ, ρ)` is finite-dimensional, the multiplicity is its `finrank`. -/
theorem multiplicity_eq_finrank [FiniteDimensional k (IntertwiningMap σ ρ)] :
    ρ.multiplicity σ = Module.finrank k (IntertwiningMap σ ρ) := by
  rw [multiplicity_def, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

/-- The multiplicity is finite exactly when `Hom_G(σ, ρ)` is finite-dimensional. -/
theorem multiplicity_lt_top_iff :
    ρ.multiplicity σ < ⊤ ↔ FiniteDimensional k (IntertwiningMap σ ρ) := by
  rw [multiplicity_def, Cardinal.toENat_lt_top, Module.rank_lt_aleph0_iff]

/-- A representation **has finite multiplicities** when `Hom_G(σ, ρ)` is finite-dimensional for
every irreducible representation `σ` of `G`; for the `K`-action of a `(𝔤, K)`-module this is
admissibility. Only an irreducible `σ` with a nonzero map to `V` can violate this, and such a `σ`
is isomorphic to its image, so the definition quantifies over the irreducible subrepresentations
of `ρ`; `Representation.HasFiniteMultiplicities.finiteDimensional` gives the statement for every
irreducible `σ`, in any universe. -/
def HasFiniteMultiplicities : Prop :=
  ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
    FiniteDimensional k (IntertwiningMap U.toRepresentation ρ)

theorem hasFiniteMultiplicities_iff :
    ρ.HasFiniteMultiplicities ↔ ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      FiniteDimensional k (IntertwiningMap U.toRepresentation ρ) :=
  Iff.rfl

namespace HasFiniteMultiplicities

variable {ρ}

/-- In a representation `ρ` with finite multiplicities, `Hom_G(σ, ρ)` is finite-dimensional for
every irreducible `σ`. -/
theorem finiteDimensional (hρ : ρ.HasFiniteMultiplicities) {W : Type w} [AddCommGroup W]
    [Module k W] (σ : Representation k G W) [hσ : σ.IsIrreducible] :
    FiniteDimensional k (IntertwiningMap σ ρ) := by
  by_cases h : ∃ f : IntertwiningMap σ ρ, f ≠ 0
  swap
  · push Not at h
    have : Subsingleton (IntertwiningMap σ ρ) := ⟨fun f f' ↦ (h f).trans (h f').symm⟩
    infer_instance
  obtain ⟨f, hf⟩ := h
  have hinj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  let e := f.equivOfRange hinj (P := f.range) rfl
  have := hρ f.range (e.isIrreducible hσ)
  exact (e.intertwiningMapCongr (Representation.Equiv.refl ρ)).symm.finiteDimensional

/-- A representation on `V` in which `Hom_G(σ, ρ)` is finite-dimensional for every irreducible
`σ` on a carrier in the universe of `V` has finite multiplicities. -/
theorem of_forall {V : Type v} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (h : ∀ (W : Type v) [AddCommGroup W] [Module k W] (σ : Representation k G W),
      σ.IsIrreducible → FiniteDimensional k (IntertwiningMap σ ρ)) :
    ρ.HasFiniteMultiplicities := fun U hU ↦ h U.toSubmodule U.toRepresentation hU

variable {σ} in
/-- A representation with an injective intertwining map into a representation with finite
multiplicities has finite multiplicities. -/
theorem of_injective (hρ : ρ.HasFiniteMultiplicities) (ι : IntertwiningMap σ ρ)
    (hι : Function.Injective ι) : σ.HasFiniteMultiplicities := by
  intro U hU
  have := hρ.finiteDimensional U.toRepresentation
  refine Module.Finite.of_injective
    (IntertwiningMap.llcomp U.toRepresentation _ _ ι) fun f f' h ↦ ?_
  ext w
  exact hι congr($h w)

/-- A subrepresentation of a representation with finite multiplicities has finite
multiplicities. -/
theorem subrepresentation (hρ : ρ.HasFiniteMultiplicities) (N : Subrepresentation ρ) :
    N.toRepresentation.HasFiniteMultiplicities :=
  hρ.of_injective N.subtype N.subtype_injective

/-- Finite multiplicities are preserved by pullback along a surjective homomorphism: the
subrepresentations and the intertwining maps are the same. -/
theorem comp_of_surjective {H : Type*} [Monoid H] (hρ : ρ.HasFiniteMultiplicities) {f : H →* G}
    (hf : Function.Surjective f) : HasFiniteMultiplicities (ρ.comp f) := by
  intro U hU
  obtain ⟨S, rfl⟩ : ∃ S : Subrepresentation ρ, U = S.res f :=
    ⟨f.resSubrepresentationOrderIso ρ (hf.range_comp ρ).ge U,
      Subrepresentation.toSubmodule_injective <| by
        rw [Subrepresentation.toSubmodule_res, f.resSubrepresentationOrderIso_apply_toSubmodule]⟩
  have hS : S.toRepresentation.IsIrreducible :=
    (f.isIrreducible_comp_surjective_iff hf S.toRepresentation).1 hU
  have := hρ S hS
  exact (IntertwiningMap.resLinearEquivOfSurjective (ρ := S.toRepresentation) (σ := ρ) f
    hf).finiteDimensional

/-- A finite direct sum of representations with finite multiplicities has finite
multiplicities. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] {ρ : ∀ i, Representation k G (V i)}
    (hρ : ∀ i, (ρ i).HasFiniteMultiplicities) :
    (Representation.directSum ρ).HasFiniteMultiplicities := by
  intro U hU
  have := fun i ↦ (hρ i).finiteDimensional U.toRepresentation
  exact (IntertwiningMap.directSumLinearEquiv U.toRepresentation ρ).symm.finiteDimensional

/-- Over a finite field, there are only finitely many intertwining maps from an irreducible
representation `σ` to a representation `ρ` with finite multiplicities. -/
theorem finite_intertwiningMap [Finite k] (hρ : ρ.HasFiniteMultiplicities) {W : Type w}
    [AddCommGroup W] [Module k W] (σ : Representation k G W) [σ.IsIrreducible] :
    Finite (IntertwiningMap σ ρ) :=
  have := hρ.finiteDimensional σ
  Module.finite_of_finite k

/-- **The endomorphism ring of an irreducible representation with finite multiplicities over a
finite field is a field.** For `k` finite and `ρ` irreducible with finite multiplicities, the ring
`End_G(ρ)` of intertwining endomorphisms is a field; it is finite by
`Representation.HasFiniteMultiplicities.finite_intertwiningMap`. -/
theorem isField_intertwiningMap_self [Finite k] [ρ.IsIrreducible]
    (hρ : ρ.HasFiniteMultiplicities) : IsField (IntertwiningMap ρ ρ) := by
  -- `End_G(ρ)` is a division ring by Schur's lemma and finite, hence a field by Wedderburn's
  -- little theorem.
  have := hρ.finite_intertwiningMap ρ
  -- Transport the field structure of the finite division ring `End_{k[G]}(ρ)` along `≃ₐ`.
  let e := IntertwiningMap.equivAlgEnd ρ
  have : Finite (Module.End k[G] ρ.asModule) := Finite.of_equiv _ e.toEquiv
  exact MulEquiv.isField (Field.toIsField (Module.End k[G] ρ.asModule)) e.toMulEquiv

end HasFiniteMultiplicities

/-- Restriction along a surjective homomorphism does not change whether a representation has finite
multiplicities. -/
theorem hasFiniteMultiplicities_comp_iff_of_surjective {H : Type*} [Monoid H] {f : H →* G}
    (hf : Function.Surjective f) :
    HasFiniteMultiplicities (ρ.comp f) ↔ ρ.HasFiniteMultiplicities := by
  let e (S : Subrepresentation ρ) :=
    IntertwiningMap.resLinearEquivOfSurjective (ρ := S.toRepresentation) (σ := ρ) f hf
  refine ⟨fun h S hS ↦ ?_, fun h U hU ↦ ?_⟩
  · have := (f.isIrreducible_comp_surjective_iff hf S.toRepresentation).2 hS
    have := h.finiteDimensional (S.toRepresentation.comp f)
    exact (e S).symm.finiteDimensional
  · obtain ⟨S, rfl⟩ : ∃ S : Subrepresentation ρ, S.res f = U :=
      ⟨f.resSubrepresentationOrderIso ρ (hf.range_comp ρ).ge U,
        Subrepresentation.toSubmodule_injective (by simp)⟩
    rw [Subrepresentation.toRepresentation_res] at hU ⊢
    have := h S ((f.isIrreducible_comp_surjective_iff hf S.toRepresentation).1 hU)
    exact (e S).finiteDimensional

/-- A finite-dimensional representation has finite multiplicities. -/
theorem hasFiniteMultiplicities_of_finiteDimensional [FiniteDimensional k V] :
    ρ.HasFiniteMultiplicities :=
  fun _ _ ↦ inferInstance

end Representation
