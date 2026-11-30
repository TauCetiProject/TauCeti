/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev

/-!
# Density of most Frobenii and properness of the localized Frobenius filter

Let `F` be a number field and `G_F = Field.absoluteGaloisGroup F` with the Krull topology.
For any set of finite places of Dirichlet density one, the set of arithmetic Frobenius lifts is
dense in `G_F` (`TauCeti.GaloisRep.dense_frobeniusSet`). Applying this to the intersection of the
degree-one places (`TauCeti.hasDirichletDensity_compl_higherDegreePrimes`) with the complement of
any finite exceptional set shows that every nonempty open subset of `G_F` contains the geometric
Frobenius of a Frobenius datum (`IsOpen.exists_frobeniusDatum_mem`).

At the abstract level of `TauCeti.GaloisRep.mostFrobeniiOf`, this open-set hitting property implies
that any predicate holding for the Frobenius element along the filter holds on a dense subset
(`Filter.Eventually.dense_of_mostFrobeniiOf`). Specializing to `mostFrobenii F` yields
`Filter.Eventually.dense_of_mostFrobenii` and properness (`NeBot`) of the localized filter
`mostFrobeniiAt F g` (`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`).

## Main results

* `Filter.Eventually.dense_of_mostFrobeniiOf`: abstract density implication for
  `TauCeti.GaloisRep.mostFrobeniiOf`.
* `IsOpen.exists_frobeniusDatum_mem`: every nonempty open subset of `G_F` contains the geometric
  Frobenius of a `FrobeniusDatum F` avoiding any finite set of places.
* `Filter.Eventually.dense_of_mostFrobenii`: a property holding for most Frobenius data holds on a
  dense subset of `G_F`.
* `TauCeti.GaloisRep.instNeBotMostFrobeniiAt`, `TauCeti.GaloisRep.instNeBotMostFrobenii`: the
  filters `mostFrobeniiAt F g` and `mostFrobenii F` are proper (`NeBot`).

## References

* N. Chebotarev, *Die Bestimmung der Dichtigkeit einer Menge von Primzahlen, welche zu einer
  gegebenen Substitutionsklasse gehören*, Math. Ann. 95 (1926), 191–228.
* J. Neukirch, *Algebraic Number Theory* (1999), Chapter VII, §13.

## Provenance

Adapted from `New.chebotarev` (counterpart of `IsOpen.exists_frobeniusDatum_mem`),
`New.dense_of_mostFrobenii` (counterpart of `Filter.Eventually.dense_of_mostFrobenii`), and the
`NeBot (mostFrobeniiAt E g)` instance in
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/GaloisRep/Main/Defs.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter Topology NumberField IsDedekindDomain
open scoped Pointwise

/-- If every nonempty open set in `G` is hit by `frob x` for some `x : D` whose `place x` satisfies
any given cofinite predicate, then any property holding for `frob x` along
`TauCeti.GaloisRep.mostFrobeniiOf place frob` holds on a dense subset of `G`. -/
theorem Filter.Eventually.dense_of_mostFrobeniiOf {D P G : Type*} [TopologicalSpace G]
    {place : D → P} {frob : D → G}
    (h_hit : ∀ {O : Set G} {R : P → Prop}, IsOpen O → O.Nonempty →
      (∀ᶠ w in cofinite, R w) → ∃ x : D, R (place x) ∧ frob x ∈ O)
    {p : G → Prop} (h : ∀ᶠ x in TauCeti.GaloisRep.mostFrobeniiOf place frob, p (frob x)) :
    Dense {s : G | p s} := by
  refine dense_iff_inter_open.mpr fun V hV hV_ne ↦ ?_
  obtain ⟨O, hOV, hO, hO_ne, h_cof⟩ := TauCeti.GaloisRep.mem_mostFrobeniiOf.mp h V hV hV_ne
  obtain ⟨x, hx_good, hx_mem⟩ := h_hit hO hO_ne h_cof
  exact ⟨frob x, hOV hx_mem, hx_good x rfl hx_mem⟩

section NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **Chebotarev existence of Frobenius data in open sets.** Let `O ⊆ G_F` be a nonempty open set
and `P` a property holding for all but finitely many finite places of `F`. Then there is a
Frobenius datum `x : TauCeti.GaloisRep.FrobeniusDatum F` with `P x.place` and `x.frob ∈ O`. -/
theorem IsOpen.exists_frobeniusDatum_mem {O : Set (Field.absoluteGaloisGroup F)}
    (hO : IsOpen O) (hO_ne : O.Nonempty) {P : HeightOneSpectrum (𝓞 F) → Prop}
    (hP : ∀ᶠ w in cofinite, P w) :
    ∃ x : TauCeti.GaloisRep.FrobeniusDatum F, P x.place ∧ x.frob ∈ O := by
  have hP_dens : NumberField.Set.HasDirichletDensity {w | P w} 1 := by
    simpa using (NumberField.Set.hasDirichletDensity_of_finite (Filter.mem_cofinite.mp hP)).compl
  have h_dens : NumberField.Set.HasDirichletDensity
      ((TauCeti.higherDegreePrimes F)ᶜ ∩ {w | P w}) 1 :=
    TauCeti.hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one hP_dens
  obtain ⟨σ, hσ_inv, hσ_frob⟩ :=
    (TauCeti.GaloisRep.dense_frobeniusSet h_dens).inter_open_nonempty O⁻¹ hO.inv hO_ne.inv
  obtain ⟨w, ⟨hw_deg, hwP⟩, Q, hQ_max, hQ_under, hσ⟩ :=
    TauCeti.GaloisRep.mem_frobeniusSet.mp hσ_frob
  have hprime : (Nat.card (𝓞 F ⧸ w.asIdeal)).Prime := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact TauCeti.compl_higherDegreePrimes.subset hw_deg
  exact ⟨⟨w, hprime, Q, hQ_max, hQ_under, σ⁻¹, by simpa using hσ⟩, hwP, Set.mem_inv.mp hσ_inv⟩

/-- If a property holds for the Frobenius element of most Frobenius data over `F`, then it holds on
a dense subset of `Field.absoluteGaloisGroup F`. -/
theorem Filter.Eventually.dense_of_mostFrobenii {p : Field.absoluteGaloisGroup F → Prop}
    (h : ∀ᶠ x : TauCeti.GaloisRep.FrobeniusDatum F in TauCeti.GaloisRep.mostFrobenii F,
      p x.frob) :
    Dense {s : Field.absoluteGaloisGroup F | p s} := by
  rw [TauCeti.GaloisRep.mostFrobenii_def] at h
  exact h.dense_of_mostFrobeniiOf fun hO hO_ne hR ↦ hO.exists_frobeniusDatum_mem hO_ne hR

namespace TauCeti.GaloisRep

/-- The localized filter `mostFrobeniiAt F g` is proper (`NeBot`) for every `g ∈ G_F`. -/
instance instNeBotMostFrobeniiAt (g : Field.absoluteGaloisGroup F) :
    NeBot (mostFrobeniiAt F g) := by
  rw [mostFrobeniiAt_def]
  refine neBot_inf_comap_iff_map.mpr (inf_neBot_iff.mpr fun s h_most _ ↦ ?_)
  have h_ev : ∀ᶠ x : FrobeniusDatum F in mostFrobenii F, x.frob ∈ s := h_most
  exact h_ev.dense_of_mostFrobenii.inter_nhds_nonempty

/-- The filter `mostFrobenii F` is proper (`NeBot`). -/
instance instNeBotMostFrobenii : NeBot (mostFrobenii F) :=
  neBot_of_le (mostFrobeniiAt_le_mostFrobenii (1 : Field.absoluteGaloisGroup F))

end TauCeti.GaloisRep

end NumberField
