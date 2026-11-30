/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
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

Specializing the abstract density implication `Filter.Eventually.dense_of_mostFrobeniiOf` from
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic` to `mostFrobenii F` yields
`Filter.Eventually.dense_of_mostFrobenii` and properness (`NeBot`) of the localized filter
`mostFrobeniiAt F g` (`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`).

## Main results

* `IsOpen.exists_frobeniusDatum_mem`: every nonempty open subset of `G_F` contains the geometric
  Frobenius of a `FrobeniusDatum F` avoiding any finite set of places.
* `Filter.Eventually.dense_of_mostFrobenii`: a property holding for most Frobenius data holds on a
  dense subset of `G_F`.
* `TauCeti.GaloisRep.instNeBotMostFrobeniiAt`, `TauCeti.GaloisRep.instNeBotMostFrobenii`: the
  filters `mostFrobeniiAt F g` and `mostFrobenii F` are proper (`NeBot`).
* `TauCeti.GaloisRep.eq_of_mostFrobenii_approx`: uniqueness of limits for two locally continuous
  maps approximating the same place-indexed family along `mostFrobenii F`.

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

/-- Over a number field `F`, two maps into a Hausdorff topological additive group that are
continuous at `x` and `x'` and approximate the same place-indexed family `a` in every neighborhood
of `0` along `mostFrobenii F` agree whenever `j x = j' x'` and `j`, `j'` send neighborhoods of
`x`, `x'` to neighborhoods of `j x`, `j' x'`. -/
theorem eq_of_mostFrobenii_approx {H H' α : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [AddGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α] [T2Space α]
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x))
    (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {c : H → α} (hc : ContinuousAt c x) {c' : H' → α} (hc' : ContinuousAt c' x')
    {a : HeightOneSpectrum (𝓞 F) → α}
    (h : ∀ U ∈ 𝓝 (0 : α), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H, j z = y.frob → c z - a y.place ∈ U)
    (h' : ∀ U ∈ 𝓝 (0 : α), ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ z : H', j' z = y.frob → c' z - a y.place ∈ U)
    (hxx' : j x = j' x') : c x = c' x' :=
  tendsto_nhds_unique (tendsto_mostFrobeniiAt_of_approx hj hc h)
    (hxx' ▸ tendsto_mostFrobeniiAt_of_approx hj' hc' h')

end TauCeti.GaloisRep
