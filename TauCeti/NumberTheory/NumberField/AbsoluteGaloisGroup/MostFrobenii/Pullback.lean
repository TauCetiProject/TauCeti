/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Pullback of attached Galois representations along open embeddings

Let `E` and `F` be fields, `K` a topological field, and `ρ' : ContinuousRep G_E K M` a
finite-dimensional continuous representation attached (`TauCeti.ContinuousRep.IsAttached`) to a
polynomial system `P' : HeightOneSpectrum (𝓞 E) → K[X]` along `id`. Suppose `ι : H →ₜ* G_E` is a
continuous group homomorphism with normal range, `j : H → G_F` is an open map, `φ : G_E → G_F` is
an open embedding satisfying `φ (ι s) = j s` for all `s : H`, and
`π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F)` maps places of `E` to places of `F`.

* `Representation.isSemisimpleRepresentation_comp_of_normal_range` shows that pulling back a
  finite-dimensional semisimple representation along a group homomorphism with normal range
  preserves semisimplicity (combining Clifford restriction to the normal range with surjective
  pullback).
* `TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding` transports attachment along `ι`: if
  for most Frobenius data `y` over `F` and every `s : H` with `j s = y.frob`, there is a lifted
  Frobenius datum `x` over `E` with `π x.place = y.place`, `x.frob = ι s`, and
  `P' x.place = P y.place`, then `ρ'.res ι` is attached to `P` along `j`.
* `TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding_of_eventually` gives the variant where
  `P' x.place = P y.place` is deduced from an auxiliary predicate `Q'` holding for most Frobenius
  data over `E` (such as a base-change eigenform having Hecke polynomial `P' u`).

## Main results

* `Representation.isSemisimpleRepresentation_comp_of_normal_range`: pulling back a
  finite-dimensional semisimple representation along a homomorphism with normal range preserves
  semisimplicity.
* `TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding`: restricting an attached
  representation along a continuous homomorphism with normal range factoring through an open
  embedding preserves attachment.
* `TauCeti.ContinuousRep.IsAttached.res_of_isOpenEmbedding_of_eventually`: variant allowing an
  auxiliary `mostFrobenii E`-eventually valid predicate `Q'` to verify `P' x.place = P y.place`.

## Provenance

Adapted and generalized from `New.IsWeakBaseChange.attached_comp_stepKerInclusion` in
`src/Lib/GaloisRep/Main/OddRank.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace Representation

/-- Pulling back a finite-dimensional semisimple representation along a group homomorphism with
normal range preserves semisimplicity, in arbitrary characteristic. -/
theorem isSemisimpleRepresentation_comp_of_normal_range
    {k G H V : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]
    (ι : H →* G) [ι.range.Normal] :
    IsSemisimpleRepresentation (ρ.comp ι) := by
  have hsub := isSemisimpleRepresentation_comp_subtype ρ ι.range
  have hcomp : ρ.comp ι = (ρ.comp ι.range.subtype).comp ι.rangeRestrict := rfl
  rw [hcomp]
  exact (ι.rangeRestrict.isSemisimpleRepresentation_comp_surjective_iff
    ι.rangeRestrict_surjective _).mpr hsub

end Representation

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

variable {E F H K M : Type*} [Field E] [Field F] [Group H] [TopologicalSpace H]
  [Field K] [TopologicalSpace K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]

/-- **Pullback of an attached representation along an open embedding (with auxiliary predicate).**
Let `ρ'` on `G_E` be attached to `P'` along `id`, let `ι : H →ₜ* G_E` have normal range, let
`j : H → G_F` be an open map, and let `φ : G_E → G_F` be an open embedding with `φ (ι s) = j s`.
If a predicate `Q'` holds for most Frobenius data over `E`, and for most Frobenius data `y` over
`F` every `s : H` with `j s = y.frob` lifts to a Frobenius datum `x` over `E` with
`π x.place = y.place`, `x.frob = ι s`, and `Q' x → P' x.place = P y.place`, then `ρ'.res ι` is
attached to `P` along `j`. -/
theorem res_of_isOpenEmbedding_of_eventually
    {ρ' : ContinuousRep (Field.absoluteGaloisGroup E) K M}
    {P' : HeightOneSpectrum (𝓞 E) → K[X]} {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ' : ρ'.IsAttached P' id)
    (ι : H →ₜ* Field.absoluteGaloisGroup E) [(ι : H →* Field.absoluteGaloisGroup E).range.Normal]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {φ : Field.absoluteGaloisGroup E → Field.absoluteGaloisGroup F}
    (hφ : Topology.IsOpenEmbedding φ) (hφ_comp : ∀ s : H, φ (ι s) = j s)
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    {Q' : FrobeniusDatum E → Prop} (hQ' : ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, Q' x)
    (hlift : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ s : H, j s = y.frob →
      ∃ x : FrobeniusDatum E, π x.place = y.place ∧ x.frob = ι s ∧
        (Q' x → P' x.place = P y.place)) :
    (ρ'.res ι).IsAttached P j := by
  have : ρ'.toRepresentation.IsSemisimpleRepresentation := hρ'.isSemisimple
  refine ⟨?_, hj, fun U hU ↦ ?_⟩
  · rw [toRepresentation_res]
    exact Representation.isSemisimpleRepresentation_comp_of_normal_range
      ρ'.toRepresentation (ι : H →* Field.absoluteGaloisGroup E)
  · filter_upwards [hlift,
      eventually_mostFrobenii_of_isOpenEmbedding hφ π ((hρ'.eventually_coeff_mem hU).and hQ')]
      with y hy habove s hs i
    obtain ⟨x, hx_place, hx_frob, hx_P⟩ := hy s hs
    obtain ⟨hx_close, hx_Q'⟩ := habove x hx_place (by rw [hx_frob, hφ_comp, hs])
    rw [← hx_P hx_Q', res_apply, ← hx_frob]
    exact hx_close x.frob rfl i

/-- **Pullback of an attached representation along an open embedding.** Direct version of
`res_of_isOpenEmbedding_of_eventually` without an auxiliary predicate `Q'`: if for most Frobenius
data `y` over `F` every `s : H` with `j s = y.frob` lifts to a Frobenius datum `x` over `E` with
`π x.place = y.place`, `x.frob = ι s`, and `P' x.place = P y.place`, then `ρ'.res ι` is attached
to `P` along `j`. -/
theorem res_of_isOpenEmbedding
    {ρ' : ContinuousRep (Field.absoluteGaloisGroup E) K M}
    {P' : HeightOneSpectrum (𝓞 E) → K[X]} {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ' : ρ'.IsAttached P' id)
    (ι : H →ₜ* Field.absoluteGaloisGroup E) [(ι : H →* Field.absoluteGaloisGroup E).range.Normal]
    {j : H → Field.absoluteGaloisGroup F} (hj : IsOpenMap j)
    {φ : Field.absoluteGaloisGroup E → Field.absoluteGaloisGroup F}
    (hφ : Topology.IsOpenEmbedding φ) (hφ_comp : ∀ s : H, φ (ι s) = j s)
    (π : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F))
    (hlift : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ s : H, j s = y.frob →
      ∃ x : FrobeniusDatum E, π x.place = y.place ∧ x.frob = ι s ∧ P' x.place = P y.place) :
    (ρ'.res ι).IsAttached P j :=
  hρ'.res_of_isOpenEmbedding_of_eventually ι hj hφ hφ_comp π
    (Eventually.of_forall fun _ ↦ _root_.trivial)
    (hlift.mono fun _ hy s hs ↦
      let ⟨x, h₁, h₂, h₃⟩ := hy s hs
      ⟨x, h₁, h₂, fun _ ↦ h₃⟩)

end TauCeti.ContinuousRep.IsAttached
