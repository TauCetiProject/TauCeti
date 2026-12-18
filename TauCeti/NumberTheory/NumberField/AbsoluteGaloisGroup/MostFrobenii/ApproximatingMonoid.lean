/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.Topology.Algebra.ApproximatingMonoid
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Continuous.LimitOfTraces
import TauCeti.Topology.Algebra.ApproximatingMonoid.Charpoly

/-!
# Attached Galois representations from approximating monoids

Let `F` be a field and `K` an algebraically closed characteristic-zero uniform topological field.
Suppose `N ≤ K × ((Σ η, ι η) → K)` is an approximating monoid along a nontrivial filter `l`
(`Submonoid.IsApproximating`), and `r i` are continuous representations of
`G_F = Field.absoluteGaloisGroup F` on `n → K` (`Nonempty n`) whose Frobenius characteristic
polynomials equal `Q i y.place` along `mostFrobenii F`.

Given a system of polynomials `P : HeightOneSpectrum (𝓞 F) → K[X]` and a complete subset `L ⊆ K`
such that along `mostFrobenii F`:

* `(P y.place).natDegree ≤ Fintype.card n`,
* `-(P y.place).coeff (Fintype.card n - 1) ∈ L`, and
* `(-(P y.place).coeff j, fun i ↦ -(Q i y.place).coeff j) ∈ N` for every `j ≤ Fintype.card n`,

`TauCeti.ContinuousRep.exists_isAttached_of_isApproximating` produces a continuous semisimple
representation `ρ` of `G_F` on `n → K` attached to `P` along `id` such that
`(ρ.toRepresentation.character g, fun i ↦ (r i).toRepresentation.character g) ∈ N` for every
`g : G_F`. The representation is constructed by
`TauCeti.exists_continuous_isSemisimpleRepresentation_of_tendsto_character` from the
trace-coefficient filters `(mostFrobeniiAt F g).map d`, and Frobenius characteristic polynomial
approximation follows from
`Submonoid.IsApproximating.eventually_coeff_charpoly_sub_mem_of_neg_mem_end`.

## Main results

* `TauCeti.ContinuousRep.exists_isAttached_of_isApproximating`: existence of an attached
  continuous representation of `G_F` on `n → K` whose trace pairs with a family `r` lie in an
  approximating monoid `N`.

## Provenance

Adapted and generalized from `New.GaloisRep.exists_attached_of_isApproximatingMonoid` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

/-- **Attached representations from an approximating monoid.** Let `N` be an approximating monoid
along a nontrivial filter `l` over an algebraically closed characteristic-zero uniform topological
field `K`, and let `r i` be continuous representations of `G_F = Field.absoluteGaloisGroup F` on
`n → K` (`Nonempty n`) whose Frobenius characteristic polynomials equal `Q i y.place` along
`mostFrobenii F`. If `P` has `natDegree ≤ Fintype.card n`, negated trace coefficient in a complete
set `L ⊆ K`, and negated coefficient pairs `(-(P y.place).coeff j, fun i ↦ -(Q i y.place).coeff j)`
in `N` along `mostFrobenii F` for all `j ≤ Fintype.card n`, then some continuous representation `ρ`
of `G_F` on `n → K` is attached to `P` along `id` with
`(ρ.toRepresentation.character g, fun i ↦ (r i).toRepresentation.character g) ∈ N` for all `g`. -/
theorem exists_isAttached_of_isApproximating
    {F K n Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)]
    [Field F] [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [Field K] [UniformSpace K] [IsUniformAddGroup K] [IsTopologicalRing K] [T2Space K]
    [IsAlgClosed K] [CharZero K]
    [Fintype n] [Nonempty n]
    {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} [l.NeBot] {c : ∀ η, ι η → K}
    (hN : N.IsApproximating l c)
    {r : (Σ η, ι η) → ContinuousRep (Field.absoluteGaloisGroup F) K (n → K)}
    {Q : (Σ η, ι η) → HeightOneSpectrum (𝓞 F) → K[X]}
    (hr_frob : ∀ i, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (r i y.frob).charpoly = Q i y.place)
    {L : Set K} (hL : IsComplete L)
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hP_deg : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).natDegree ≤ Fintype.card n)
    (hP_L : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      -(P y.place).coeff (Fintype.card n - 1) ∈ L)
    (hPQ_mem : ∀ j ≤ Fintype.card n, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (-(P y.place).coeff j, fun i ↦ -(Q i y.place).coeff j) ∈ N) :
    ∃ ρ : ContinuousRep (Field.absoluteGaloisGroup F) K (n → K),
      ρ.IsAttached P id ∧
      ∀ g : Field.absoluteGaloisGroup F,
        (ρ.toRepresentation.character g, fun i ↦ (r i).toRepresentation.character g) ∈ N := by
  classical
  let d (y : FrobeniusDatum F) : K × ((Σ η, ι η) → K) :=
    (-(P y.place).coeff (Fintype.card n - 1), fun i ↦ -(Q i y.place).coeff (Fintype.card n - 1))
  let ℱ (g : Field.absoluteGaloisGroup F) := (mostFrobeniiAt F g).map d
  have : ∀ g, (ℱ g).NeBot := fun _ ↦ map_neBot
  have h_tendsto (g : Field.absoluteGaloisGroup F) (i : Σ η, ι η) :
      Tendsto (fun p ↦ p.snd i) (ℱ g) (𝓝 ((r i).toRepresentation.character g)) := by
    have htr : Tendsto (fun y : FrobeniusDatum F ↦ (r i).toRepresentation.character y.frob)
        (mostFrobeniiAt F g) (𝓝 ((r i).toRepresentation.character g)) :=
      (r i).continuous_trace_apply.continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt g)
    refine tendsto_map' (htr.congr' ?_)
    filter_upwards [mostFrobeniiAt_le_mostFrobenii g (hr_frob i)] with y hy
    simpa only [Representation.character, ContinuousRep.coe_toRepresentation, Function.comp_apply,
      d, ← hy, Module.finrank_fintype_fun_eq_card] using
      LinearMap.trace_eq_neg_charpoly_coeff_finrank_sub_one
        (by rw [Module.finrank_fintype_fun_eq_card]; exact Fintype.card_pos) (r i y.frob)
  obtain ⟨ρ_rep, hρ_ss, hρ_cont, hρ_mem⟩ :=
    exists_continuous_isSemisimpleRepresentation_of_tendsto_character hN ℱ
      (fun g ↦ mostFrobeniiAt_le_mostFrobenii g (hPQ_mem (Fintype.card n - 1) (Nat.sub_le _ _)))
      hL (fun g ↦ mostFrobeniiAt_le_mostFrobenii g hP_L)
      (r := fun i ↦ (r i).toRepresentation) (fun i ↦ (r i).continuous_trace_apply) h_tendsto
  have hρ_trace (g : Field.absoluteGaloisGroup F) :
      (LinearMap.trace K (n → K) (ρ_rep g),
        fun i ↦ LinearMap.trace K (n → K) ((r i).toRepresentation g)) ∈ N := by
    simpa only [Representation.character] using hρ_mem g
  have hr_frob' (i : Σ η, ι η) :
      ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
        ((r i).toRepresentation y.frob).charpoly = Q i y.place :=
    (hr_frob i).mono fun y hy ↦ by
      simpa only [ContinuousRep.coe_toRepresentation] using hy
  refine ⟨⟨ρ_rep, hρ_cont⟩, ⟨hρ_ss, IsOpenMap.id, fun U hU ↦ ?_⟩, hρ_mem⟩
  exact (hN.eventually_coeff_charpoly_sub_mem_of_neg_mem_end (R := ρ_rep)
    (r := fun i ↦ (r i).toRepresentation) (f := FrobeniusDatum.frob) hρ_trace
    (fun k _ ↦ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)).isUnit)
    hr_frob' hP_deg hPQ_mem hU).mono fun y hy x hx j ↦ by
    subst hx
    simpa only [ContinuousRep.coe_mk] using hy j

end TauCeti.ContinuousRep
