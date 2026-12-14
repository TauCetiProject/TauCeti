/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Character.Charpoly.Ultrametric
import TauCeti.RepresentationTheory.Semisimple.CharacterCancellation
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Cancelling character strings from attached Galois representations

Let `F` be a field and `K` a topological field. This file studies attached continuous
representations (`TauCeti.ContinuousRep.IsAttached`) whose Frobenius characteristic polynomials
carry linear factors `∏ l, (X - C (cᵢ l w))` with convergent roots (in particular, roots coming
from continuous characters `ψᵢ l : G_F →* Kˣ`).

* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq_of_tendsto` proves over any Hausdorff
  topological field `K` (without assuming `P` is monic) that if `ρ` and `σ` are attached through
  `j` and `j'` to `w ↦ P w * ∏ l, (X - C (c₀ l w))` and `w ↦ P w * ∏ l, (X - C (c₁ l w))`, where
  along `mostFrobeniiAt F (j x)` (`j x = j' x'`) the roots `cᵢ l y.place` converge to `aᵢ l`, then
  `(ρ x).charpoly * ∏ l, (X - C (a₁ l)) = (σ x').charpoly * ∏ l, (X - C (a₀ l))`.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq_of_tendsto` and
  `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_tendsto` read off the resulting trace
  identities by comparing next coefficients.
* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq`,
  `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq`, and
  `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod` specialize these pointwise
  identities to roots agreeing along `mostFrobeniiAt F (j x)` with continuous characters `ψᵢ`.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod` cancels
  disjoint character strings `ψ₀`, `ψ₁` over a characteristic-zero ultrametric normed field `K`
  (again without assuming `P` is monic), producing a subrepresentation of `ρ₀` of dimension
  `Module.finrank K M - Fintype.card ι₀` attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq_of_tendsto`: pointwise cross-product
  identity for characteristic polynomials of two attached representations with convergent roots.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq_of_tendsto`: trace identity
  `tr (ρ x) - ∑ l, a₀ l = tr (σ x') - ∑ l, a₁ l` from convergent roots.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_tendsto`: specialization to `ι₁ = Empty`,
  giving `tr (r x') = tr (ρ x) - ∑ l, a l`.
* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq`,
  `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq`,
  `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod`: continuous-character
  specializations.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod`: existence of
  a subrepresentation of `ρ₀` of dimension `Module.finrank K M - Fintype.card ι₀` attached to `P`
  when two attached representations carry disjoint character strings.

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.tendsto_trace_sub`,
`New.GaloisRep.Attached.of_trace_sub`, and `New.GaloisRep.Attached.exists_attached_of_mul_prod` in
`src/Lib/GaloisRep/Main/AllRanks.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

private theorem tendsto_of_eventually_eq_character {F K ι : Type*} [Field F] [Monoid K]
    [TopologicalSpace K] {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ} {g : Field.absoluteGaloisGroup F}
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F g, ∀ l : ι, c l y.place = (ψ l y.frob : K))
    (l : ι) :
    Tendsto (fun y : FrobeniusDatum F ↦ c l y.place) (mostFrobeniiAt F g) (𝓝 (ψ l g : K)) :=
  ((hψ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt g)).congr'
    (hc.mono fun _ hy ↦ (hy l).symm)

private theorem nextCoeff_charpoly_mul_prod_X_sub_C {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] (f : V →ₗ[K] V) (a : ι → K) :
    (f.charpoly * ∏ l : ι, (X - C (a l))).nextCoeff = -LinearMap.trace K V f - ∑ l : ι, a l := by
  rw [f.charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    Polynomial.prod_X_sub_C_nextCoeff, LinearMap.trace_eq_neg_charpoly_nextCoeff, neg_neg]
  ring

section Topological

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]
  [IsModuleTopology K N]

/-- Pointwise cross-product identity for two representations attached through `j` and `j'` to a
common polynomial system `P` (not necessarily monic) multiplied by linear factors whose roots
`c₀ l y.place` and `c₁ l y.place` converge along `mostFrobeniiAt F (j x)` to `a₀ l` and `a₁ l`. -/
theorem charpoly_mul_prod_eq_of_tendsto {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ l : ι₀,
      Tendsto (fun y : FrobeniusDatum F ↦ c₀ l y.place) (mostFrobeniiAt F (j x)) (𝓝 (a₀ l)))
    (hc₁ : ∀ l : ι₁,
      Tendsto (fun y : FrobeniusDatum F ↦ c₁ l y.place) (mostFrobeniiAt F (j x)) (𝓝 (a₁ l))) :
    (ρ x).charpoly * ∏ l : ι₁, (X - C (a₁ l)) =
      (σ x').charpoly * ∏ l : ι₀, (X - C (a₀ l)) := by
  ext i
  have hL := Polynomial.tendsto_coeff_mul (i := i) (fun k _ ↦ hρ.tendsto_charpoly_coeff x k)
    (fun k _ ↦ ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ k).tendsto _).comp
      (tendsto_pi_nhds.mpr hc₁))
  have hR := Polynomial.tendsto_coeff_mul (i := i) (fun k _ ↦ hxx' ▸ hσ.tendsto_charpoly_coeff x' k)
    (fun k _ ↦ ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ k).tendsto _).comp
      (tendsto_pi_nhds.mpr hc₀))
  exact tendsto_nhds_unique_of_forall hL hR fun y ↦ by rw [mul_right_comm]

/-- Pointwise trace identity for two representations attached through `j` and `j'` to a common
polynomial system `P` (not necessarily monic) multiplied by linear factors with convergent roots
`c₀ → a₀` and `c₁ → a₁` along `mostFrobeniiAt F (j x)`. -/
theorem trace_sub_sum_eq_of_tendsto {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ l : ι₀,
      Tendsto (fun y : FrobeniusDatum F ↦ c₀ l y.place) (mostFrobeniiAt F (j x)) (𝓝 (a₀ l)))
    (hc₁ : ∀ l : ι₁,
      Tendsto (fun y : FrobeniusDatum F ↦ c₁ l y.place) (mostFrobeniiAt F (j x)) (𝓝 (a₁ l))) :
    LinearMap.trace K M (ρ x) - ∑ l : ι₀, a₀ l =
      LinearMap.trace K N (σ x') - ∑ l : ι₁, a₁ l := by
  have hnext := congrArg Polynomial.nextCoeff (charpoly_mul_prod_eq_of_tendsto hρ hσ hxx' hc₀ hc₁)
  rw [nextCoeff_charpoly_mul_prod_X_sub_C (ρ x) a₁,
    nextCoeff_charpoly_mul_prod_X_sub_C (σ x') a₀] at hnext
  linear_combination -hnext

/-- Specialization of `trace_sub_sum_eq_of_tendsto` to `ι₁ = Empty`: if `r` is attached to `P`
through `j'` and `ρ` is attached to `w ↦ P w * ∏ l, (X - C (c l w))` through `j` with `c l → a l`
along `mostFrobeniiAt F (j x)`, then `tr (r x') = tr (ρ x) - ∑ l, a l`. -/
theorem trace_eq_sub_sum_of_tendsto {ι : Type*} [Fintype ι]
    {r : ContinuousRep H' K N} {ρ : ContinuousRep H K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c : ι → HeightOneSpectrum (𝓞 F) → K} {a : ι → K}
    (hr : r.IsAttached P j')
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) j)
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc : ∀ l : ι,
      Tendsto (fun y : FrobeniusDatum F ↦ c l y.place) (mostFrobeniiAt F (j x)) (𝓝 (a l))) :
    LinearMap.trace K N (r x') = LinearMap.trace K M (ρ x) - ∑ l : ι, a l := by
  have hr' : r.IsAttached (fun w ↦ P w * ∏ l : Empty, (X - C (l.elim : K))) j' := by
    simpa using hr
  have h := trace_sub_sum_eq_of_tendsto (c₁ := fun (l : Empty) _ ↦ l.elim)
    (a₁ := fun (l : Empty) ↦ l.elim) hρ hr' hxx' hc (fun l ↦ l.elim)
  simpa using h.symm

/-- Pointwise cross-product identity for two representations attached through `j` and `j'` to a
common polynomial system `P` (not necessarily monic) multiplied by character strings `ψ₀` and `ψ₁`:
at any `x : H` and `x' : H'` with `j x = j' x'` and `NeBot (mostFrobeniiAt F (j x))`,
`(ρ x).charpoly * ∏ l, (X - C (ψ₁ l (j x))) = (σ x').charpoly * ∏ l, (X - C (ψ₀ l (j x)))`. -/
theorem charpoly_mul_prod_eq {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    (ρ x).charpoly * ∏ l : ι₁, (X - C (ψ₁ l (j x) : K)) =
      (σ x').charpoly * ∏ l : ι₀, (X - C (ψ₀ l (j x) : K)) :=
  charpoly_mul_prod_eq_of_tendsto hρ hσ hxx'
    (tendsto_of_eventually_eq_character hψ₀ hc₀)
    (tendsto_of_eventually_eq_character hψ₁ hc₁)

/-- Pointwise trace identity for two representations attached through `j` and `j'` to a common
polynomial system `P` (not necessarily monic) multiplied by character strings `ψ₀` and `ψ₁`. -/
theorem trace_sub_sum_eq {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    LinearMap.trace K M (ρ x) - ∑ l : ι₀, (ψ₀ l (j x) : K) =
      LinearMap.trace K N (σ x') - ∑ l : ι₁, (ψ₁ l (j x) : K) :=
  trace_sub_sum_eq_of_tendsto hρ hσ hxx'
    (tendsto_of_eventually_eq_character hψ₀ hc₀)
    (tendsto_of_eventually_eq_character hψ₁ hc₁)

/-- If `r` is attached to `P` through `j'` and `ρ` is attached to
`w ↦ P w * ∏ l, (X - C (c l w))` through `j` over a Hausdorff topological field `K`, where along
`mostFrobeniiAt F (j x)` (`j x = j' x'`) we have `c l y.place = ψ l y.frob` for continuous
characters `ψ`, then `tr (r x') = tr (ρ x) - ∑ l, ψ l (j x)`. -/
theorem trace_eq_sub_sum_of_mul_prod {ι : Type*} [Fintype ι]
    {r : ContinuousRep H' K N} {ρ : ContinuousRep H K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ}
    (hr : r.IsAttached P j')
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) j)
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι, c l y.place = (ψ l y.frob : K)) :
    LinearMap.trace K N (r x') = LinearMap.trace K M (ρ x) - ∑ l : ι, (ψ l (j x) : K) :=
  trace_eq_sub_sum_of_tendsto hr hρ hxx'
    (tendsto_of_eventually_eq_character hψ hc)

end Topological

section Normed

variable {F K M M₁ : Type*} [Field F] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [TopologicalSpace M₁]
  [IsModuleTopology K M₁]

/-- **Cancelling disjoint character strings from attached representations.** If `ρ₀` and `ρ₁` are
attached to `w ↦ P w * ∏ l, (X - C (cᵢ l w))` over a characteristic-zero ultrametric normed field
`K`, where along `mostFrobenii F` we have `cᵢ l y.place = ψᵢ l y.frob` for disjoint strings of
continuous characters `ψ₀`, `ψ₁`, then `ρ₀` has a subrepresentation of dimension
`Module.finrank K M - Fintype.card ι₀` attached to `P`. -/
theorem exists_subrepresentation_isAttached_of_mul_prod {ι₀ ι₁ : Type*}
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [CharZero K] [IsUltrametricDist K]
    [Fintype ι₀] [Fintype ι₁]
    {ρ₀ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) K M₁}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ₀ : ρ₀.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) id)
    (hρ₁ : ρ₁.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) id)
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    (hne : ∀ l₀ l₁, ψ₀ l₀ ≠ ψ₁ l₁)
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    ∃ σ : Subrepresentation ρ₀.toRepresentation,
      Module.finrank K σ.toSubmodule = Module.finrank K M - Fintype.card ι₀ ∧
      (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).IsAttached P id := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  have hchar : ∀ g : Field.absoluteGaloisGroup F,
      ρ₀.toRepresentation.character g - ∑ l : ι₀, (ψ₀ l g : K) =
        ρ₁.toRepresentation.character g - ∑ l : ι₁, (ψ₁ l g : K) := fun g ↦ by
    simpa only [Representation.character, ContinuousRep.coe_toRepresentation, id_eq] using
      trace_sub_sum_eq hρ₀ hρ₁ hψ₀ hψ₁ (x := g) (x' := g) rfl
        (mostFrobeniiAt_le_mostFrobenii g hc₀) (mostFrobeniiAt_le_mostFrobenii g hc₁)
  obtain ⟨σ, hσ_ss, hσ_dim, hσ_char⟩ :=
    Representation.exists_subrepresentation_character_eq_sub_sum hne hchar
  obtain ⟨-, -, hρ₀_approx⟩ := isAttached_iff_supNorm_le.mp hρ₀
  refine ⟨σ, by omega, isAttached_iff_supNorm_le.mpr ⟨?_, IsOpenMap.id, fun η hη ↦ ?_⟩⟩
  · simpa only [ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using hσ_ss
  · filter_upwards [hρ₀_approx η hη, hc₀] with y hy hcy x hx
    subst hx
    have hprod : ∏ l : ι₀, (X - C (c₀ l y.place)) = ∏ l : ι₀, (X - C (ψ₀ l y.frob : K)) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [hcy l]
    refine Polynomial.supNorm_le_iff.mpr fun i ↦ by
      simpa only [← ContinuousRep.coe_toRepresentation,
        ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using
        Representation.norm_coeff_charpoly_sub_le_of_character_eq_sub_sum
          ρ₀.toRepresentation σ.toRepresentation hσ_char (fun j ↦ by
            simpa only [ContinuousRep.coe_toRepresentation, ← hprod] using
              Polynomial.supNorm_le_iff.mp (hy y.frob rfl) j) i

end Normed

end TauCeti.ContinuousRep.IsAttached
