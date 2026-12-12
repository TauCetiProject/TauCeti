/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Character.Charpoly
import TauCeti.RepresentationTheory.Semisimple.CharacterCancellation

/-!
# Cancelling character strings from attached Galois representations

Let `F` be a field and `K` a topological field. This file studies attached continuous
representations (`TauCeti.ContinuousRep.IsAttached`) whose Frobenius characteristic polynomials
carry linear factors coming from continuous characters `ψᵢ l : G_F →* Kˣ`.

* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff` shows over any `T₁` topological field
  `K` that if `ρ` is attached to `P` through `j` and `P y.place` is monic along
  `mostFrobeniiAt F (j x)`, then `-(P y.place).nextCoeff` converges along `mostFrobeniiAt F (j x)`
  to `LinearMap.trace K M (ρ x)`.
* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq` proves over any Hausdorff topological
  field `K` (without assuming `P` is monic) that if `ρ` and `σ` are attached through `j` and `j'`
  to `w ↦ P w * ∏ l, (X - C (c₀ l w))` and `w ↦ P w * ∏ l, (X - C (c₁ l w))`, where along
  `mostFrobeniiAt F (j x)` (`j x = j' x'`) the roots `cᵢ l y.place` agree with continuous
  characters `ψᵢ l y.frob`, then the cross-products of characteristic polynomials agree:
  `(ρ x).charpoly * ∏ l, (X - C (ψ₁ l (j x))) = (σ x').charpoly * ∏ l, (X - C (ψ₀ l (j x)))`.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq` and
  `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod` read off the resulting trace
  identities by comparing next coefficients.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod` cancels
  disjoint character strings `ψ₀`, `ψ₁` over a characteristic-zero ultrametric normed field `K`
  (again without assuming `P` is monic), producing a subrepresentation of `ρ₀` of dimension
  `Module.finrank K M - Fintype.card ι₀` attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff`: convergence of
  `-(P y.place).nextCoeff` to `tr (ρ x)` for an attached representation over a `T₁` field.
* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq`: pointwise cross-product identity
  for characteristic polynomials of two representations attached to common factor `P` times
  character strings.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq`: trace identity
  `tr (ρ x) - ∑ l, ψ₀ l (j x) = tr (σ x') - ∑ l, ψ₁ l (j x)`.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod`: specialization to `ι₁ = Empty`,
  giving `tr (r x') = tr (ρ x) - ∑ l, ψ l (j x)` for any representation `r` attached to `P`.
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

section Topological

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]

private theorem tendsto_coeff_mul {α : Type*} {l : Filter α} {A B : α → K[X]} {p q : K[X]}
    (hA : ∀ i : ℕ, Tendsto (fun y ↦ (A y).coeff i) l (𝓝 (p.coeff i)))
    (hB : ∀ i : ℕ, Tendsto (fun y ↦ (B y).coeff i) l (𝓝 (q.coeff i))) (i : ℕ) :
    Tendsto (fun y ↦ (A y * B y).coeff i) l (𝓝 ((p * q).coeff i)) := by
  simp only [Polynomial.coeff_mul]
  exact tendsto_finsetSum _ fun kl _ ↦ (hA kl.1).mul (hB kl.2)

private theorem tendsto_coeff_prod_X_sub_C {α ι : Type*} {l : Filter α} {s : Finset ι}
    {c : ι → α → K} {a : ι → K} (hc : ∀ k ∈ s, Tendsto (c k) l (𝓝 (a k))) (i : ℕ) :
    Tendsto (fun y ↦ (∏ k ∈ s, (X - C (c k y))).coeff i) l
      (𝓝 ((∏ k ∈ s, (X - C (a k))).coeff i)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simpa using tendsto_const_nhds
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    refine tendsto_coeff_mul (fun j ↦ ?_) (ih fun m hm ↦ hc m (Finset.mem_insert_of_mem hm)) i
    cases j with
    | zero => simpa using (hc k (Finset.mem_insert_self k s)).neg
    | succ j => simpa using tendsto_const_nhds

/-- If `ρ` is attached to `P` through `j` over a `T₁` topological field `K` and `P y.place` is
monic along `mostFrobeniiAt F (j x)`, then `-(P y.place).nextCoeff` converges along
`mostFrobeniiAt F (j x)` to `LinearMap.trace K M (ρ x)`. -/
theorem tendsto_neg_nextCoeff [T1Space K]
    {ρ : ContinuousRep H K M} {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F}
    (hρ : ρ.IsAttached P j) (x : H)
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), (P y.place).Monic) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y.place).nextCoeff) (mostFrobeniiAt F (j x))
      (𝓝 (LinearMap.trace K M (ρ x))) := by
  set d := Module.finrank K M
  have hge : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), d ≤ (P y.place).natDegree := by
    have hcoeff : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), (P y.place).coeff d ≠ 0 := by
      have hlim := hρ.tendsto_charpoly_coeff x d
      have h1 : (ρ x).charpoly.coeff d = 1 := by
        simpa [d, ← LinearMap.charpoly_natDegree (ρ x)] using (ρ x).charpoly_monic.coeff_natDegree
      rw [h1] at hlim
      exact hlim.eventually (isOpen_compl_singleton.mem_nhds one_ne_zero)
    exact hcoeff.mono fun _ hy ↦ Polynomial.le_natDegree_of_ne_zero hy
  have hle : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), (P y.place).natDegree ≤ d := by
    have hmem : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), ∃ z : H, j z = y.frob :=
      ((tendsto_frob_mostFrobeniiAt (j x)).eventually
        (hρ.isOpenMap.image_mem_nhds univ_mem)).mono fun _ ⟨z, _, hz⟩ ↦ ⟨z, hz⟩
    have hdiff : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
        ∀ z : H, j z = y.frob → ∀ i : ℕ, ((ρ z).charpoly - P y.place).coeff i ≠ -1 :=
      mostFrobeniiAt_le_mostFrobenii (j x) <|
        hρ.eventually_coeff_mem (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr one_ne_zero).symm)
    filter_upwards [hP_monic, hmem, hdiff] with y hmon ⟨z, hz⟩ hne
    by_contra hgt
    push Not at hgt
    have h0 : ((ρ z).charpoly - P y.place).coeff (P y.place).natDegree = -1 := by
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt ((ρ z).charpoly_natDegree.trans_lt hgt),
        hmon.coeff_natDegree]
    exact hne z hz (P y.place).natDegree h0
  have hdeg : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x), (P y.place).natDegree = d :=
    (hge.and hle).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h2 h1
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free K M).mp hd0
    have htr : LinearMap.trace K M (ρ x) = 0 := by simp [Subsingleton.elim (ρ x) 0]
    rw [htr]
    exact tendsto_const_nhds.congr' (hdeg.mono fun _ hy ↦ by simp [Polynomial.nextCoeff, hy, hd0])
  · have hlim := (hρ.tendsto_charpoly_coeff x (d - 1)).neg
    have htr : -((ρ x).charpoly.coeff (d - 1)) = LinearMap.trace K M (ρ x) := by
      rw [LinearMap.trace_eq_neg_charpoly_nextCoeff,
        Polynomial.nextCoeff_of_natDegree_pos (by rw [LinearMap.charpoly_natDegree]; exact hd_pos),
        LinearMap.charpoly_natDegree]
    rw [htr] at hlim
    exact hlim.congr' (hdeg.mono fun _ hy ↦ by
      dsimp only
      rw [Polynomial.nextCoeff_of_natDegree_pos (hy.symm ▸ hd_pos), hy])

variable [T2Space K] [IsModuleTopology K N]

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
      (σ x').charpoly * ∏ l : ι₀, (X - C (ψ₀ l (j x) : K)) := by
  have hc₀_lim : ∀ l ∈ (Finset.univ : Finset ι₀),
      Tendsto (fun y : FrobeniusDatum F ↦ c₀ l y.place) (mostFrobeniiAt F (j x))
        (𝓝 (ψ₀ l (j x) : K)) := fun l _ ↦
    ((hψ₀ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt (j x))).congr'
      (hc₀.mono fun _ hy ↦ (hy l).symm)
  have hc₁_lim : ∀ l ∈ (Finset.univ : Finset ι₁),
      Tendsto (fun y : FrobeniusDatum F ↦ c₁ l y.place) (mostFrobeniiAt F (j x))
        (𝓝 (ψ₁ l (j x) : K)) := fun l _ ↦
    ((hψ₁ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt (j x))).congr'
      (hc₁.mono fun _ hy ↦ (hy l).symm)
  ext i
  have hL := tendsto_coeff_mul (hρ.tendsto_charpoly_coeff x)
    (tendsto_coeff_prod_X_sub_C hc₁_lim) i
  have hR := tendsto_coeff_mul (hxx' ▸ hσ.tendsto_charpoly_coeff x')
    (tendsto_coeff_prod_X_sub_C hc₀_lim) i
  have hEq : (fun y : FrobeniusDatum F ↦
      ((P y.place * ∏ l : ι₀, (X - C (c₀ l y.place))) *
        ∏ l : ι₁, (X - C (c₁ l y.place))).coeff i) =
      (fun y : FrobeniusDatum F ↦
      ((P y.place * ∏ l : ι₁, (X - C (c₁ l y.place))) *
        ∏ l : ι₀, (X - C (c₀ l y.place))).coeff i) := by
    ext y; rw [mul_right_comm]
  exact tendsto_nhds_unique (hEq ▸ hL) hR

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
      LinearMap.trace K N (σ x') - ∑ l : ι₁, (ψ₁ l (j x) : K) := by
  have hcp := charpoly_mul_prod_eq hρ hσ hψ₀ hψ₁ hxx' hc₀ hc₁
  have hnext := congrArg Polynomial.nextCoeff hcp
  rw [(ρ x).charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    (σ x').charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    Polynomial.prod_X_sub_C_nextCoeff, Polynomial.prod_X_sub_C_nextCoeff] at hnext
  have htrρ : (ρ x).charpoly.nextCoeff = -LinearMap.trace K M (ρ x) := by
    rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, neg_neg]
  have htrσ : (σ x').charpoly.nextCoeff = -LinearMap.trace K N (σ x') := by
    rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, neg_neg]
  rw [htrρ, htrσ] at hnext
  linear_combination -hnext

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
    LinearMap.trace K N (r x') = LinearMap.trace K M (ρ x) - ∑ l : ι, (ψ l (j x) : K) := by
  have hr' : r.IsAttached (fun w ↦ P w * ∏ l : Empty, (X - C (l.elim : K))) j' := by
    simpa using hr
  have h := trace_sub_sum_eq (c₁ := fun (l : Empty) _ ↦ l.elim)
    (ψ₁ := fun (l : Empty) ↦ l.elim) hρ hr' hψ (fun l ↦ l.elim) hxx' hc
    (Eventually.of_forall fun _ l ↦ l.elim)
  simpa using h.symm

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
        ρ₁.toRepresentation.character g - ∑ l : ι₁, (ψ₁ l g : K) := fun g ↦
    trace_sub_sum_eq hρ₀ hρ₁ hψ₀ hψ₁ (x := g) (x' := g) rfl
      (mostFrobeniiAt_le_mostFrobenii g hc₀) (mostFrobeniiAt_le_mostFrobenii g hc₁)
  obtain ⟨σ, hσ_ss, hσ_dim, hσ_char⟩ :=
    Representation.exists_subrepresentation_character_eq_sub_sum hne hchar
  obtain ⟨-, -, hρ₀_approx⟩ := isAttached_iff_supNorm_le.mp hρ₀
  refine ⟨σ, by omega, isAttached_iff_supNorm_le.mpr ⟨?_, IsOpenMap.id, fun η hη ↦ ?_⟩⟩
  · simpa only [ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using hσ_ss
  · filter_upwards [hρ₀_approx η hη, hc₀] with y hy hcy x hx
    subst hx
    have hcp := Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum (ρ := ρ₀.toRepresentation)
      (σ := (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).toRepresentation)
      (ψ := fun l ↦ (Units.coeHom K).comp (ψ₀ l)) (fun g ↦ by
        rw [ρ₀.toRepresentation_subrepresentation_toSubmodule σ]
        simpa [Representation.character] using hσ_char g) y.frob
    simp only [ContinuousRep.coe_toRepresentation, MonoidHom.comp_apply, Units.coeHom_apply] at hcp
    have hprod : ∏ l : ι₀, (X - C (c₀ l y.place)) = ∏ l : ι₀, (X - C (ψ₀ l y.frob : K)) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [hcy l]
    refine Polynomial.supNorm_le_iff.mpr fun i ↦
      Polynomial.Monic.norm_coeff_le_of_mul (q := ∏ l : ι₀, (X - C (ψ₀ l y.frob : K)))
        (Polynomial.monic_prod_X_sub_C _ _) (fun j ↦ ?_) i
    rw [sub_mul, ← hcp, ← hprod]
    exact Polynomial.supNorm_le_iff.mp (hy y.frob rfl) j

end Normed

end TauCeti.ContinuousRep.IsAttached
