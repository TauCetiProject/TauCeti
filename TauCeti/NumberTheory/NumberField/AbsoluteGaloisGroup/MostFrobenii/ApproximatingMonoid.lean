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
* `TauCeti.ContinuousRep.exists_isAttached_of_mem_closure_span`: if a nonzero function `f` is a
  uniform limit of combinations of functions `s` with representations `r s` on `n → K`, operators
  that do not increase sup norms have the negated coefficients of `P` and of the Frobenius
  polynomials of the `r s` as eigenvalues on `f` and the `s`, and `P` has degree at most
  `Fintype.card n` and negated trace coefficient in a complete set, then a representation is
  attached to `P`.

## Provenance

Adapted and generalized from `New.GaloisRep.exists_attached_of_isApproximatingMonoid` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
`TauCeti.ContinuousRep.exists_isAttached_of_mem_closure_span` is adapted from the first half of
`New.GaloisRep.exists_attached_and_isCompatibleAt_of_mem_uniformClosure` in the same file of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6`.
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

/-- **Attached representations of uniform limits.** Let `f ≠ 0` be a function `Z → K`, `K` an
algebraically closed normed field of characteristic zero, in the uniform closure of the span of a
set `S` of functions. Let each `s ∈ S` carry a continuous representation `r s` of
`G_F = Field.absoluteGaloisGroup F` on `n → K` with Frobenius characteristic polynomials `Q s`
along `mostFrobenii F`. Suppose that, for `j ≤ Fintype.card n` and along `mostFrobenii F`, some
operator that does not increase sup norms has `f` and every `s ∈ S` as eigenvectors, with
eigenvalues the negated coefficients of degree `j` of `P` and of the `Q s`. If `P` has
`natDegree ≤ Fintype.card n` and negated trace coefficient in a complete set `L`, then there are
`y i ∈ S` and a monoid `N` approximating along `atTop` that contains the eigenvalue pairs of `f`
and the `y i` for every operator that does not increase sup norms, and a continuous representation
`ρ` attached to `P` whose trace pairs with the `r (y i)` lie in `N`. -/
theorem exists_isAttached_of_mem_closure_span {F K Z n : Type*} [Field F]
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [NormedField K] [IsAlgClosed K] [CharZero K] [Fintype n] [Nonempty n]
    {S : Set (Z → K)} {f : Z → K} (hf₀ : f ≠ 0)
    (hf : UniformFun.ofFun f ∈
      closure (UniformFun.ofFun '' (Submodule.span K S : Set (Z → K))))
    (r : S → ContinuousRep (Field.absoluteGaloisGroup F) K (n → K))
    (Q : S → HeightOneSpectrum (𝓞 F) → K[X])
    (hr_frob : ∀ s, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (r s y.frob).charpoly = Q s y.place)
    {L : Set K} (hL : IsComplete L) {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hP_deg : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).natDegree ≤ Fintype.card n)
    (hP_L : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      -(P y.place).coeff (Fintype.card n - 1) ∈ L)
    (hT : ∀ j ≤ Fintype.card n, ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∃ T : (Z → K) →ₗ[K] Z → K, (∀ (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T h x‖ ≤ C) ∧
        T f = -(P y.place).coeff j • f ∧ ∀ s : S, T s = -(Q s y.place).coeff j • (s : Z → K)) :
    ∃ (k : ℕ → ℕ) (c : ∀ m, Fin (k m) → K) (y : (Σ m, Fin (k m)) → S)
      (N : Submonoid (K × ((Σ m, Fin (k m)) → K))), N.IsApproximating atTop c ∧
      (∀ (T : (Z → K) →ₗ[K] Z → K) (t : K) (φ : (Σ m, Fin (k m)) → K),
        (∀ (h : Z → K) (C : ℝ), (∀ x, ‖h x‖ ≤ C) → ∀ x, ‖T h x‖ ≤ C) →
        T f = t • f → (∀ i, T (y i) = φ i • (y i : Z → K)) → (t, φ) ∈ N) ∧
      ∃ ρ : ContinuousRep (Field.absoluteGaloisGroup F) K (n → K), ρ.IsAttached P id ∧
        ∀ g, (ρ.toRepresentation.character g,
          fun i ↦ (r (y i)).toRepresentation.character g) ∈ N := by
  obtain ⟨k, c, y, N, hyS, hN, hmem⟩ := exists_isApproximating_of_mem_closure_span hf₀ hf
  let y' : (Σ m, Fin (k m)) → S := fun i ↦ ⟨y i, hyS i⟩
  obtain ⟨ρ, hρ, hρN⟩ := exists_isAttached_of_isApproximating hN (r := fun i ↦ r (y' i))
    (Q := fun i ↦ Q (y' i)) (fun i ↦ hr_frob (y' i)) hL hP_deg hP_L fun j hj ↦
      (hT j hj).mono fun _ ⟨T, hT, hTf, hTs⟩ ↦ hmem T _ _ hT hTf fun i ↦ hTs (y' i)
  exact ⟨k, c, y', N, hN, hmem, ρ, hρ, hρN⟩

end TauCeti.ContinuousRep
