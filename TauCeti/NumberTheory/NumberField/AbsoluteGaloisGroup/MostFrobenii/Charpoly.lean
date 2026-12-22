/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Characteristic polynomial and trace limits along most Frobenii

Let `F` be a field, `G_F = Field.absoluteGaloisGroup F`, and `K` a topological commutative ring.
Throughout this file, *fiberwise approximation at index `i` along `mostFrobeniiAt F (j x)`* of a
matrix map `ρ : H → Matrix n n K` (or a continuous representation `ρ : ContinuousRep H K M`) by a
polynomial family `P : FrobeniusDatum F → K[X]` means that for each neighborhood `U` of `0` in `K`,
eventually `((ρ z).charpoly - P y).coeff i ∈ U` along `mostFrobeniiAt F (j x)` for every `z : H`
with `j z = y.frob` (and likewise for `j'` where applicable).

When `j : H → G_F` sends neighborhoods of `x` to neighborhoods of `j x` and `ρ` is continuous at
`x`, fiberwise approximation at `i` implies `Tendsto (fun y ↦ (P y).coeff i) (mostFrobeniiAt F
(j x)) (𝓝 ((ρ x).charpoly.coeff i))` (`TauCeti.GaloisRep.tendsto_charpoly_coeff_mostFrobeniiAt`,
and `TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt` for `ContinuousRep`). When `K` is
Hausdorff, `mostFrobeniiAt F (j x)` is proper (`NeBot`, supplied over number fields by
`TauCeti.GaloisRep.instNeBotMostFrobeniiAt`), `j` and `j'` send neighborhoods of `x` and `x'` to
neighborhoods of `j x` and `j' x'`, and `j x = j' x'`, fiberwise approximation at every index `i`
gives equality of characteristic polynomials, while fiberwise approximation at the single trace
index gives equality of traces for equal-rank maps.

## Main results

* `TauCeti.GaloisRep.tendsto_charpoly_coeff_mostFrobeniiAt`,
  `TauCeti.ContinuousRep.tendsto_charpoly_coeff_mostFrobeniiAt`: convergence of `(P y).coeff i` to
  the `i`-th characteristic polynomial coefficient at `x` under the local neighborhood-image and
  fiberwise approximation hypotheses.
* `TauCeti.ContinuousRep.tendsto_neg_coeff_trace_mostFrobeniiAt`: convergence of
  `-(P y).coeff (Module.finrank K M - 1)` to `LinearMap.trace K M (ρ x)` for positive-rank modules
  under the local neighborhood-image and fiberwise approximation hypotheses at the trace index.
* `TauCeti.GaloisRep.charpoly_eq_of_mostFrobeniiAt_approx`,
  `TauCeti.ContinuousRep.charpoly_eq_of_mostFrobeniiAt_approx`: equality of characteristic
  polynomials at `j x = j' x'` under the neighborhood-image conditions for both `j` and `j'`,
  `NeBot (mostFrobeniiAt F (j x))`, and fiberwise approximation at each index `i`.
* `TauCeti.GaloisRep.trace_eq_of_mostFrobeniiAt_approx`,
  `TauCeti.ContinuousRep.trace_eq_of_mostFrobeniiAt_approx`: equality of traces for
  equal-rank maps at `j x = j' x'` under the neighborhood-image conditions for both `j` and `j'`,
  `NeBot (mostFrobeniiAt F (j x))`, and fiberwise approximation at the single trace index.

## Provenance

Adapted and generalized (from ultrametric group homomorphisms valued in an algebraic closure of
`ℚ_ℓ` to arbitrary topological commutative rings, localized filters, and basis-independent
`ContinuousRep`) from `New.GaloisRep.Attached.tendsto_charpoly_coeff` and
`New.GaloisRep.Attached.trace_eq` in
`grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain
open scoped Polynomial

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- If `j : H → G_F` sends neighborhoods of `x` to neighborhoods of `j x`, `ρ : H → Matrix n n K`
is continuous at `x`, and for each neighborhood `U` of `0` in `K` eventually
`((ρ z).charpoly - P y).coeff i ∈ U` along `mostFrobeniiAt F (j x)` for every `z : H` with
`j z = y.frob`, then `(P y).coeff i` tends to `(ρ x).charpoly.coeff i` along
`mostFrobeniiAt F (j x)`. -/
theorem tendsto_charpoly_coeff_mostFrobeniiAt {H K n : Type*} [TopologicalSpace H]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Fintype n] [DecidableEq n]
    {j : H → Field.absoluteGaloisGroup F} {x : H} (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {P : FrobeniusDatum F → K[X]} (i : ℕ)
    (h_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff i ∈ U) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) := by
  refine tendsto_mostFrobeniiAt_of_approx hj
    ((Matrix.continuous_charpoly_coeff i).continuousAt.comp hρ)
    (a := fun y ↦ (P y).coeff i) (fun U hU ↦ ?_)
  filter_upwards [h_approx U hU] with y hy z hzy
  simpa [Polynomial.coeff_sub] using hy z hzy

/-- Over a Hausdorff topological commutative ring `K`, if `mostFrobeniiAt F (j x)` is proper, `j`
and `j'` send neighborhoods of `x` and `x'` to neighborhoods of `j x` and `j' x'`, `ρ` and `σ` are
continuous at `x` and `x'`, `j x = j' x'`, and both satisfy fiberwise approximation by `P` at each
index `i` along the localized filter, then `(ρ x).charpoly = (σ x').charpoly`. -/
theorem charpoly_eq_of_mostFrobeniiAt_approx {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))]
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {σ : H' → Matrix n' n' K} (hσ : ContinuousAt σ x')
    {P : FrobeniusDatum F → K[X]}
    (hρ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff i ∈ U)
    (hσ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j' x'),
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y).coeff i ∈ U)
    (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦
    tendsto_nhds_unique (tendsto_charpoly_coeff_mostFrobeniiAt hj hρ i (hρ_approx i))
      (hxx' ▸ tendsto_charpoly_coeff_mostFrobeniiAt hj' hσ i (hσ_approx i))

/-- Over a Hausdorff topological commutative ring `K`, if `mostFrobeniiAt F (j x)` is proper, `j`
and `j'` send neighborhoods of `x` and `x'` to neighborhoods of `j x` and `j' x'`, `ρ` and `σ` are
continuous at `x` and `x'` on equal-rank index types, `j x = j' x'`, and both satisfy fiberwise
approximation by `P` at the trace index `Fintype.card n - 1`, then `(ρ x).trace = (σ x').trace`. -/
theorem trace_eq_of_mostFrobeniiAt_approx {H H' K n n' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (hcard : Fintype.card n = Fintype.card n')
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))]
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {ρ : H → Matrix n n K} (hρ : ContinuousAt ρ x)
    {σ : H' → Matrix n' n' K} (hσ : ContinuousAt σ x')
    {P : FrobeniusDatum F → K[X]}
    (hρ_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff (Fintype.card n - 1) ∈ U)
    (hσ_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j' x'),
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y).coeff (Fintype.card n - 1) ∈ U)
    (hxx' : j x = j' x') :
    (ρ x).trace = (σ x').trace := by
  by_cases hn : Nonempty n
  · have _ : Nonempty n' := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    have hcoeff : (ρ x).charpoly.coeff (Fintype.card n - 1) =
        (σ x').charpoly.coeff (Fintype.card n - 1) :=
      tendsto_nhds_unique (tendsto_charpoly_coeff_mostFrobeniiAt hj hρ _ hρ_approx)
        (hxx' ▸ tendsto_charpoly_coeff_mostFrobeniiAt hj' hσ _ hσ_approx)
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, ← hcard, hcoeff]
  · have _ : IsEmpty n := not_nonempty_iff.mp hn
    have _ : IsEmpty n' := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    simp [Matrix.trace]

end TauCeti.GaloisRep

namespace TauCeti.ContinuousRep

open GaloisRep

variable {F : Type*} [Field F]

/-- Basis-independent characteristic-polynomial coefficient convergence for a `ContinuousRep` on a
finite free module with its module topology, under the local neighborhood-image and fiberwise
approximation hypotheses along `mostFrobeniiAt F (j x)`. -/
theorem tendsto_charpoly_coeff_mostFrobeniiAt {H K M : Type*} [Monoid H] [TopologicalSpace H]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [TopologicalSpace M] [IsModuleTopology K M]
    (ρ : ContinuousRep H K M) {j : H → Field.absoluteGaloisGroup F} {x : H}
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) {P : FrobeniusDatum F → K[X]} (i : ℕ)
    (h_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff i ∈ U) :
    Tendsto (fun y : FrobeniusDatum F ↦ (P y).coeff i) (mostFrobeniiAt F (j x))
      (𝓝 ((ρ x).charpoly.coeff i)) := by
  refine tendsto_mostFrobeniiAt_of_approx hj (ρ.continuous_charpoly_coeff i).continuousAt
    (a := fun y ↦ (P y).coeff i) (fun U hU ↦ ?_)
  filter_upwards [h_approx U hU] with y hy z hzy
  simpa [Polynomial.coeff_sub] using hy z hzy

/-- Basis-independent trace convergence for a `ContinuousRep` on a positive-rank finite free module
with its module topology: fiberwise approximation of `(ρ z).charpoly` by `P y` at the trace index
`Module.finrank K M - 1` along `mostFrobeniiAt F (j x)` implies that
`-(P y).coeff (Module.finrank K M - 1)` tends to `LinearMap.trace K M (ρ x)`. -/
theorem tendsto_neg_coeff_trace_mostFrobeniiAt {H K M : Type*} [Monoid H] [TopologicalSpace H]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [TopologicalSpace M] [IsModuleTopology K M]
    (ρ : ContinuousRep H K M) {j : H → Field.absoluteGaloisGroup F} {x : H}
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) {P : FrobeniusDatum F → K[X]}
    (hdim : 0 < Module.finrank K M)
    (h_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff (Module.finrank K M - 1) ∈ U) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y).coeff (Module.finrank K M - 1))
      (mostFrobeniiAt F (j x)) (𝓝 (LinearMap.trace K M (ρ x))) := by
  by_cases hK : Subsingleton K
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp hK
  rw [LinearMap.trace_eq_neg_charpoly_nextCoeff,
    Polynomial.nextCoeff_of_natDegree_pos (by rw [(ρ x).charpoly_natDegree]; exact hdim),
    (ρ x).charpoly_natDegree]
  exact (ρ.tendsto_charpoly_coeff_mostFrobeniiAt hj (Module.finrank K M - 1) h_approx).neg

/-- Basis-independent characteristic-polynomial equality for two `ContinuousRep`s at `j x = j' x'`
over a Hausdorff topological commutative ring `K`, under the local neighborhood-image conditions
for `j` and `j'`, `NeBot (mostFrobeniiAt F (j x))`, and fiberwise approximation at each index `i`.
-/
theorem charpoly_eq_of_mostFrobeniiAt_approx {H H' K M N : Type*}
    [Monoid H] [TopologicalSpace H] [Monoid H'] [TopologicalSpace H']
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [TopologicalSpace M] [IsModuleTopology K M]
    [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N]
    [TopologicalSpace N] [IsModuleTopology K N]
    (ρ : ContinuousRep H K M) (σ : ContinuousRep H' K N)
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))]
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {P : FrobeniusDatum F → K[X]}
    (hρ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff i ∈ U)
    (hσ_approx : ∀ i : ℕ, ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j' x'),
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y).coeff i ∈ U)
    (hxx' : j x = j' x') :
    (ρ x).charpoly = (σ x').charpoly :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦
    tendsto_nhds_unique (ρ.tendsto_charpoly_coeff_mostFrobeniiAt hj i (hρ_approx i))
      (hxx' ▸ σ.tendsto_charpoly_coeff_mostFrobeniiAt hj' i (hσ_approx i))

/-- Basis-independent trace equality for two equal-rank `ContinuousRep`s at `j x = j' x'` over a
Hausdorff topological commutative ring `K`, under the local neighborhood-image conditions for `j`
and `j'`, `NeBot (mostFrobeniiAt F (j x))`, and fiberwise approximation at the single trace index
`Module.finrank K M - 1`. -/
theorem trace_eq_of_mostFrobeniiAt_approx {H H' K M N : Type*}
    [Monoid H] [TopologicalSpace H] [Monoid H'] [TopologicalSpace H']
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [TopologicalSpace M] [IsModuleTopology K M]
    [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N]
    [TopologicalSpace N] [IsModuleTopology K N]
    (ρ : ContinuousRep H K M) (σ : ContinuousRep H' K N)
    (hdim : Module.finrank K M = Module.finrank K N)
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))]
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) (hj' : ∀ s ∈ 𝓝 x', j' '' s ∈ 𝓝 (j' x'))
    {P : FrobeniusDatum F → K[X]}
    (hρ_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob → ((ρ z).charpoly - P y).coeff (Module.finrank K M - 1) ∈ U)
    (hσ_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j' x'),
      ∀ z : H', j' z = y.frob → ((σ z).charpoly - P y).coeff (Module.finrank K M - 1) ∈ U)
    (hxx' : j x = j' x') :
    LinearMap.trace K M (ρ x) = LinearMap.trace K N (σ x') := by
  classical
  by_cases hK : Subsingleton K
  · exact Subsingleton.elim _ _
  have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp hK
  let bM := Module.Free.chooseBasis K M
  let bN := Module.Free.chooseBasis K N
  have hcardM : Fintype.card (Module.Free.ChooseBasisIndex K M) = Module.finrank K M :=
    (Module.finrank_eq_card_basis bM).symm
  have hcardN : Fintype.card (Module.Free.ChooseBasisIndex K N) = Module.finrank K N :=
    (Module.finrank_eq_card_basis bN).symm
  rw [LinearMap.trace_eq_matrix_trace K bM, LinearMap.trace_eq_matrix_trace K bN]
  exact GaloisRep.trace_eq_of_mostFrobeniiAt_approx (hcardM.trans (hdim.trans hcardN.symm))
    hj hj' (ρ.continuous_toMatrix bM).continuousAt (σ.continuous_toMatrix bN).continuousAt
    (by simpa only [LinearMap.charpoly_toMatrix, hcardM] using hρ_approx)
    (by simpa only [LinearMap.charpoly_toMatrix, hcardM] using hσ_approx) hxx'

end TauCeti.ContinuousRep
