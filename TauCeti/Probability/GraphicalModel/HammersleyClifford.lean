/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Probability.GraphicalModel.Factorization
import TauCeti.Probability.MarkovRandomField.Count
import TauCeti.Probability.MarkovRandomField.HammersleyClifford

/-!
# The Hammersley–Clifford theorem for undirected graphical models

Let `p` be a law on finitely many variables with finite state spaces, indexed by the vertices of
a simple graph `G`. For every law, factorization over the complete sets of `G`
(`SimpleGraph.Factorizes`) implies the global Markov property, which implies the local one, which
implies the pairwise one. This file proves that for a *positive* law the chain closes: a positive
law that is pairwise Markov for `G` factorizes according to `G` (the Hammersley–Clifford theorem),
so the four properties are equivalent.

Without positivity the pairwise property does not imply factorization: Evans's Example 4.12 is
pairwise Markov but not locally Markov, hence does not factorize. Conversely, positivity alone
does not make a law Markov: on the four-cycle, the positive law with mass `2` on the two constant
configurations and `1` elsewhere is not pairwise Markov, and so does not factorize.

## Main statements

* `SimpleGraph.IsPairwiseMarkov.factorizes_of_pos`: the **Hammersley–Clifford theorem**, a positive
  pairwise Markov law factorizes over the complete sets.
* `SimpleGraph.markovProperties_tfae_of_pos`: for a positive law, factorization and the global,
  local and pairwise Markov properties are equivalent.
* `TauCeti.GraphicalModel.exists_isPairwiseMarkov_and_not_factorizes`: positivity cannot be
  dropped from the Hammersley–Clifford theorem.
* `TauCeti.GraphicalModel.not_isPairwiseMarkov_cycleGraph_four`: a positive law on the four-cycle
  that is not pairwise Markov.

## Implementation notes

The Hammersley–Clifford theorem is assembled from three results proved elsewhere. Pearl–Paz
(`SimpleGraph.IsPairwiseMarkov.isGlobalMarkov_of_pos`) upgrades the pairwise property of a
positive law to the global one, which gives the local one. For counting reference measures the
local property is the full-conditional Markov property of
`TauCeti.Probability.MarkovRandomField.Basic`
(`SimpleGraph.IsLocalMarkov.isMarkovRandomField`), and Besag's form of the Hammersley–Clifford
theorem (`TauCeti.isMarkovRandomField_iff_factorization`), proved by Möbius inversion of the
logarithm of the law around a reference configuration, gives the clique factorization. For a
positive law on finite state spaces the normalizers it needs are positive finite margins.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Theorem 4.11, the summary after it, and Example 4.12.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.1, Theorem 3.9.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §3.
-/

public section

noncomputable section

open Finset MeasureTheory TauCeti TauCeti.GraphicalModel
open scoped NNReal ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}

/-- **The Hammersley–Clifford theorem.** A positive law that is pairwise Markov for `G`
factorizes according to `G`: it is a product, over the complete sets `C` of `G`, of nonnegative
functions of the variables in `C`. -/
theorem IsPairwiseMarkov.factorizes_of_pos (h : G.IsPairwiseMarkov p) (hp : ∀ x, 0 < p x) :
    G.Factorizes p := by
  classical
  let : ∀ v, MeasurableSpace (X v) := fun _ => ⊤
  have : ∀ v, MeasurableSingletonClass (X v) := fun _ =>
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  -- The counting normalizer at `v` is the margin on the other variables, which is positive and
  -- finite.
  have hZ : ∀ v x, siteNormalizer (fun _ => Measure.count) p v x ≠ 0 ∧
      siteNormalizer (fun _ => Measure.count) p v x ≠ ∞ := fun v x => by
    rw [siteNormalizer_count_eq_margin]
    exact ⟨ENNReal.coe_ne_zero.2 ((hp x).trans_le le_margin).ne', ENNReal.coe_ne_top⟩
  obtain ⟨ψ, -, hψ, hprod⟩ := (isMarkovRandomField_iff_factorization _ G (fun x => (hp x).ne')
    hZ).1 (h.isGlobalMarkov_of_pos hp).isLocalMarkov.isMarkovRandomField
  -- `convert` only reconciles the decidability instances of the clique filter, which the two
  -- statements infer in different contexts.
  exact factorizes_def.2 ⟨ψ, hψ, fun x => by convert hprod x⟩

/-- For a positive law, factorization according to `G` and the global, local and pairwise Markov
properties for `G` are equivalent. -/
theorem markovProperties_tfae_of_pos [DecidableRel G.Adj] (hp : ∀ x, 0 < p x) :
    [G.Factorizes p, G.IsGlobalMarkov p, G.IsLocalMarkov p, G.IsPairwiseMarkov p].TFAE := by
  tfae_have 1 → 2 := Factorizes.isGlobalMarkov
  tfae_have 2 → 3 := IsGlobalMarkov.isLocalMarkov
  tfae_have 3 → 4 := IsLocalMarkov.isPairwiseMarkov
  tfae_have 4 → 1 := fun h => h.factorizes_of_pos hp
  tfae_finish

end SimpleGraph

namespace TauCeti.GraphicalModel

/-- Positivity cannot be dropped from the Hammersley–Clifford theorem: Evans's Example 4.12
(`TauCeti.GraphicalModel.exists_isPairwiseMarkov_and_not_isLocalMarkov`) is pairwise Markov but
not locally Markov, so it does not factorize. -/
theorem exists_isPairwiseMarkov_and_not_factorizes :
    ∃ (G : SimpleGraph (Fin 4)) (p : (Fin 4 → Bool) → ℝ≥0),
      G.IsPairwiseMarkov p ∧ ¬G.Factorizes p := by
  obtain ⟨G, _, p, hpair, hloc⟩ := exists_isPairwiseMarkov_and_not_isLocalMarkov
  exact ⟨G, p, hpair, fun h => hloc h.isGlobalMarkov.isLocalMarkov⟩

/-- On the four-cycle `0 – 1 – 2 – 3 – 0` with binary variables, the positive law with mass `2`
on the two constant configurations and `1` on the other fourteen is not pairwise Markov: given
`x 1 = x 3 = false`, the masses of the four values of `(x 0, x 2)` are `2, 1, 1, 1`, which is not
a product, so `{0} ⊥ {2} | {1, 3}` fails. By `SimpleGraph.markovProperties_tfae_of_pos` it is
neither locally nor globally Markov and does not factorize. -/
theorem not_isPairwiseMarkov_cycleGraph_four :
    ¬(SimpleGraph.cycleGraph 4).IsPairwiseMarkov
      (fun x : Fin 4 → Bool => (((if ∀ i, x i = x 0 then 2 else 1 : ℕ)) : ℝ≥0)) := by
  intro h
  -- At the configuration `0000`: `p(x_{1,3}) p(x) = 5 · 2`, but
  -- `p(x_{0,1,3}) p(x_{1,2,3}) = 3 · 3`.
  have := condIndep_iff.1
    (SimpleGraph.isPairwiseMarkov_def.1 h (show (0 : Fin 4) ≠ 2 by decide) (by decide))
    fun _ => false
  simp only [margin_def, ← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_inj] at this
  exact absurd this (by decide)

end TauCeti.GraphicalModel
