/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Group.WordMetric
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.GroupTheory.Finiteness
import TauCeti.InformationTheory.PartitionEntropy.WordLength
import TauCeti.Probability.RandomWalk.Group.KarlssonLedrappier
import TauCeti.Probability.RandomWalk.Group.Liouville

/-!
# Zero speed, zero entropy and the Liouville property

Let `P` be a finite generating family of a group `G`, with word length `|·|`, and let `μ` be a
probability measure on `G` with finite first moment `∫ |g| dμ < ∞`, the step law of an irreducible
random walk `(Xₙ)` on `G`. Four conditions express that the walk does not spread:

* its speed `l = lim E|Xₙ| / n` for the word length is `0`;
* its Avez entropy `h = lim H(Xₙ) / n` is `0`;
* its tail σ-algebra is trivial: every tail event has probability `0` or `1`;
* it has the Liouville property: every bounded harmonic function is constant.

The last three are equivalent by the theorem of Kaimanovich, Vershik and Derriennic
(`TauCeti.Probability.RandomWalk.Group.Liouville`), since a finite first moment gives the step law
finite entropy. The fundamental inequality `h ≤ l v`, with `v` the volume growth exponent of `P`,
gives `h = 0` when `l = 0`. If the step law is symmetric, `μ {g⁻¹} = μ {g}`, then the theorem of
Karlsson and Ledrappier closes the circle: a symmetric walk with the Liouville property has speed
`0`. So for symmetric walks the four conditions are equivalent, and so are their negations, among
them positive speed and the existence of a nonconstant bounded harmonic function.

Symmetry and irreducibility are both needed for the equivalence. On `ℤ` the nearest-neighbour walk
that steps to the right with probability `p`, where `0 < p < 1` and `p ≠ 1 / 2`, has the Liouville
property and positive speed. The walk that never moves, on a nontrivial group, has speed `0`, but
every function is harmonic for it. Both are worked out in
`TauCeti.Examples.Probability.RandomWalk.Group.ZeroSpeed`.

## Main results

* `Group.Generators.tfae_walkSpeed_pos_of_symmetric`: for a symmetric irreducible walk with finite
  first moment, positive speed, positive Avez entropy, a nontrivial tail and the failure of the
  Liouville property are equivalent.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 14.1, p. 470, stated there for the simple random walk on a Cayley graph; Theorem 14.20,
  p. 481; and Proposition 14.22, pp. 482–483.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
* A. Karlsson and F. Ledrappier, Linear drift and Poisson boundary for random walks, *Pure Appl.
  Math. Q.* 3 (2007), 1027–1036.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
  [MeasurableSpace G] [MeasurableSingletonClass G]
  (μ : Measure G) [IsProbabilityMeasure μ] [(multiplicativeWalk μ).IsIrreducible count]

/-- **Speed, entropy, tail and bounded harmonic functions of a symmetric random walk.** Let `P` be a
finite generating family of a group and `μ` a symmetric step law, `μ {g⁻¹} = μ {g}`, whose word
length is integrable. If the random walk with step law `μ` is irreducible, then for every start `x`
the following are equivalent: the speed for the word length is positive; the Avez entropy is
positive; some tail event has probability neither `0` nor `1` for the walk started at `x`; some
bounded harmonic function of the walk is not constant. -/
theorem tfae_walkSpeed_pos_of_symmetric [MeasurableMul₂ G] (hsymm : ∀ g : G, μ {g⁻¹} = μ {g})
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ) (x : G) :
    List.TFAE
      [0 < μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)),
        0 < μ.avezEntropy,
        ∃ A : Set (ℕ → G), MeasurableSet[pathTail G] A ∧
          markovChainLaw (dirac x) (multiplicativeWalk μ) A ≠ 0 ∧
            markovChainLaw (dirac x) (multiplicativeWalk μ) A ≠ 1,
        ¬ (multiplicativeWalk μ).HasLiouvilleProperty] := by
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  have hH := P.countablePartitionEntropy_ne_top_of_integrable_wordLength μ hint
  tfae_have 2 → 1 := fun h ↦ (walkSpeed_nonneg fun _ ↦ Nat.cast_nonneg _).lt_of_ne' fun hl ↦
    h.ne' (P.avezEntropy_eq_zero_of_walkSpeed_eq_zero μ hint hl)
  tfae_have 2 ↔ 3 := by
    rw [pos_iff_ne_zero, ne_eq,
      ← forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero μ x hH]
    simp only [not_forall, not_or, exists_prop, ne_eq]
  tfae_have 2 ↔ 4 := by
    rw [pos_iff_ne_zero, ne_eq,
      hasLiouvilleProperty_multiplicativeWalk_iff_avezEntropy_eq_zero μ hH]
  tfae_have 1 → 4 := fun hl hL ↦ hl.ne' <|
    walkSpeed_eq_zero_of_hasLiouvilleProperty μ hsymm
      (fun g h ↦ by exact_mod_cast P.wordLength_mul_le g h) (by simp) hint hL
  tfae_finish

end Group.Generators
