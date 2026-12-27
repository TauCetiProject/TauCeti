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
import TauCeti.Probability.RandomWalk.Group.FundamentalInequality
import TauCeti.Probability.RandomWalk.Group.KarlssonLedrappier
import TauCeti.Probability.RandomWalk.Group.TailEntropy
import TauCeti.Topology.MapClusterPt

/-!
# Zero speed, zero entropy and the Liouville property

Let `P` be a finite generating family of a group `G`, with word length `|·|`, and let `μ` be a
probability measure on `G` with finite first moment `∫ |g| dμ < ∞`, the step law of an irreducible
random walk `(Xₙ)` on `G`. Four conditions express that the walk does not spread:

* its speed `l = lim E|Xₙ| / n` for the word length is `0`;
* its Avez entropy `h = lim H(Xₙ) / n` is `0`;
* its tail σ-algebra is trivial: every tail event has probability `0` or `1`;
* it has the Liouville property: every bounded harmonic function is constant.

Each condition implies the next. The fundamental inequality `h ≤ l v`, with `v` the volume growth
exponent of `P`, gives `h = 0` when `l = 0`; the entropy criterion for the tail says that the tail
is trivial when `h = 0`; and for an irreducible chain a trivial tail makes bounded harmonic
functions constant. If the step law is symmetric, `μ {g⁻¹} = μ {g}`, then the theorem of Karlsson
and Ledrappier closes the circle: a symmetric walk with the Liouville property has speed `0`. So for
symmetric walks the four conditions are equivalent, and so are their negations, among them positive
speed and the existence of a nonconstant bounded harmonic function.

Symmetry and irreducibility are both needed for the equivalence. On `ℤ` the nearest-neighbour walk
that steps to the right with probability `p`, where `0 < p < 1` and `p ≠ 1 / 2`, has the Liouville
property and positive speed. The walk that never moves, on a nontrivial group, has speed `0`, but
every function is harmonic for it. Both are worked out in
`TauCeti.Examples.Probability.RandomWalk.Group.ZeroSpeed`.

## Main results

* `MeasureTheory.Measure.hasLiouvilleProperty_of_isIrreducible_of_avezEntropy_eq_zero`: on a
  countable left-cancellative monoid, an irreducible walk with Avez entropy `0` has the Liouville
  property.
* `Group.Generators.hasLiouvilleProperty_of_walkSpeed_eq_zero`: an irreducible walk with finite
  first moment and speed `0` has the Liouville property.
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

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability Filter Topology

/-- **Zero entropy gives the Liouville property.** On a countable discrete left-cancellative monoid,
if the random walk with step law `μ` is irreducible and the Avez entropy of `μ` is `0`, then every
bounded harmonic function of the walk is constant. No moment assumption is made. -/
theorem MeasureTheory.Measure.hasLiouvilleProperty_of_isIrreducible_of_avezEntropy_eq_zero
    {M : Type*} [Monoid M] [IsLeftCancelMul M] [Countable M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : Measure M) [IsProbabilityMeasure μ]
    [(multiplicativeWalk μ).IsIrreducible count] (h : μ.avezEntropy = 0) :
    (multiplicativeWalk μ).HasLiouvilleProperty :=
  Kernel.hasLiouvilleProperty_of_pathTail_trivial 1 fun _ hA ↦
    markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ 1 h hA

namespace Group.Generators

variable {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι)
  [MeasurableSpace G] [MeasurableSingletonClass G]
  (μ : Measure G) [IsProbabilityMeasure μ] [(multiplicativeWalk μ).IsIrreducible count]

/-- **Zero speed gives the Liouville property.** Let `P` be a finite generating family of a group
and `μ` a step law whose word length is integrable. If the random walk with step law `μ` is
irreducible and its speed for the word length is `0`, then every bounded harmonic function of the
walk is constant. -/
theorem hasLiouvilleProperty_of_walkSpeed_eq_zero
    (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ)
    (hl : μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) = 0) :
    (multiplicativeWalk μ).HasLiouvilleProperty := by
  have : IsMulFG G := P.fg
  have : Countable G := IsMulFG.countable G
  exact hasLiouvilleProperty_of_isIrreducible_of_avezEntropy_eq_zero μ
    (P.avezEntropy_eq_zero_of_walkSpeed_eq_zero μ hint hl)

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
  set ℓ : G → ℝ := fun g ↦ (P.wordLength g : ℝ)
  have hℓ0 (g : G) : 0 ≤ ℓ g := Nat.cast_nonneg _
  -- Each implication is the contrapositive of one between the four degenerate conditions.
  tfae_have 2 → 1 := fun h ↦ (walkSpeed_nonneg hℓ0).lt_of_ne' fun hl ↦
    h.ne' (P.avezEntropy_eq_zero_of_walkSpeed_eq_zero μ hint hl)
  tfae_have 3 → 2 := by
    rintro ⟨A, hA, h0, h1⟩
    exact pos_iff_ne_zero.2 fun h ↦
      (markovChainLaw_eq_zero_or_one_of_avezEntropy_eq_zero μ x h hA).elim h0 h1
  tfae_have 4 → 3 := by
    contrapose!
    exact fun h ↦ Kernel.hasLiouvilleProperty_of_pathTail_trivial x fun A hA ↦
      or_iff_not_imp_left.2 (h A hA)
  tfae_have 1 → 4 := by
    intro hl hL
    have hmul (g h : G) : ℓ (g * h) ≤ ℓ g + ℓ h := by
      simp only [ℓ]
      exact_mod_cast P.wordLength_mul_le g h
    have : μ.IsInvInvariant := ⟨ext_of_singleton fun g ↦ by
      rw [Measure.inv_apply, Set.inv_singleton, hsymm]⟩
    -- By Karlsson and Ledrappier `0` is a limit point of `E|Xₙ| / n`, which tends to the speed.
    have hcl := mapClusterPt_zero_integral_div_of_liouville μ hmul (by simp [ℓ]) hint
      fun u hub hu ↦ Kernel.hasLiouvilleProperty_iff.1 hL u .of_discrete hub
        (Kernel.isHarmonic_iff.2 fun y ↦ by
          rw [multiplicativeWalk_apply, integral_map (by fun_prop)
            Measurable.of_discrete.aestronglyMeasurable, hu y])
    have hlim := tendsto_integral_div_walkSpeed Measurable.of_discrete hℓ0 hmul hint
    exact hl.ne (hlim.mapClusterPt_iff_eq.1 hcl)
  tfae_finish

end Group.Generators
