/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.DiagonalRep

/-!
# Conjugate self-dual representations with a twist

Let `G` be a group with a topology and an automorphism `c` (for example, conjugation by a lift of
complex conjugation), `K` a commutative semiring with a topology, `χ : G →* K` a character, `ι` a
finite index type, and `t ∈ ℕ`. A representation `R : G →* Matrix ι ι K` is **conjugate self-dual
with twist `t`** if it is continuous, the trace form `(X, Y) ↦ tr (X Y)` (`TauCeti.traceBilinForm`)
is nondegenerate on the `K`-span of `R(G)`, and `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)` for all `g`,
where `t - 1` is read as `0` when `t = 0` (natural subtraction).

## Main definitions

* `TauCeti.ConjSelfDual.IsConjSelfDual`: conjugate self-duality with twist `t`.

## Main results

* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep`: over a commutative ring with no zero divisors
  and continuous multiplication, if `χ` is continuous, `χ(g^c) = χ(g)`, and the powers `χ ^ e`
  for `e < t` are pairwise distinct, then `MonoidHom.diagonalRep χ t = ⊕_{e < t} χ ^ e` is
  conjugate self-dual with twist `t`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207:
  `src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`
  (`New.Selmer.IsConjSelfDual`), generalized here to an arbitrary group, automorphism and
  character.
-/

public section

namespace TauCeti.ConjSelfDual

variable {G K : Type*} {t : ℕ}

/-- A representation `R : G →* Matrix ι ι K` is **conjugate self-dual with twist `t`** (relative to
the automorphism `c` and the character `χ`) if it is continuous, the trace form
`TauCeti.traceBilinForm` is nondegenerate on the span of its image, and
`tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
structure IsConjSelfDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [CommSemiring K] [TopologicalSpace G] [TopologicalSpace K]
    (c : G ≃* G) (χ : G →* K) (t : ℕ) (R : G →* Matrix ι ι K) : Prop where
  /-- The matrix representation `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form `TauCeti.traceBilinForm` is nondegenerate on the `K`-span of `R(G)`. -/
  nondegenerate : ((TauCeti.traceBilinForm K ι).restrict
    (Submodule.span K (Set.range R))).Nondegenerate
  /-- Twisted conjugate self-duality on traces: `tr R(g^c) = χ(g)^(t - 1) * tr R(g⁻¹)`. -/
  trace_conj : ∀ g, (R (c g)).trace = χ g ^ (t - 1) * (R g⁻¹).trace

/-- Over a commutative ring with no zero divisors and continuous multiplication, the direct sum of
the first `t` powers of a continuous, conjugation-invariant character is conjugate self-dual when
those powers are distinct. -/
theorem isConjSelfDual_diagonalRep [Group G] [CommRing K] [NoZeroDivisors K]
    [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K]
    (c : G ≃* G) (χ : G →* K)
    (hcont : Continuous χ) (hc : ∀ g, χ (c g) = χ g)
    (hχ : Function.Injective fun e : Fin t => χ ^ (e : ℕ)) :
    IsConjSelfDual c χ t (χ.diagonalRep t) where
  continuous := χ.continuous_diagonalRep hcont
  nondegenerate := χ.traceBilinForm_restrict_span_range_diagonalRep_nondegenerate hχ
  trace_conj := fun g => χ.trace_diagonalRep_eq_pow_mul_trace_inv_of_apply_eq (hc g)

end TauCeti.ConjSelfDual
