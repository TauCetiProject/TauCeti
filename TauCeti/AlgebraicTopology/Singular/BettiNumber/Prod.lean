/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# Betti numbers of a product

Over a field `k`, the Künneth theorem gives the Betti numbers of a product of two spaces:
`bₘ(X × Y; k) = ∑_{i + q = m} bᵢ(X; k) b_q(Y; k)` (`TauCeti.bettiNumber_prod`), provided the
homology of `X` and of `Y` is finite-dimensional in degrees up to `m`. The finiteness is needed
only in those degrees, because the count is read off the cardinal ranks
(`TopCat.rank_singularHomology_tensor`), which need no finiteness hypothesis.

## Main results

* `TauCeti.bettiNumber_prod`: the Künneth formula for Betti numbers over a field.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the Künneth formula).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

universe u

namespace TauCeti

variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}

/-- **The Künneth formula for Betti numbers.** Over a field `k`, if the homology of `X` and of `Y`
is finite-dimensional in degrees up to `m`, then `bₘ(X × Y; k) = ∑_{i + q = m} bᵢ(X; k) b_q(Y; k)`.
-/
theorem bettiNumber_prod
    (hX : ∀ d ≤ m, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj (TopCat.of X)))
    (hY : ∀ d ≤ m, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj (TopCat.of Y))) :
    bettiNumber k (X × Y) m =
      ∑ x ∈ Finset.antidiagonal m, bettiNumber k X x.1 * bettiNumber k Y x.2 := by
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) :=
    have := Module.Free.of_divisionRing k (𝟙_ (ModuleCat.{u} k))
    Module.Projective.of_free
  -- The left unitor `𝟙_ ⊗ 𝟙_ ≅ 𝟙_` of the coefficients; the monoidal unit of `ModuleCat k` is
  -- `ModuleCat.of k k`, and `X ⊗ Y` is `TopCat.of (X × Y)`, both by definition.
  have e : ((singularHomologyFunctor (ModuleCat.{u} k) m).obj (ModuleCat.of k k)).obj
        (TopCat.of (X × Y)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) m).obj
        (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).obj (TopCat.of X ⊗ TopCat.of Y) :=
    (((singularHomologyFunctor (ModuleCat.{u} k) m).mapIso (λ_ (𝟙_ (ModuleCat.{u} k)))).app _).symm
  rw [bettiNumber_def]
  refine finrank_eq_of_rank_eq ((e.toLinearEquiv.rank_eq.trans
    (TopCat.rank_singularHomology_tensor _ _ _ _ m)).trans ?_)
  push_cast
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx := Finset.mem_antidiagonal.1 hx
  have := hX x.1 (by omega)
  have := hY x.2 (by omega)
  exact congrArg₂ (· * ·) (bettiNumber_eq_rank k X x.1).symm (bettiNumber_eq_rank k Y x.2).symm

end TauCeti
