/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MobiusChains
import TauCeti.Data.Finset.Powerset
import TauCeti.Order.WithBotTop

/-!
# Philip Hall's theorem for order complexes

The order complex `Δ(P)` of a poset `P` has the nonempty finite chains of `P` as its faces. For
finite `P`, its reduced Euler characteristic counts the chains of `P` with signs, the empty chain
being the empty face. Philip Hall's theorem expresses the Möbius function `μ(s, t)` as an
alternating sum over the chains from `s` to `t`. Removing `s` and `t` from each chain gives the
simplicial form of the theorem: for `s < t` in a locally finite poset, `μ(s, t)` is the reduced
Euler characteristic of the order complex of the open interval `(s, t)`. For finite `P` this applies
to `P̂ = WithBot (WithTop P)`, whose open interval `(⊥, ⊤)` is a copy of `P`: the value `μ(⊥, ⊤)` is
the reduced Euler characteristic of `Δ(P)`.

## Main results

* `IncidenceAlgebra.mu_eq_reducedEulerChar_Ioo`: `μ(s, t)` is the reduced Euler characteristic of
  the order complex of `(s, t)`, for `s < t`.
* `IncidenceAlgebra.mu_withBot_withTop_eq_reducedEulerChar`: `μ(⊥, ⊤)` in `WithBot (WithTop P)` is
  the reduced Euler characteristic of the order complex of `P`.
* `IncidenceAlgebra.mu_withBot_withTop_orderDual`: this value is the same for `P` and `Pᵒᵈ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Propositions 3.8.5 and
  3.8.6.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §3, Proposition 6.
* The statement for `WithBot (WithTop P)` and the plan of comparing its chains from `⊥` to `⊤` with
  the chains of `P` follow `EnumerativeCombinatorics.mu_hat_bot_top_eq_reducedEulerChar` and
  `EnumerativeCombinatorics.chainCount_hat_bot_top` in AxiomMath/EnumerativeCombinatorics
  (Colin Defant, Apache-2.0), file `EnumerativeCombinatorics/IncidenceAlgebra/OrderComplex.lean`,
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset

namespace IncidenceAlgebra

open TauCeti TauCeti.AbstractSimplicialComplex

variable {P : Type*} [PartialOrder P]

/-- **Philip Hall's theorem, simplicial form**: for `s < t` in a locally finite poset, `μ(s, t)` is
the reduced Euler characteristic of the order complex of the open interval `(s, t)`. -/
theorem mu_eq_reducedEulerChar_Ioo [LocallyFiniteOrder P] [DecidableEq P] {s t : P} (h : s < t) :
    mu ℤ s t = (orderComplex (Set.Ioo s t)).reducedEulerChar := by
  classical
  let φ : Set.Ioo s t ↪o P := .subtype _
  -- The chains of `P` inside `(s, t)` are the images of the chains of the subtype `(s, t)`.
  -- By definition `univ.map φ` is `(Set.Ioo s t).toFinset`.
  have hIoo : Ioo s t = univ.map φ.toEmbedding := (Set.toFinset_Ioo s t).symm
  rw [← altChains_eq_mu, altChains_eq_sum_Ioo h, reducedEulerChar_orderComplex, hIoo,
    powerset_map, powerset_univ, filter_map, sum_map]
  simp [IsChain.image_embedding_iff]

/-- **Philip Hall's theorem for `P̂`**: `μ(⊥, ⊤)` in the poset `WithBot (WithTop P)`, obtained from
`P` by adding a least and a greatest element, is the reduced Euler characteristic of the order
complex of `P`. The poset `P` is finite, since `WithBot (WithTop P)` is locally finite. The left
side is Mathlib's `IncidenceAlgebra.eulerChar ℤ (WithBot (WithTop P))`, by definition. -/
theorem mu_withBot_withTop_eq_reducedEulerChar [LocallyFiniteOrder (WithBot (WithTop P))]
    [DecidableEq (WithBot (WithTop P))] :
    mu ℤ (⊥ : WithBot (WithTop P)) ⊤ = (orderComplex P).reducedEulerChar := by
  let f : P ↪o WithBotTop P := .ofMapLEIff WithBotTop.coe fun _ _ => WithBotTop.coe_le_coe
  rw [mu_eq_reducedEulerChar_Ioo bot_lt_top]
  have hf : Set.range f = Set.Ioo ⊥ ⊤ := by
    simp only [f, OrderEmbedding.coe_ofMapLEIff, WithBotTop.range_coe]
  exact (f.orderIso.trans (Set.orderIsoOfEq _ _ hf)).reducedEulerChar_orderComplex_eq.symm

/-- Adding a least and a greatest element to `P` or to its order dual gives the same value
`μ(⊥, ⊤)`, for any coefficients `𝕜`. -/
@[simp]
theorem mu_withBot_withTop_orderDual {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜]
    [LocallyFiniteOrder (WithBot (WithTop P))] [DecidableEq (WithBot (WithTop P))]
    [LocallyFiniteOrder (WithBot (WithTop Pᵒᵈ))] [DecidableEq (WithBot (WithTop Pᵒᵈ))] :
    mu 𝕜 (⊥ : WithBot (WithTop Pᵒᵈ)) ⊤ = mu 𝕜 (⊥ : WithBot (WithTop P)) ⊤ := by
  rw [← map_mu (zmultiplesHom 𝕜 1) (by simp), ← map_mu (zmultiplesHom 𝕜 1) (by simp),
    mu_withBot_withTop_eq_reducedEulerChar, mu_withBot_withTop_eq_reducedEulerChar,
    reducedEulerChar_orderComplex_orderDual]

end IncidenceAlgebra
