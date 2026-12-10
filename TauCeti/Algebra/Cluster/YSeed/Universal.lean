/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Universal
public import TauCeti.Algebra.Cluster.YSeed.Word

/-!
# Universal Y-seeds

The universal Y-seed has independent subtraction-free coefficient variables. Evaluating
those variables transports its Y-pattern to any coefficient semifield.
-/

public section

namespace TauCeti.ExchangeMatrix

variable {K P : Type*} [CoefficientSemifield P]

/-- The universal Y-seed with independent subtraction-free coefficient variables. -/
noncomputable def universalYSeed (B : ExchangeMatrix (Function.Embedding.refl K)) :
    YSeed K (Qsf K) where
  coefficient := Qsf.X
  exchangeMatrix := B

/-- The initial coefficient in each direction is its independent variable. -/
@[simp]
theorem universalYSeed_coefficient (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.universalYSeed.coefficient j = Qsf.X j :=
  (rfl)

/-- The universal seed retains the given matrix and its symmetrizer. -/
@[simp]
theorem universalYSeed_exchangeMatrix (B : ExchangeMatrix (Function.Embedding.refl K)) :
    B.universalYSeed.exchangeMatrix = B :=
  (rfl)

/-- Evaluating the independent coefficients in the universal seed gives the seed with
the specified coefficients and exchange matrix. -/
@[simp]
theorem map_universalYSeed (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) :
    B.universalYSeed.map (Qsf.eval y) = { coefficient := y, exchangeMatrix := B } := by
  apply YSeed.ext
  · funext i
    simp
  · simp

variable [DecidableEq K]

/-- Evaluating the universal Y-pattern gives the mutation pattern from the specified seed. -/
theorem map_universalYSeed_mutationWord (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → P) (w : List K) :
    (B.universalYSeed.mutationWord w).map (Qsf.eval y) =
      ({ coefficient := y, exchangeMatrix := B } : YSeed K P).mutationWord w := by
  rw [YSeed.map_mutationWord, map_universalYSeed]

end TauCeti.ExchangeMatrix

namespace TauCeti.YSeed

variable {K P : Type*} [CoefficientSemifield P] [DecidableEq K]

/-- Evaluating a universal Y-variable at a seed's initial coefficients gives the
corresponding mutated coefficient. -/
@[simp]
theorem eval_universalYSeed_mutationWord_coefficient (s : YSeed K P) (w : List K) (j : K) :
    Qsf.eval s.coefficient ((s.exchangeMatrix.universalYSeed.mutationWord w).coefficient j) =
      (s.mutationWord w).coefficient j := by
  cases s with
  | mk y B =>
    simpa only [YSeed.map_coefficient] using
      congrArg (fun t : YSeed K P ↦ t.coefficient j) (B.map_universalYSeed_mutationWord y w)

end TauCeti.YSeed
