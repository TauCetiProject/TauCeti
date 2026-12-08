/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.PositiveRational
public import TauCeti.Algebra.Cluster.CoefficientSystem.Normalized
public import TauCeti.Algebra.Cluster.Seed.Exchange

/-!
# Seeds in the positive rational-function semifield

Normalized exchange data over a coefficient semifield give an initial seed over the formal
natural-coefficient monoid semiring. Its chart sends the coordinates to the independent variables
of the positive rational-function semifield. The formal coefficient monomials realize the
multiplicative group of the coefficient semifield, so normalization still uses its own auxiliary
addition.

In a zero-sum-free ambient semifield the constant-endpoint summand of each exchange is a
unit. Hence the whole exchange sum is nonzero and is a unit. This applies to every seed
in the positive ambient semifield, including mutated charts and zero exchange columns.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, §5, for normalized
  coefficients and the exchange relation.
-/

public section

noncomputable section

namespace TauCeti.Seed

open scoped BigOperators

section Totality

variable {𝕂 R I K D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I] [DecidableEq I]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  [Semifield D] [Subsingleton (AddUnits D)] [Algebra R D]

/-- Every exchange element in a zero-sum-free semifield is a unit. This also covers zero
columns, because the constant coefficient gives a nonzero summand. -/
theorem isUnit_exchangeElement_of_subsingleton_addUnits (s : Seed c row u D) (k : K) :
    IsUnit (s.exchangeElement k) := by
  rw [isUnit_iff_ne_zero, exchangeElement_def]
  intro h
  have hzero := (Finset.sum_eq_zero_iff.mp h) 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have hu := (s.state.polynomial k).isUnit_coeff_zero.map
    ((algebraMap R D).toMonoidHom.comp c.toScalar.toMonoidHom)
  exact (hu.mul (s.chart.monomial (s.state.exchangeExponent k 0)).isUnit).ne_zero <| by
    simpa [Algebra.smul_def] using hzero

/-- Each direction admits a unique mutation in a zero-sum-free ambient semifield. The target
again has the same ambient semifield, so this applies at every subsequent step. -/
theorem existsUnique_isMutation_of_subsingleton_addUnits [DecidableEq K]
    (s : Seed c row u D) (k : K) : ∃! t, s.IsMutation k t :=
  s.existsUnique_isMutation k (s.isUnit_exchangeElement_of_subsingleton_addUnits k)

end Totality

section Initial

variable {P I K : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] {row : K ↪ I}

/-- The initial positive seed with the given normalized data, zero form and
the canonical Laurent chart in the semifield of positive rational functions. -/
def positive (d : ExchangeData (WithZero P) row)
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)) :
    Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)
      row 1 (PosZero P I) where
  state := d
  isNormalized := hd
  form := 0
  isAlt := fun _ ↦ by simp
  weights := 0
  compatibility := by simp [Matrix.isColumnCompatible_zero]
  chart := (BasedChart.untwistedEquiv (by simp)).symm
    ⟨PosZero.laurentChart, PosZero.laurentChart_injective⟩

variable (d : ExchangeData (WithZero P) row)
  (hd : d.IsNormalized (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))

@[simp]
theorem positive_state : (positive d hd).state = d :=
  (rfl)

@[simp]
theorem positive_form : (positive d hd).form = 0 :=
  (rfl)

/-- The normalized monomials in the initial positive seed are its formal Laurent monomials. -/
theorem positive_val_monomial (a : I →₀ ℤ) :
    ((positive d hd).chart.monomial a : PosZero P I) =
      PosZero.laurentChart (AddMonoidAlgebra.single a 1) :=
  BasedChart.val_untwistedEquiv_symm_monomial _ _ _

/-- The initial coordinate units are the variables of the positive rational-function semifield. -/
@[simp]
theorem positive_monomial_single (i : I) :
    (positive d hd).chart.monomial (Finsupp.single i 1) = PosZero.X i := by
  apply Units.ext
  rw [positive_val_monomial, ← LaurentRing.X_def, PosZero.laurentChart_X]

end Initial

end TauCeti.Seed
