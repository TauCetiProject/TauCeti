/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Periods
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Periods of elliptic functions

The periods `Function.periods f` of an elliptic function `f` for a period pair `L` contain the
lattice of `L`. If `f` is not constant off a discrete set, they form a discrete subgroup of `ℂ`
(`Meromorphic.discreteTopology_periods`) that contains two `ℝ`-independent vectors, hence the
lattice of a period pair `L'`. This lattice may be larger than that of `L`: the function
`z ↦ ℘(2 z)` is elliptic for `L`, and every half of a lattice vector is one of its periods.
The periods of the Weierstrass function `℘` itself are exactly the lattice, since a period
carries the pole at `0` to a pole.

## Main results

* `PeriodPair.IsEllipticFunction.lattice_le_periods`: the lattice of `L` consists of periods of
  an elliptic function for `L`.
* `PeriodPair.IsEllipticFunction.exists_periodPair_periods_eq`: the periods of an elliptic
  function that is not constant off a discrete set are the lattice of a period pair.
* `PeriodPair.periods_weierstrassP`: the periods of `℘` are exactly the lattice.

## References

* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, London Mathematical Society Student
  Texts 67, Cambridge University Press, 2006, Theorem 3.1 and Corollary 3.1, p. 64.
* D. F. Lawden, *Elliptic Functions and Applications*, Applied Mathematical Sciences 80,
  Springer, 1989, §8.1, p. 209.
* E. Freitag and R. Busam, *Complex Analysis*, 2nd ed., Universitext, Springer, 2009,
  Exercise V.2.2, p. 266.
-/

public section

open Filter

namespace PeriodPair

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- Every vector of the lattice is a period of an elliptic function. -/
theorem IsEllipticFunction.lattice_le_periods (hf : L.IsEllipticFunction f) :
    L.lattice.toAddSubgroup ≤ Function.periods f :=
  fun l hl ↦ Function.mem_periods.mpr (hf.periodic l hl)

/-- **The period lattice.** The periods of an elliptic function that is not constant off a
discrete set are the lattice of a period pair `L'`, which may be larger than the lattice of
`L`. -/
theorem IsEllipticFunction.exists_periodPair_periods_eq (hf : L.IsEllipticFunction f)
    (hc : ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    ∃ L' : PeriodPair, (L'.lattice : Set ℂ) = Function.periods f := by
  have hd : DiscreteTopology (Function.periods f).toIntSubmodule :=
    hf.meromorphic.discreteTopology_periods hc
  have : IsZLattice ℝ (Function.periods f).toIntSubmodule :=
    IsZLattice.of_le (L₁ := L.lattice) hf.lattice_le_periods
  obtain ⟨L', hL'⟩ :=
    Submodule.exists_periodPair_lattice_eq_of_isZLattice (Function.periods f).toIntSubmodule
  exact ⟨L', by rw [hL', AddSubgroup.coe_toIntSubmodule]⟩

/-- The periods of the Weierstrass function `℘` are exactly the vectors of the lattice. -/
@[simp] theorem periods_weierstrassP (L : PeriodPair) :
    Function.periods L.weierstrassP = L.lattice.toAddSubgroup := by
  refine le_antisymm (fun p hp ↦ ?_) fun l hl ↦
    Function.mem_periods.mpr (L.periodic_weierstrassP ⟨l, hl⟩)
  by_contra hpL
  -- Translation by the period `p` carries the pole of order `2` at `0` to a pole at `p`.
  have hcomp : L.weierstrassP ∘ (· + p) = L.weierstrassP := funext (Function.mem_periods.mp hp)
  have hord := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := L.weierstrassP)
    (c := p) (x := 0)
  rw [hcomp, zero_add, L.order_weierstrassP 0 (zero_mem _)] at hord
  have hnonneg := (L.analyticOnNhd_weierstrassP p hpL).meromorphicOrderAt_nonneg
  rw [← hord] at hnonneg
  exact absurd hnonneg (by decide)

end PeriodPair
