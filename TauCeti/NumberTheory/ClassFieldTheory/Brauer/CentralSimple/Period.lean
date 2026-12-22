/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange

/-!
# The period of a central simple algebra divides its index

The **period** of a finite-dimensional central simple algebra `A` over a field `K` is the order of
its class in the Brauer group, and its **index** `TauCeti.Algebra.index K A` is the degree of the
division algebra in its Wedderburn presentation. This file proves that the period divides the
index, over every field.

A finite separable extension `L/K` that splits a Brauer class `x` kills it after multiplication by
`[L : K]` (`TauCeti.BrauerGroup.pow_finrank_eq_one_of_baseChange_eq_one`). Indeed, read in the
cohomological Brauer group through `TauCeti.ClassFieldTheory.brauerGroupEquivBr`, scalar extension
to `L` is restriction (`TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange`), and corestriction
after restriction is multiplication by `[L : K]` (`TauCeti.ClassFieldTheory.brCor_brRes`). Every
central simple algebra has a separable splitting field of degree its index
(`TauCeti.Algebra.exists_isSplittingField_finrank_eq_index`), so its period divides its index
(`TauCeti.BrauerGroup.orderOf_mk_dvd_index`).

Over a number field the two are in fact equal (`BrauerGroup.orderOf_eq_index`); this file
proves only the divisibility, which holds over every field.

## Main results

* `TauCeti.BrauerGroup.pow_finrank_eq_one_of_baseChange_eq_one`: a Brauer class split by a finite
  separable extension `L/K` has order dividing `[L : K]`.
* `TauCeti.BrauerGroup.orderOf_mk_dvd_index`: the period of a central simple algebra divides its
  index.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), Proposition
  4.5.13.
* J.-P. Serre, *Local Fields*, Chapter X, §5.
-/

public section

noncomputable section

namespace TauCeti.BrauerGroup

open Module ClassFieldTheory

universe u

variable {K : Type u} [Field K]

/-- **A Brauer class split by a finite separable extension `L/K` is killed by `[L : K]`.** -/
theorem pow_finrank_eq_one_of_baseChange_eq_one {L : Type u} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {x : BrauerGroup.{u, u} K}
    (h : baseChange K L x = 1) : x ^ finrank K L = 1 := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  apply Additive.ofMul.injective
  apply (brauerGroupEquivBr K).injective
  rw [ofMul_pow, map_nsmul, ← brCor_brRes K L σ, ← brauerGroupEquivBr_baseChange, h]
  simp

/-- **The period divides the index**: the order of the Brauer class of a finite-dimensional
central simple algebra divides its index. -/
theorem orderOf_mk_dvd_index (A : CSA.{u, u} K) : orderOf (mk A) ∣ Algebra.index K A := by
  obtain ⟨L, _, _, _, _, hL, hsplit⟩ := Algebra.exists_isSplittingField_finrank_eq_index K A
  rw [← hL]
  exact orderOf_dvd_of_pow_eq_one (pow_finrank_eq_one_of_baseChange_eq_one
    ((mk_mem_ker_baseChange_iff_isSplittingField K L).2 hsplit))

end TauCeti.BrauerGroup
