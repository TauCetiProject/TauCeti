/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cyclic.Basic
public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic

/-!
# Galois cohomology classes of cyclic `2`-cocycles

Let `L/K` be a finite Galois extension whose automorphism group `Aut_K(L)` is cyclic, generated
by `g`. This file identifies the cohomology class of the cyclic carry cocycle
`TauCeti.TwoCocycle.cyclic hg a` in `H²(Aut_K(L), Lˣ)` with the periodicity class
`TauCeti.cyclicClass hg (Additive.ofMul a)` via `TauCeti.H2π_eq_cyclicClass`
(`TauCeti.TwoCocycle.cohomologyClass_cyclic`).

From `TauCeti.cyclicClass_eq_zero_iff` (originally derived from
`Rep.FiniteCyclicGroup.carryCocycle`), it deduces that `TwoCocycle.cyclic hg a` is trivial in
`H²(Aut_K(L), Lˣ)` (and two cyclic cocycles are cohomologous) according to whether `a` (or `a / b`)
is a norm from `L`.

## Main results

* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: the cohomology class of `cyclic hg a` is
  `TauCeti.cyclicClass hg (Additive.ofMul a)`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_zero_iff`: the cohomology class of `cyclic hg a`
  vanishes exactly when `a` is a norm from `L`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_iff`: the cohomology classes of `cyclic hg a` and
  `cyclic hg b` agree exactly when `a / b` is a norm from `L`.
* `TauCeti.TwoCocycle.cohomologous_cyclic_iff`: `cyclic hg a` and `cyclic hg b` are cohomologous
  exactly when `a / b` is a norm from `L`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§4.4, 4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoCocycle

section Finite

variable {K L : Type} [CommSemiring K] [CommRing L] [Algebra K L] [Finite (L ≃ₐ[K] L)]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle is the carry cocycle.** Its cohomology class in `H²(Aut_K(L), Lˣ)` is
`TauCeti.cyclicClass hg (Additive.ofMul a)`. -/
theorem cohomologyClass_cyclic (a : Kˣ) :
    (cyclic hg a).cohomologyClass = cyclicClass hg (Additive.ofMul a) := by
  rw [cohomologyClass_def]
  exact H2π_eq_cyclicClass hg _ a fun i j hi hj ↦ by
    simp only [coe_toCocycles₂, cyclic_toFun_pow hg a hi hj]
    -- `Rep.ofMulDistribMulAction _ Lˣ` is definitionally `Additive Lˣ`, so `toMul_ofMul` applies.
    exact toMul_ofMul _

end Finite

section FiniteDimensional

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- The cohomology class of `TwoCocycle.cyclic hg a` vanishes exactly when `a` is a norm from
`L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_zero_iff (a : Kˣ) :
    (cyclic hg a).cohomologyClass = 0 ↔ a ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cyclicClass_eq_zero_iff]

/-- The cohomology classes of `TwoCocycle.cyclic hg a` and `TwoCocycle.cyclic hg b` agree
exactly when `a / b` is a norm from `L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_iff (a b : Kˣ) :
    (cyclic hg a).cohomologyClass = (cyclic hg b).cohomologyClass ↔ a / b ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cohomologyClass_cyclic, cyclicClass_eq_iff]

/-- The cyclic cocycles of `a` and `b` are cohomologous exactly when `a / b` is a norm from
`L`. -/
theorem cohomologous_cyclic_iff (a b : Kˣ) :
    (cyclic hg a).Cohomologous (cyclic hg b) ↔ a / b ∈ normGroup K L := by
  simp

end FiniteDimensional

end TwoCocycle

end TauCeti
