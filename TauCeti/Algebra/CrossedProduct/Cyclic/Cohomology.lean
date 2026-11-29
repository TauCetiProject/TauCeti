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

From `TauCeti.cyclicClass_eq_zero_iff` and `TauCeti.cyclicClass_surjective` (originally derived from
`Rep.FiniteCyclicGroup.carryCocycle`), it deduces that `TwoCocycle.cyclic hg a` is trivial in
`H²(Aut_K(L), Lˣ)` exactly when `a` is a norm from `L` and that every `2`-cocycle of `Aut_K(L)` is
cohomologous to `TwoCocycle.cyclic hg a` for some `a ∈ Kˣ`.

## Main results

* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: the cohomology class of `cyclic hg a` is
  `TauCeti.cyclicClass hg (Additive.ofMul a)`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_zero_iff`: the cohomology class of `cyclic hg a`
  vanishes exactly when `a` is a norm from `L`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_iff`: the cohomology classes of `cyclic hg a` and
  `cyclic hg b` agree exactly when `a / b` is a norm from `L`.
* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every `2`-cocycle of a finite cyclic Galois
  extension is cohomologous to `cyclic hg a` for some `a ∈ Kˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§4.4, 4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoCocycle

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle is the carry cocycle.** Its cohomology class in `H²(Aut_K(L), Lˣ)` is
`TauCeti.cyclicClass hg (Additive.ofMul a)`. -/
theorem cohomologyClass_cyclic (a : Kˣ) :
    (cyclic hg a).cohomologyClass = cyclicClass hg (Additive.ofMul a) := by
  rw [cohomologyClass_def]
  exact H2π_eq_cyclicClass hg _ a fun i j hi hj ↦ by
    rw [coe_toCocycles₂]
    change Additive.toMul (Additive.ofMul ((cyclic hg a).toFun (g ^ i) (g ^ j))) = _
    rw [toMul_ofMul, cyclic_toFun_pow hg a hi hj]

variable [IsGalois K L]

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

/-- **Every `2`-cocycle of a finite cyclic Galois extension is cohomologous to a cyclic cocycle.**
-/
theorem exists_cohomologous_cyclic (z : TwoCocycle K L) :
    ∃ a : Kˣ, z.Cohomologous (cyclic hg a) := by
  obtain ⟨a, ha⟩ := cyclicClass_surjective hg z.cohomologyClass
  exact ⟨a.toMul, by
    rw [cohomologous_iff_cohomologyClass_eq, cohomologyClass_cyclic, ofMul_toMul, ha]⟩

end TwoCocycle

end TauCeti
