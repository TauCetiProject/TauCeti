/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cyclic.Cocycle
public import TauCeti.Algebra.CrossedProduct.Cohomologous
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.CyclicCarry.Representative

/-!
# Cyclic representatives of Galois `2`-cocycles

Let `L/K` be a Galois extension whose automorphism group `Aut_K(L)` is finite cyclic, generated
by `g`. This file proves that every `2`-cocycle `z` of `Aut_K(L)` with values in `Lˣ` is
cohomologous to a cyclic carry cocycle `TauCeti.TwoCocycle.cyclic hg a` for some `a ∈ Kˣ`
(`TauCeti.TwoCocycle.exists_cohomologous_cyclic`).

The unbundled cyclic representative theorem
`TauCeti.exists_isMulCoboundary₂_cyclicCarry_div` produces a `g`-fixed unit `aL ∈ Lˣ` whose carry
cocycle differs from `z` by a coboundary, and `TauCeti.exists_unitsMap_eq_of_smul_eq` descends
`aL` to `a ∈ Kˣ`.

## Main results

* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every `2`-cocycle of a finite cyclic Galois
  extension is cohomologous to `cyclic hg a` for some `a ∈ Kˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.5, 4.4,
  4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoCocycle

section CyclicRepresentative

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **Every `2`-cocycle of a finite cyclic Galois extension is cohomologous to a cyclic cocycle.**
-/
theorem exists_cohomologous_cyclic [IsGalois K L] [Finite (L ≃ₐ[K] L)] (z : TwoCocycle K L) :
    ∃ a : Kˣ, z.Cohomologous (cyclic hg a) := by
  obtain ⟨aL, haL, hcob⟩ := exists_isMulCoboundary₂_cyclicCarry_div hg z.isMulCocycle₂
  obtain ⟨a, ha⟩ := exists_unitsMap_eq_of_smul_eq hg haL
  refine ⟨a, ?_⟩
  rw [cohomologous_def]
  have hconv : ∀ p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L),
      (cyclic hg a).toFun p.1 p.2 = cyclicCarry g hg aL p := fun p ↦ by
    rw [cyclic_toFun_eq_cyclicCarry, ha]
  simpa only [hconv] using hcob

end CyclicRepresentative

end TwoCocycle

end TauCeti
