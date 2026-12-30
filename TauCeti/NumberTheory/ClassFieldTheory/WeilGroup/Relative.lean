/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.NumberTheory.ClassFieldTheory.Local.FundamentalClass

/-!
# The relative Weil group of an extension of local fields

Let `L/K` be a finite Galois extension of a nonarchimedean local field. The fundamental class of
`L/K` in `H²(Gal(L/K), Lˣ)` is the class of a group extension

`1 → Lˣ → W_{L/K} → Gal(L/K) → 1`,

in which `W_{L/K}` acts on `Lˣ` by conjugation through `Gal(L/K)`. The group `W_{L/K}` is the
relative local Weil group. This file constructs the extension as a twisted product, and proves that
it is determined up to an equivalence of extensions by its class.

This is a construction of abstract groups. The topology of `W_{L/K}` is not defined here, and
`W_{L/K}` is not compared with the quotients of the absolute Weil group
`TauCeti.ClassFieldTheory.WeilGroup K`.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `RelativeLocalWeilGroup K L`: the relative local Weil group `W_{L/K}`.
* `relativeLocalWeilExtension K L`: the extension of `Gal(L/K)` by `Lˣ`.

## Main results

* `cohomologyClass_factorSet_relativeLocalWeilExtension`: the class of the extension is the
  fundamental class.
* `nonempty_equiv_relativeLocalWeilExtension_iff`: an extension with the same action is
  equivalent to it exactly when its class has invariant `1/[L:K]`.
* `nonempty_splitting_relativeLocalWeilExtension_iff`: it splits only for `L = K`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- A factor set of `Gal(L/K)` with values in `Lˣ` that represents the fundamental class. -/
private def relativeLocalWeilFactorSet : FactorSet Gal(L/K) Lˣ :=
  (FactorSet.exists_cohomologyClass_eq (unitsFundamentalClass K L)).choose

private theorem cohomologyClass_relativeLocalWeilFactorSet :
    (relativeLocalWeilFactorSet K L).cohomologyClass = unitsFundamentalClass K L :=
  (FactorSet.exists_cohomologyClass_eq (unitsFundamentalClass K L)).choose_spec

/-- The **relative local Weil group** `W_{L/K}` of a finite Galois extension of a nonarchimedean
local field. -/
def RelativeLocalWeilGroup : Type := (relativeLocalWeilFactorSet K L).Extension

@[no_expose]
instance : Group (RelativeLocalWeilGroup K L) :=
  inferInstanceAs (Group (relativeLocalWeilFactorSet K L).Extension)

/-- The **relative local Weil extension** `1 → Lˣ → W_{L/K} → Gal(L/K) → 1`. -/
def relativeLocalWeilExtension : GroupExtension Lˣ (RelativeLocalWeilGroup K L) Gal(L/K) :=
  (relativeLocalWeilFactorSet K L).groupExtension

/-- The relative Weil group acts on `Lˣ` by conjugation through the action of `Gal(L/K)`. -/
theorem inducesAction_relativeLocalWeilExtension :
    (relativeLocalWeilExtension K L).InducesAction :=
  (relativeLocalWeilFactorSet K L).inducesAction_groupExtension

/-- **The relative Weil extension represents the fundamental class.** For each normalized section,
the class of its factor set is the fundamental class of `L/K`. -/
theorem cohomologyClass_factorSet_relativeLocalWeilExtension
    (σ : (relativeLocalWeilExtension K L).Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ (inducesAction_relativeLocalWeilExtension K L)).cohomologyClass =
      unitsFundamentalClass K L :=
  (cohomologyClass_factorSet_groupExtension (relativeLocalWeilFactorSet K L) σ hσ).trans
    (cohomologyClass_relativeLocalWeilFactorSet K L)

variable {K L} in
/-- **Uniqueness of the relative Weil extension.** An extension of `Gal(L/K)` by `Lˣ` that induces
the Galois action is equivalent to the relative Weil extension exactly when its class has invariant
`1/[L:K]`. -/
theorem nonempty_equiv_relativeLocalWeilExtension_iff {E : Type*} [Group E]
    {S : GroupExtension Lˣ E Gal(L/K)} (hS : S.InducesAction) (σ : S.Section) (hσ : σ 1 = 1) :
    Nonempty (S.Equiv (relativeLocalWeilExtension K L)) ↔
      localUnitsInv K L (factorSet σ hσ hS).cohomologyClass =
        ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← eq_unitsFundamentalClass_iff, ← cohomologyClass_relativeLocalWeilFactorSet]
  exact nonempty_equiv_groupExtension_iff (relativeLocalWeilFactorSet K L) σ hσ hS

/-- The relative Weil extension splits exactly for the trivial extension `L = K`, because the
fundamental class has order `[L:K]`. -/
theorem nonempty_splitting_relativeLocalWeilExtension_iff :
    Nonempty (relativeLocalWeilExtension K L).Splitting ↔ Module.finrank K L = 1 := by
  rw [← addOrderOf_unitsFundamentalClass, AddMonoid.addOrderOf_eq_one_iff,
    ← cohomologyClass_relativeLocalWeilFactorSet]
  exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero

end TauCeti.ClassFieldTheory
