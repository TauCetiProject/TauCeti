/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Invariant

/-!
# The relative Weil group of an extension of number fields

Let `L/K` be a finite Galois extension of number fields. The fundamental class of `L/K` in
`H²(Gal(L/K), C_L)` is the class of a group extension

`1 → C_L → W_{L/K} → Gal(L/K) → 1`,

in which `W_{L/K}` acts on the idele class group `C_L` by conjugation through `Gal(L/K)`. The group
`W_{L/K}` is the relative Weil group. This file constructs the extension as a twisted product, and
proves that it is determined up to an equivalence of extensions by its class.

This is a construction of abstract groups. The topology of `W_{L/K}` is not defined here.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `RelativeWeilGroup K L`: the relative Weil group `W_{L/K}`.
* `relativeWeilExtension K L`: the extension of `Gal(L/K)` by `C_L`.

## Main results

* `cohomologyClass_factorSet_relativeWeilExtension`: the class of the extension is the fundamental
  class.
* `nonempty_equiv_relativeWeilExtension_iff`: an extension with the same action is equivalent to it
  exactly when its class has invariant `1/[L:K]`.
* `nonempty_splitting_relativeWeilExtension_iff`: it splits only for `L = K`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- A factor set of `Gal(L/K)` with values in `C_L` that represents the fundamental class. -/
def relativeWeilFactorSet : FactorSet (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) :=
  (FactorSet.exists_cohomologyClass_eq (ideleClassFundamentalClass K L)).choose

@[simp]
theorem cohomologyClass_relativeWeilFactorSet :
    (relativeWeilFactorSet K L).cohomologyClass = ideleClassFundamentalClass K L :=
  (FactorSet.exists_cohomologyClass_eq (ideleClassFundamentalClass K L)).choose_spec

/-- The **relative Weil group** `W_{L/K}` of a finite Galois extension of number fields. -/
def RelativeWeilGroup : Type := (relativeWeilFactorSet K L).Extension

instance : Group (RelativeWeilGroup K L) :=
  inferInstanceAs (Group (relativeWeilFactorSet K L).Extension)

/-- The **relative Weil extension** `1 → C_L → W_{L/K} → Gal(L/K) → 1`. -/
def relativeWeilExtension :
    GroupExtension (IdeleClassGroup (𝓞 L) L) (RelativeWeilGroup K L) (L ≃ₐ[K] L) :=
  (relativeWeilFactorSet K L).groupExtension

/-- The relative Weil group acts on `C_L` by conjugation through the action of `Gal(L/K)`. -/
theorem inducesAction_relativeWeilExtension : (relativeWeilExtension K L).InducesAction :=
  (relativeWeilFactorSet K L).inducesAction_groupExtension

/-- **The relative Weil extension represents the fundamental class.** For each normalized section,
the class of its factor set is the fundamental class of `L/K`. -/
theorem cohomologyClass_factorSet_relativeWeilExtension (σ : (relativeWeilExtension K L).Section)
    (hσ : σ 1 = 1) :
    (factorSet σ hσ (inducesAction_relativeWeilExtension K L)).cohomologyClass =
      ideleClassFundamentalClass K L := by
  let α := relativeWeilFactorSet K L
  rw [← cohomologyClass_relativeWeilFactorSet]
  exact (cohomologyClass_factorSet_eq (S := α.groupExtension) σ α.canonicalSection hσ
    α.canonicalSection_one α.inducesAction_groupExtension).trans
    (congrArg FactorSet.cohomologyClass (factorSet_canonicalSection α))

variable {K L} in
/-- **Uniqueness of the relative Weil extension.** An extension of `Gal(L/K)` by `C_L` that induces
the Galois action is equivalent to the relative Weil extension exactly when its class has invariant
`1/[L:K]`. -/
theorem nonempty_equiv_relativeWeilExtension_iff {E : Type*} [Group E]
    {S : GroupExtension (IdeleClassGroup (𝓞 L) L) E (L ≃ₐ[K] L)} (hS : S.InducesAction)
    (σ : S.Section) (hσ : σ 1 = 1) :
    Nonempty (S.Equiv (relativeWeilExtension K L)) ↔
      ideleClassInv K L (factorSet σ hσ hS).cohomologyClass =
        ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  let α := relativeWeilFactorSet K L
  rw [← eq_ideleClassFundamentalClass_iff, ← cohomologyClass_relativeWeilFactorSet]
  have h := congrArg FactorSet.cohomologyClass (factorSet_canonicalSection α)
  exact (nonempty_equiv_iff_cohomologyClass_factorSet_eq σ α.canonicalSection hσ
    α.canonicalSection_one hS α.inducesAction_groupExtension).trans (by rw [h])

/-- The relative Weil extension splits exactly for the trivial extension `L = K`, because the
fundamental class has order `[L:K]`. -/
theorem nonempty_splitting_relativeWeilExtension_iff :
    Nonempty (relativeWeilExtension K L).Splitting ↔ Module.finrank K L = 1 := by
  rw [← addOrderOf_ideleClassFundamentalClass, AddMonoid.addOrderOf_eq_one_iff,
    ← cohomologyClass_relativeWeilFactorSet]
  exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero

end TauCeti.ClassFieldTheory
