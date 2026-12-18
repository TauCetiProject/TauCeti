/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# Finitely supported abelianization coordinates for free groups

This file identifies `FreeCommGroup ι` with `Multiplicative (ι →₀ ℤ)` (`freeCommEquivFinsupp`),
defines the abelianized word-displacement homomorphism
`FreeGroup.wordDisp : FreeGroup ι →* Multiplicative (ι →₀ ℤ)` with kernel `commutator (FreeGroup ι)`
(`FreeGroup.ker_wordDisp`), and evaluates the descent `FreeGroup.liftOfKerEqCommutator` of pairwise
commuting generator images along `wordDisp`. For finite `ι`, `FreeGroup.expSum` is the
counterpart with values in `Multiplicative (ι → ℤ)`.
-/

public section

namespace TauCeti

/-- Equivalence between `FreeCommGroup ι` and `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def freeCommEquivFinsupp (ι : Type*) : FreeCommGroup ι ≃* Multiplicative (ι →₀ ℤ) :=
  FreeCommGroup.freeCommGroupEquivMultiplicative.trans
    (AddEquiv.toMultiplicative (FreeAddCommGroup.equivFinsupp ι))

@[simp]
theorem freeCommEquivFinsupp_of {ι : Type*} (i : ι) :
    freeCommEquivFinsupp ι (FreeCommGroup.of i) = Multiplicative.ofAdd (Finsupp.single i 1) := by
  simp [freeCommEquivFinsupp]

end TauCeti

namespace FreeGroup

open TauCeti

/-- The displacement vector in `Multiplicative (ι →₀ ℤ)` of a word in `FreeGroup ι`. -/
noncomputable def wordDisp {ι : Type*} : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
  (freeCommEquivFinsupp ι).toMonoidHom.comp Group.Abelianization.of

@[simp]
theorem wordDisp_of {ι : Type*} (i : ι) :
    wordDisp (of i) = Multiplicative.ofAdd (Finsupp.single i 1) :=
  freeCommEquivFinsupp_of i

/-- The displacement homomorphism `wordDisp` is surjective. -/
theorem wordDisp_surjective {ι : Type*} : Function.Surjective (wordDisp (ι := ι)) :=
  (freeCommEquivFinsupp ι).surjective.comp (QuotientGroup.mk'_surjective (commutator (FreeGroup ι)))

/-- The kernel of `wordDisp` is the commutator subgroup of `FreeGroup ι`. -/
theorem ker_wordDisp {ι : Type*} : (wordDisp (ι := ι)).ker = commutator (FreeGroup ι) :=
  (MonoidHom.ker_mulEquiv_comp Group.Abelianization.of (freeCommEquivFinsupp ι)).trans
    (Group.Abelianization.ker_of (FreeGroup ι))

/-- Pairwise commuting elements `f i` define a homomorphism `Multiplicative (ι →₀ ℤ) →* K`
sending `single i 1` to `f i`. -/
@[simp]
theorem liftOfKerEqCommutator_wordDisp_single {ι K : Type*} [Group K] (f : ι → K)
    (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    liftOfKerEqCommutator wordDisp wordDisp_surjective ker_wordDisp f hf
      (Multiplicative.ofAdd (Finsupp.single i 1)) = f i := by
  rw [← wordDisp_of, liftOfKerEqCommutator_apply, lift_apply_of]

end FreeGroup
