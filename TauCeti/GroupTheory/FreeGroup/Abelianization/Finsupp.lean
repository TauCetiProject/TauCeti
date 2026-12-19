/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# Finitely supported abelianization coordinates for free groups

Identifying `FreeCommGroup ι` with `Multiplicative (ι →₀ ℤ)` (`FreeCommGroup.equivFinsupp`),
this file defines the abelianized word-displacement homomorphism
`FreeGroup.expSumFinsupp : FreeGroup ι →* Multiplicative (ι →₀ ℤ)`
with kernel `commutator (FreeGroup ι)`
(`FreeGroup.ker_expSumFinsupp`), and evaluates the descent `FreeGroup.liftOfIsAbelianization`
of pairwise
commuting generator images along `expSumFinsupp`. For finite `ι`, `FreeGroup.expSum` is the
counterpart with values in `Multiplicative (ι → ℤ)`.
-/

public section

namespace FreeGroup

open TauCeti

/-- The displacement vector in `Multiplicative (ι →₀ ℤ)` of a word in `FreeGroup ι`. -/
noncomputable def expSumFinsupp {ι : Type*} : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
  (FreeCommGroup.equivFinsupp ι).toMonoidHom.comp Group.Abelianization.of

@[simp]
theorem expSumFinsupp_of {ι : Type*} (i : ι) :
    expSumFinsupp (of i) = Multiplicative.ofAdd (Finsupp.single i 1) :=
  FreeCommGroup.equivFinsupp_of i

/-- Displacement realizes the abelianization of the free group. -/
theorem isAbelianization_expSumFinsupp {ι : Type*} :
    Group.IsAbelianization (expSumFinsupp (ι := ι)) :=
  (Group.Abelianization.isAbelianization_of _).mulEquiv_comp (FreeCommGroup.equivFinsupp ι)

/-- The displacement homomorphism `expSumFinsupp` is surjective. -/
theorem expSumFinsupp_surjective {ι : Type*} : Function.Surjective (expSumFinsupp (ι := ι)) :=
  isAbelianization_expSumFinsupp.surjective

/-- The kernel of `expSumFinsupp` is the commutator subgroup of `FreeGroup ι`. -/
theorem ker_expSumFinsupp {ι : Type*} : (expSumFinsupp (ι := ι)).ker = commutator (FreeGroup ι) :=
  isAbelianization_expSumFinsupp.ker_eq

/-- `liftOfIsAbelianization` along `expSumFinsupp` sends `ofAdd (single i 1)` to `f i`. -/
@[simp]
theorem liftOfIsAbelianization_expSumFinsupp_single {ι K : Type*} [Group K] (f : ι → K)
    (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    liftOfIsAbelianization expSumFinsupp isAbelianization_expSumFinsupp f hf
      (Multiplicative.ofAdd (Finsupp.single i 1)) = f i := by
  rw [← expSumFinsupp_of, liftOfIsAbelianization_apply_of]

end FreeGroup
