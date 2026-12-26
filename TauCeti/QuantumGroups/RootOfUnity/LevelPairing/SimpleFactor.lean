/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.SimpleFactorDecomposition
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Equiv

import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Symmetrizer

/-!
# The simple factors of the level-`ℓ` pairing

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with weights `M` and coweights `N`, let `d` be a symmetrizer of `P`, and let `ℓ > 0`. The roots of
`P` need not span `M`. This file proves that the level-`ℓ` pairing `P_ℓ`
(`RootPairing.levelPairing`) is the orthogonal sum of the level-`ℓ` pairings of the simple factors
of `P`, for the restrictions of `d`, and of the pairing of the weights on which every coroot
vanishes with the coweights on which every root vanishes.

Let `C` be a simple factor with lacing number `m`, and suppose that `d` takes the value `1` on `C`,
as it does when it is normalized to be `1` on the short roots. The level-`ℓ` pairing of `C` is
equivalent to the dual of `C` if `m ∤ ℓ`, and to `C` itself if `m ∣ ℓ`.

## Main results

* `RootPairing.levelPairing_toLinearMap_eq_add_sum`: the orthogonal sum. The projections of the
  coweights carry the roots of `P_ℓ` to those of the factors
  (`RootPairing.simpleFactorCorootProj_levelPairing_root`). For the coroots of `P_ℓ` and the
  projections of the weights this is part of `RootPairing.levelCorootSplitting`.
* `RootPairing.simpleFactorLevelPairingEquivFlip`,
  `RootPairing.simpleFactorLevelPairingEquivSelf`: the two equivalences for a simple factor.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-! ### The orthogonal sum -/

section Sum

variable [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ] (C : P.SimpleFactor)

/-- The projection to a simple factor carries the roots of the level-`ℓ` pairing in that factor to
the roots of the level-`ℓ` pairing of the factor. -/
theorem simpleFactorCorootProj_levelPairing_root (i : C.supp) :
    P.simpleFactorCorootProj C ((P.levelPairing hd ℓ).root i) =
      ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).root i := by
  rw [levelPairing_root, levelPairing_root, map_smul, simpleFactorCorootProj_coroot,
    rootLevel_def, rootLevel_def]

/-- The projection to a simple factor kills the roots of the level-`ℓ` pairing in the others. -/
theorem simpleFactorCorootProj_levelPairing_root_of_notMem {i : ι} (hi : i ∉ C.supp) :
    P.simpleFactorCorootProj C ((P.levelPairing hd ℓ).root i) = 0 := by
  rw [levelPairing_root, map_smul, P.simpleFactorCorootProj_coroot_of_notMem C hi, smul_zero]

/-- **The level-`ℓ` pairing is the orthogonal sum of the level-`ℓ` pairings of the simple factors**
and of the pairing of the coweights on which every root vanishes with the weights on which every
coroot vanishes. -/
theorem levelPairing_toLinearMap_eq_add_sum [Fintype P.SimpleFactor] (y : N) (x : M) :
    (P.levelPairing hd ℓ).toLinearMap y x =
      P.toLinearMap (P.simpleFactorDecomposition x).1 (P.simpleFactorCorootDecomposition y).1 +
        ∑ C, ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).toLinearMap
          (P.simpleFactorCorootProj C y) (P.simpleFactorProj C x) := by
  simpa only [levelPairing_toLinearMap, LinearMap.flip_apply] using
    P.toLinearMap_eq_add_sum_simpleFactorPairing x y

end Sum

/-! ### The equivalences -/

section Equiv

variable [Finite ι] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {C : P.SimpleFactor} [Fintype C.supp]
  (b : (P.simpleFactorPairing C).Base) (h : ∃ i : C.supp, d i = 1) {ℓ : ℕ} [NeZero ℓ]

/-- **On a simple factor whose lacing number does not divide `ℓ`, the level-`ℓ` pairing is
equivalent to the dual root system**, by multiplication by `ℓ`. The symmetrizer takes the value `1`
on the factor. -/
noncomputable def simpleFactorLevelPairingEquivFlip (hℓ : ¬ b.lacingNumber ∣ ℓ) :
    ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).Equiv
      (P.simpleFactorPairing C).flip :=
  levelPairingEquivFlip _ _ ℓ ((hd.simpleFactorPairing C).coprime_of_not_lacingNumber_dvd b h hℓ)

@[simp]
theorem simpleFactorLevelPairingEquivFlip_weightMap_apply (hℓ : ¬ b.lacingNumber ∣ ℓ)
    (y : (P.restrictScalars' K).corootComponentSpace C) :
    (simpleFactorLevelPairingEquivFlip hd b h hℓ).weightMap y = (ℓ : K) • y := by
  rw [simpleFactorLevelPairingEquivFlip, levelPairingEquivFlip_weightMap_apply]

/-- **On a simple factor whose lacing number divides `ℓ`, the level-`ℓ` pairing is equivalent to the
root system of the factor**, by `ℓ` times the isomorphism of coweights and weights given by the
symmetrizer. The symmetrizer takes the value `1` on the factor. -/
noncomputable def simpleFactorLevelPairingEquivSelf (hℓ : b.lacingNumber ∣ ℓ) :
    ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).Equiv
      (P.simpleFactorPairing C) :=
  levelPairingEquivSelf _ _ ℓ ((hd.simpleFactorPairing C).dvd_of_lacingNumber_dvd b h hℓ)

@[simp]
theorem simpleFactorLevelPairingEquivSelf_weightMap_apply (hℓ : b.lacingNumber ∣ ℓ)
    (y : (P.restrictScalars' K).corootComponentSpace C) :
    (simpleFactorLevelPairingEquivSelf hd b h hℓ).weightMap y =
      (ℓ : K) • (hd.simpleFactorPairing C).weightEquivCoweight.symm y := by
  rw [simpleFactorLevelPairingEquivSelf, levelPairingEquivSelf_weightMap_apply]

end Equiv

end RootPairing
