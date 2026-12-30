/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Tor
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Graded
import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Tor

/-!
# The Singer augmentation at an odd prime and bigraded `Tor`

Let `A` be the mod `p` Steenrod algebra at an odd prime `p` and `M` a graded `A`-module. This file
proves that the augmentation `ε : R₊(M) → M` of the Singer construction induces isomorphisms

  `Tor_{s,t}^A(𝔽_p, R₊(M)) ≅ Tor_{s,t}^A(𝔽_p, M)`

for all `s` and `t`, where `Tor_{s,t}` is the degree-`t` piece of the `s`-th derived functor of
`𝔽_p ⊗_A -` on graded modules (`TauCeti.GradedModuleCat.gradedTor`). More generally, `𝔽_p` can be
replaced by any right `A`-module killed by the augmentation ideal. No condition is imposed on `M`.

## Main results

* `TauCeti.SingerModule.OddPrime.isIso_gradedTor_map_gradedAugmentation`: `ε` induces an isomorphism
  on the bigraded `Tor_s^A(K, -)` for all `s`.
* `TauCeti.SingerModule.OddPrime.isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation`:
  `ε` induces an isomorphism on `Tor_{s,t}^A(K, -)` for all `s` and `t`.

## The proof

The ungraded statement is `TauCeti.SingerModule.OddPrime.isIso_balancedTor_map_augmentation`, and
forgetting the internal grading of the bigraded `Tor` gives `Tor` of the underlying modules
(`TauCeti.GradedModuleCat.isIso_gradedTor_map_iff`).

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Theorem 1.3.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe v

namespace TauCeti.SingerModule.OddPrime

open OddPrimeSteenrodAlgebra

variable {p : ℕ} [Fact p.Prime] {K : ModuleCat.{v} (OddPrimeSteenrodAlgebra p)ᵐᵒᵖ}
  (hK : ∀ a ∈ augmentationIdeal p, ∀ x : K, op a • x = 0)

include hK

/-- A right module over the mod `p` Steenrod algebra killed by the augmentation ideal is
concentrated in degree zero: the elements of nonzero degree act on it by zero. -/
theorem op_smul_eq_zero_of_mem_grading :
    ∀ i ≠ 0, ∀ a ∈ OddPrimeSteenrodAlgebra.grading p i, ∀ x : K, op a • x = 0 :=
  fun _ hi a ha ↦ hK a (mem_augmentationIdeal_iff.2 (counit_eq_zero_of_mem_grading hi ha))

/-- **The Singer augmentation and bigraded `Tor`.** Let `K` be a right module over the mod `p`
Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽_p`. Then, for every
graded `A`-module `M`, the augmentation `R₊(M) ⟶ M` of the Singer construction induces an
isomorphism of graded modules from `Tor_s^A(K, R₊(M))` to `Tor_s^A(K, M)` for all `s`. -/
theorem isIso_gradedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) (s : ℕ) :
    IsIso ((GradedModuleCat.gradedTor K (op_smul_eq_zero_of_mem_grading hK) s).map
      ((gradedAugmentation p).app M)) :=
  (GradedModuleCat.isIso_gradedTor_map_iff _ _ _ s).2
    (isIso_balancedTor_map_augmentation (ZMod p) hK M s)

/-- **The Singer augmentation is a `Tor_{s,t}`-equivalence.** Let `K` be a right module over the
mod `p` Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽_p`. Then, for
every graded `A`-module `M`, the augmentation `R₊(M) ⟶ M` of the Singer construction induces an
isomorphism from `Tor_{s,t}^A(K, R₊(M))` to `Tor_{s,t}^A(K, M)` for all `s` and `t`. -/
theorem isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) (s : ℕ) (t : ℤ) :
    IsIso ((GradedModuleCat.toGradedObjectFunctor.map
      ((GradedModuleCat.gradedTor K (op_smul_eq_zero_of_mem_grading hK) s).map
        ((gradedAugmentation p).app M))) t) :=
  (GradedModuleCat.forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff _ _ _ s).2
    (isIso_balancedTor_map_augmentation (ZMod p) hK M s) t

end TauCeti.SingerModule.OddPrime
