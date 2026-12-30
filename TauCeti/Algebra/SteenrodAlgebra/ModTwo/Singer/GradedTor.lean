/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Tor
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Graded
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Tor

/-!
# The Singer augmentation and bigraded `Tor`

Let `A` be the mod 2 Steenrod algebra and `M` a graded `A`-module. This file proves that the
augmentation `ε : R₊(M) → M` of the Singer construction induces isomorphisms

  `Tor_{s,t}^A(𝔽₂, R₊(M)) ≅ Tor_{s,t}^A(𝔽₂, M)`

for all `s` and `t`, where `Tor_{s,t}` is the degree-`t` piece of the `s`-th derived functor of
`𝔽₂ ⊗_A -` on graded modules (`TauCeti.GradedModuleCat.gradedTor`). More generally, `𝔽₂` can be
replaced by any graded right `A`-module `K` killed by the augmentation ideal. An ungraded such
module, for example `𝔽₂`, is graded by placing it in degree zero, by
`TauCeti.gradedSMul_trivialGrading_of_smul_eq_zero` and
`TauCeti.ModTwoSteenrodAlgebra.op_smul_eq_zero_of_mem_grading`. No condition is imposed on `M`.

## Main results

* `TauCeti.SingerModule.ModTwo.isIso_gradedTor_map_gradedAugmentation`: `ε` induces an isomorphism
  on the bigraded `Tor_s^A(K, -)` for all `s`.
* `TauCeti.SingerModule.ModTwo.isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation`:
  `ε` induces an isomorphism on `Tor_{s,t}^A(K, -)` for all `s` and `t`.
* `isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation_restrictScalars_counit`:
  the case of a vector space `K` over `𝔽₂` on which `A` acts through its augmentation, placed in
  degree zero, such as `𝔽₂` itself.

## The proof

The ungraded statement is `TauCeti.SingerModule.ModTwo.isIso_balancedTor_map_augmentation`, and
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

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

variable {K : ModuleCat.{v} ModTwoSteenrodAlgebraᵐᵒᵖ}
  (hK : ∀ a ∈ augmentationIdeal, ∀ x : K, op a • x = 0)

attribute [local instance] BalancedTensorProduct.moduleRight

include hK in
/-- The ungraded `Tor`-equivalence, stated for the underlying map of the graded augmentation. -/
private theorem isIso_balancedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) (s : ℕ) :
    IsIso (((BalancedTor.{v} (ZMod 2) ModTwoSteenrodAlgebra s).obj K).map
      (GradedModuleCat.toModuleCat.map (gradedAugmentation.app M))) := by
  rw [GradedModuleCat.toModuleCat_map, hom_gradedAugmentation_app]
  -- The objects `toModuleCat.obj (gradedFunctor.obj M)` and `toModuleCat.obj M` are by definition
  -- `ModuleCat.of _ (SingerModule M)` and `ModuleCat.of _ M`.
  exact isIso_balancedTor_map_augmentation (ZMod 2) hK M s

variable (G : InternalGrading (ZMod 2) K ℤ)
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition ModTwoSteenrodAlgebra.grading).opposite.piece G.piece]

include hK

/-- **The Singer augmentation and bigraded `Tor`.** Let `K` be a graded right module over the
mod 2 Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽₂`. Then, for
every graded `A`-module `M`, the augmentation `R₊(M) ⟶ M` of the Singer construction induces an
isomorphism of graded modules from `Tor_s^A(K, R₊(M))` to `Tor_s^A(K, M)` for all `s`. -/
theorem isIso_gradedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) (s : ℕ) :
    IsIso ((GradedModuleCat.gradedTor K G s).map (gradedAugmentation.app M)) :=
  (GradedModuleCat.isIso_gradedTor_map_iff _ _ _ s).2
    (isIso_balancedTor_map_gradedAugmentation hK M s)

/-- **The Singer augmentation is a `Tor_{s,t}`-equivalence.** Let `K` be a graded right module
over the mod 2 Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽₂`.
Then, for every graded `A`-module `M`, the augmentation `R₊(M) ⟶ M` of the Singer construction
induces an isomorphism from `Tor_{s,t}^A(K, R₊(M))` to `Tor_{s,t}^A(K, M)` for all `s` and `t`. -/
theorem isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) (s : ℕ) (t : ℤ) :
    IsIso ((GradedModuleCat.toGradedObjectFunctor.map
      ((GradedModuleCat.gradedTor K G s).map (gradedAugmentation.app M))) t) :=
  (GradedModuleCat.forall_isIso_toGradedObjectFunctor_map_gradedTor_map_iff _ _ _ s).2
    (isIso_balancedTor_map_gradedAugmentation hK M s) t

omit hK in
/-- **The Singer augmentation is a `Tor_{s,t}(V, -)`-equivalence.** Let `V` be a vector space over
`𝔽₂`, for example `𝔽₂` itself, regarded as a right module over the mod 2 Steenrod algebra `A`
through the augmentation `A → 𝔽₂` and placed in degree zero. Then, for every graded `A`-module `M`,
the augmentation `R₊(M) ⟶ M` of the Singer construction induces an isomorphism from
`Tor_{s,t}^A(V, R₊(M))` to `Tor_{s,t}^A(V, M)` for all `s` and `t`. -/
theorem isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation_restrictScalars_counit
    (V : ModuleCat.{v} (ZMod 2)ᵐᵒᵖ)
    (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading) (s : ℕ) (t : ℤ) :
    IsIso ((GradedModuleCat.toGradedObjectFunctor.map
      ((GradedModuleCat.gradedTor ((ModuleCat.restrictScalars counit.toRingHom.op).obj V)
        (InternalGrading.ofDecomposition (trivialGrading (ZMod 2) _)) s).map
          (gradedAugmentation.app M))) t) :=
  isIso_toGradedObjectFunctor_map_gradedTor_map_gradedAugmentation
    (fun _ ha ↦ ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
      (by simp [mem_augmentationIdeal_iff.1 ha])) _ M s t

end TauCeti.SingerModule.ModTwo
