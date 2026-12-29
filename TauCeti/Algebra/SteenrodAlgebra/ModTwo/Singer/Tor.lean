/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Coinvariants
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.BalancedTor.LongExact
import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Flat
import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Functor
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The Singer augmentation is a `Tor`-equivalence

Let `A` be the mod 2 Steenrod algebra with augmentation ideal `I`, and let `M` be any `A`-module.
This file proves that the augmentation `ε : R₊(M) → M` of the Singer construction induces
isomorphisms

  `Tor_n^A(𝔽₂, R₊(M)) ≅ Tor_n^A(𝔽₂, M)`

for all `n`. More generally, `𝔽₂` can be replaced by any right `A`-module `K` with `K I = 0`. No
condition is imposed on `M`, and no grading is used.

## Main results

* `TauCeti.SingerModule.ModTwo.isIso_balancedTor_map_augmentation`: `ε` induces an isomorphism on
  `Tor_n^A(K, -)` for all `n`.
* `TauCeti.SingerModule.ModTwo.isIso_balancedTor_map_augmentation_restrictScalars_counit`: the case
  of a vector space `K` over `𝔽₂` on which `A` acts through its augmentation, such as `𝔽₂` itself.

## The proof

The Singer construction is an exact functor, and `ε` is a natural transformation from it to the
identity functor. So the statement is a case of `TauCeti.isIso_balancedTor_map_app`, where the
dimension shift is carried out. Its hypotheses are that `R₊(P)` is flat for `P` projective, which is
`TauCeti.SingerModule.ModTwo.balancedFlat`, and that `ε` is injective modulo `I`, which follows from
`I • ker ε = ker ε`.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Theorem 1.3 and Section 2.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe v t

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

variable (R : Type t) [CommRing R] [Algebra R ModTwoSteenrodAlgebra]
  {K : ModuleCat.{v} ModTwoSteenrodAlgebraᵐᵒᵖ}
  (hK : ∀ a ∈ augmentationIdeal, ∀ x : K, op a • x = 0)

include hK

/-- **The Singer augmentation is a `Tor`-equivalence.** Let `K` be a right module over the mod 2
Steenrod algebra `A` which is killed by the augmentation ideal, for example `𝔽₂`. Then, for every
`A`-module `M`, the augmentation `R₊(M) → M` of the Singer construction induces an isomorphism from
`Tor_n^A(K, R₊(M))` to `Tor_n^A(K, M)` for all `n`. -/
theorem isIso_balancedTor_map_augmentation (M : Type v) [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (n : ℕ) :
    IsIso (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj K).map
      (ModuleCat.ofHom (augmentation (M := M)))) :=
  isIso_balancedTor_map_app R augmentationNatTrans hK (fun _ _ ↦ inferInstance)
    (fun P _ ↦ inferInstanceAs (Module.BalancedFlat _ (SingerModule P)))
    (fun _ _ ↦ augmentationIdeal_smul_ker_augmentation.ge.trans (Submodule.smul_mono le_rfl le_top))
    (.of _ M) n

omit hK in
/-- Let `V` be a vector space over `𝔽₂`, regarded as a right module over the mod 2 Steenrod algebra
`A` through the augmentation `A → 𝔽₂`. Then, for every `A`-module `M`, the augmentation `R₊(M) → M`
of the Singer construction induces an isomorphism from `Tor_n^A(V, R₊(M))` to `Tor_n^A(V, M)` for
all `n`. -/
theorem isIso_balancedTor_map_augmentation_restrictScalars_counit
    (V : ModuleCat.{v} (ZMod 2)ᵐᵒᵖ) (M : Type v) [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (n : ℕ) :
    IsIso (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj
      ((ModuleCat.restrictScalars counit.toRingHom.op).obj V)).map
        (ModuleCat.ofHom (augmentation (M := M)))) :=
  isIso_balancedTor_map_augmentation R
    (fun _ ha ↦ ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
      (by simp [mem_augmentationIdeal_iff.1 ha])) M n

end TauCeti.SingerModule.ModTwo
