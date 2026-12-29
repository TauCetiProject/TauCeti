/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.TorEquivalence
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Graded
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Tor

/-!
# The Singer augmentation at an odd prime is an `Ext`-equivalence

Let `A` be the mod `p` Steenrod algebra at an odd prime `p` and `M` a graded `A`-module. This file
proves that the augmentation `ε : R₊(M) → M` of the Singer construction induces isomorphisms

  `Ext_A^{s,t}(M, N) ≅ Ext_A^{s,t}(R₊(M), N)`

for all `s` and `t` and every graded `A`-module `N` which vanishes below some degree, for example
`N = 𝔽_p`. No condition is imposed on `M`, and `N` need not be finite in each degree. In degree
`s = 0` this is `TauCeti.SingerModule.OddPrime.existsUnique_gradedAugmentation_comp_eq`: every
graded map `R₊(M) → N` factors uniquely through `ε`.

The assumption on `N` cannot be dropped: for `N = R₊(𝔽_p)`, the identity does not factor through
`ε : R₊(𝔽_p) → 𝔽_p`, by `TauCeti.SingerModule.OddPrime.not_exists_comp_augmentation_eq_id`.

## Main results

* `TauCeti.SingerModule.OddPrime.isExtEquivFor_gradedAugmentation`: the augmentation induces
  bijections on `Ext^s(-, N)` in the category of graded modules, for `N` bounded below.
* `TauCeti.SingerModule.OddPrime.bijective_precomp_gradedExt_gradedAugmentation`: the statement for
  the bigraded groups `Ext^{s,t}`.
*
  `TauCeti.SingerModule.OddPrime.bijective_precomp_gradedExt_gradedAugmentation_trivialGradedModule`:
  the case of `N = 𝔽_p`, and of other vector spaces with trivial action.

## The proof

The augmentation induces isomorphisms on `Tor^A(𝔽_p, -)`. As `A` is connected, a map with this
property induces isomorphisms on `Ext_A(-, N)` for all `N` which are bounded below.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Proposition 1.2 and Theorem 1.3.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1, in particular Corollary 3.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian MulOpposite

universe w v

namespace TauCeti.SingerModule.OddPrime

open OddPrimeSteenrodAlgebra

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The field `𝔽_p` as a right module over the mod `p` Steenrod algebra, in the universe `v`. -/
private abbrev trivialRightModule : ModuleCat.{v} (OddPrimeSteenrodAlgebra p)ᵐᵒᵖ :=
  (ModuleCat.restrictScalars counit.toRingHom.op).obj (.of _ (ULift.{v} (ZMod p)ᵐᵒᵖ))

private instance : Nontrivial (trivialRightModule.{v} p) :=
  inferInstanceAs (Nontrivial (ULift.{v} (ZMod p)ᵐᵒᵖ))

private theorem op_smul_trivialRightModule_eq_zero (a : OddPrimeSteenrodAlgebra p)
    (ha : a ∈ positivePart (OddPrimeSteenrodAlgebra.grading p)) (x : trivialRightModule.{v} p) :
    op a • x = 0 :=
  ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
    (by simp [mem_positivePart_grading_iff.1 ha]) x

private theorem isIso_balancedTor_map_gradedAugmentation
    (M : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p)) (n : ℕ) :
    IsIso (((BalancedTor.{v} (ZMod p) (OddPrimeSteenrodAlgebra p) n).obj
      (trivialRightModule p)).map
        (GradedModuleCat.toModuleCat.map ((gradedAugmentation p).app M))) :=
  isIso_balancedTor_map_augmentation_restrictScalars_counit (ZMod p) _ M n

variable [HasExt.{w} (GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p))]
  (M N : GradedModuleCat.{v} (OddPrimeSteenrodAlgebra.grading p))

/-- **The Singer augmentation at an odd prime is an `Ext`-equivalence.** For every graded module `M`
over the mod `p` Steenrod algebra and every graded module `N` which vanishes below some degree, the
augmentation `R₊(M) ⟶ M` induces bijections `Ext^s(M, N) ⟶ Ext^s(R₊(M), N)` for all `s`. -/
theorem isExtEquivFor_gradedAugmentation {b : ℤ} (hN : ∀ d < b, N.grading.piece d = ⊥) :
    IsExtEquivFor.{w} N ((gradedAugmentation p).app M) :=
  GradedModuleCat.isExtEquivFor_of_isIso_balancedTor_map (fun _ ↦ grading_eq_bot_of_neg)
    grading_zero.le op_smul_trivialRightModule_eq_zero (isIso_balancedTor_map_gradedAugmentation M)
    N hN

/-- **The Singer augmentation at an odd prime and bigraded `Ext`.** For every graded module `M` over
the mod `p` Steenrod algebra and every graded module `N` which vanishes below some degree, the
augmentation `R₊(M) ⟶ M` induces bijections `Ext^s(M, N{t}) ⟶ Ext^s(R₊(M), N{t})` for all `s` and
`t`. -/
theorem bijective_precomp_gradedExt_gradedAugmentation {b : ℤ}
    (hN : ∀ d < b, N.grading.piece d = ⊥) (s : ℕ) (t : ℤ) :
    Function.Bijective ((Ext.mk₀ ((gradedAugmentation p).app M)).precomp
      (((GradedModuleCat.shift _) ^ t).functor.obj N) (zero_add s) :
      GradedExt.{w} (GradedModuleCat.shift (OddPrimeSteenrodAlgebra.grading p)) M N s t →
        GradedExt.{w} (GradedModuleCat.shift (OddPrimeSteenrodAlgebra.grading p))
          ((gradedFunctor p).obj M) N s t) :=
  GradedModuleCat.bijective_precomp_gradedExt_of_isIso_balancedTor_map
    (fun _ ↦ grading_eq_bot_of_neg) grading_zero.le op_smul_trivialRightModule_eq_zero
    (isIso_balancedTor_map_gradedAugmentation M) N hN s t

/-- For every graded module `M` over the mod `p` Steenrod algebra, the augmentation `R₊(M) ⟶ M`
induces bijections `Ext^s(M, V{t}) ⟶ Ext^s(R₊(M), V{t})` for all `s` and `t`, where `V` is a vector
space over `𝔽_p` with trivial action in a single degree, for example `𝔽_p` itself. -/
theorem bijective_precomp_gradedExt_gradedAugmentation_trivialGradedModule (V : Type v)
    [AddCommGroup V] [Module (ZMod p) V] (d : ℤ) (s : ℕ) (t : ℤ) :
    Function.Bijective ((Ext.mk₀ ((gradedAugmentation p).app M)).precomp
      (((GradedModuleCat.shift _) ^ t).functor.obj (trivialGradedModule p V d)) (zero_add s) :
      GradedExt.{w} (GradedModuleCat.shift (OddPrimeSteenrodAlgebra.grading p)) M
          (trivialGradedModule p V d) s t →
        GradedExt.{w} (GradedModuleCat.shift (OddPrimeSteenrodAlgebra.grading p))
          ((gradedFunctor p).obj M) (trivialGradedModule p V d) s t) :=
  bijective_precomp_gradedExt_gradedAugmentation M _
    (fun _ he ↦ trivialGradedModule_piece_eq_bot p V d he.ne) s t

end TauCeti.SingerModule.OddPrime
