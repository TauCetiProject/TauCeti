/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel

/-!
# Base change of the degeneracy loci of evaluation

The Fitting ideals of the cokernel of the evaluation map `f^* f_* M ⟶ M` commute
with base change whenever the direct-image comparison is invertible. In particular the
closed subscheme where evaluation fails to generate is obtained by base change.
-/

public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The ideals defining the degeneracy loci of evaluation pull back to the corresponding
ideals for the changed family. The base change map on the direct image must be invertible.
The changed direct image inherits quasi-coherence through that isomorphism. -/
theorem fittingIdeal_cokernel_counit_baseChange (w : CommSq g' f' f g) (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [((pushforward f).obj M).IsQuasicoherent]
    [IsIso ((pushforwardBaseChange w).app M)] (k : ℕ) :
    letI := isQuasicoherent_pushforward_of_isIso_pushforwardBaseChange w M
    (cokernel ((pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M))).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      ((cokernel ((pullbackPushforwardAdjunction f).counit.app M)).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k).comap g' := by
  have := isQuasicoherent_pushforward_of_isIso_pushforwardBaseChange w M
  let ev : (pullback f).obj ((pushforward f).obj M) ⟶ M :=
    (pullbackPushforwardAdjunction f).counit.app M
  have : (cokernel ((pullback g').map ev)).IsQuasicoherent :=
    isQuasicoherent_cokernel (X := X') ((pullback g').map ev)
  have : (cokernel ((pullback g').map ev)).IsFiniteType :=
    isFiniteType_cokernel (X := X') ((pullback g').map ev)
  let e := pullbackCounitArrowIso w M
  exact (fittingIdeal_cokernel_congr (f := (pullback g').map ev)
    (g := (pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M))
    (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm k).symm.trans
    (fittingIdeal_cokernel_pullback g' (M := (pullback f).obj ((pushforward f).obj M)) ev k)

end AlgebraicGeometry.Scheme.Modules
