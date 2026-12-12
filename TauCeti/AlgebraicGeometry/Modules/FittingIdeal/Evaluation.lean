/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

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

-- The specialized head lets instance search find the scheme from the counit morphism.
local instance isQuasicoherent_cokernel_counit {Y Z : Scheme.{u}} (p : Y ⟶ Z) (N : Y.Modules)
    [N.IsQuasicoherent] [((pushforward p).obj N).IsQuasicoherent] :
    (cokernel ((pullbackPushforwardAdjunction p).counit.app N)).IsQuasicoherent :=
  isQuasicoherent_cokernel (X := Y) (M := (pullback p).obj ((pushforward p).obj N))
    (N := N) ((pullbackPushforwardAdjunction p).counit.app N)

local instance isFiniteType_cokernel_counit {Y Z : Scheme.{u}} (p : Y ⟶ Z) (N : Y.Modules)
    [N.IsFiniteType] :
    (cokernel ((pullbackPushforwardAdjunction p).counit.app N)).IsFiniteType :=
  isFiniteType_cokernel (X := Y) (N := N) ((pullbackPushforwardAdjunction p).counit.app N)

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The ideals defining the degeneracy loci of evaluation pull back to the corresponding
ideals for the changed family. The base change map on the direct image must be invertible.
Use `isQuasicoherent_pushforward_of_isIso_pushforwardBaseChange` to obtain quasi-coherence of
the changed direct image from quasi-coherence of the original one. -/
theorem fittingIdeal_cokernel_counit_baseChange (w : CommSq g' f' f g) (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] [((pushforward f).obj M).IsQuasicoherent]
    [((pushforward f').obj ((pullback g').obj M)).IsQuasicoherent]
    [IsIso ((pushforwardBaseChange w).app M)] (k : ℕ) :
    (cokernel ((pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M))).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      ((cokernel ((pullbackPushforwardAdjunction f).counit.app M)).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k).comap g' := by
  let ev : (pullback f).obj ((pushforward f).obj M) ⟶ M :=
    (pullbackPushforwardAdjunction f).counit.app M
  let e := pullbackCounitArrowIso w M
  let eCoker : cokernel ((pullback g').map ev) ≅
      cokernel ((pullbackPushforwardAdjunction f').counit.app ((pullback g').obj M)) :=
    cokernel.mapIso _ _ (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) e.hom.w.symm
  exact (fittingIdeal_congr _ eCoker.symm k).trans
    (fittingIdeal_cokernel_pullback g' (M := (pullback f).obj ((pushforward f).obj M)) ev k)

end AlgebraicGeometry.Scheme.Modules
