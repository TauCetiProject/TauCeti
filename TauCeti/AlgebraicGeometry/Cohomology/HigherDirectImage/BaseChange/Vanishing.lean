/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated

/-!
# Higher direct image base change above the vanishing bound

For a quasi-compact quasi-separated morphism to a quasi-compact scheme, the canonical comparison
for higher direct images of quasi-coherent modules is an isomorphism in sufficiently high degrees.
One bound works for every Cartesian square, including over a nonflat morphism: the two sides of
the comparison both vanish.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The canonical higher direct image base change map is invertible in degrees above a single
bound depending only on the original quasi-compact quasi-separated morphism to a quasi-compact
scheme, for all quasi-coherent coefficients and all base changes. -/
theorem exists_isIso_higherDirectImageBaseChange_app {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ, ∀ {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X},
      (H : IsPullback g' f' f g) → ∀ (F : X.Modules) [F.IsQuasicoherent] (p : ℕ), N ≤ p →
        IsIso ((TauCeti.AlgebraicGeometry.higherDirectImageBaseChange H.w p).app F) := by
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage_of_isPullback
  refine ⟨N, fun {X' S' f' g g'} H F _ p hp ↦ ?_⟩
  exact ((Scheme.Modules.pullback g).map_isZero (hN (IsPullback.id_horiz f) F p hp)).isIso
    (hN H ((Scheme.Modules.pullback g').obj F) p hp) _

end AlgebraicGeometry.Scheme.Hom
