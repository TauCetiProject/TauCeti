/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Solvable.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.Torus.SolvableRadical
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Proper homogeneous schemes of a torus

Over an algebraically closed field, the only proper reduced homogeneous scheme of a torus
is the point. In particular every projective homogeneous torus variety is isomorphic to the
base scheme. The criterion concerns the structure morphism of the scheme with its given
action, and imposes no smoothness assumption on its scheme-theoretic stabilizer.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)))
    (X.asOver (Spec (CommRingCat.of k)))]
  [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)), g • x = y)

include x htrans

/-- The only proper reduced homogeneous scheme of a torus over an algebraically closed
field is the point, as a scheme over that field. -/
theorem isProper_iff_isIso_of_torus (hG : torusCommHopfAlgProperty k G) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      IsIso (X ↘ Spec (CommRingCat.of k)) :=
  isProper_iff_isIso_of_solvableRadicalDefiningIdeal_eq_bot G x htrans
    hG.solvableRadicalDefiningIdeal_eq_bot

/-- The only projective reduced homogeneous scheme of a torus over an algebraically closed
field is the point. Conversely the point is projective. -/
theorem isProjectiveOver_iff_isIso_of_torus (hG : torusCommHopfAlgProperty k G) :
    X.IsProjectiveOver k ↔ IsIso (X ↘ Spec (CommRingCat.of k)) := by
  have := (smoothCommHopfAlgProperty_iff _).mp hG.smooth
  let : IsReduced G := isReduced_of_smooth k G
  constructor
  · intro hprojective
    exact (isProper_iff_isIso_of_torus G x htrans hG).mp inferInstance
  · intro hiso
    exact (isProjectiveOver_iff_isProper_of_transitive G x htrans).mpr inferInstance

end TauCeti.SchemeAction
