/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Invariant global functions of a scheme with an action

Let `G` be a monoid scheme over `S` acting on an `S`-scheme `X` by `a : G × X ⟶ X`. A global
function `r` on `X` is invariant if `a^♯ r = pr₂^♯ r` on `G × X`. The invariant functions form a
subring of the global functions on `X`.

## Main declarations

* `TauCeti.SchemeAction.invariants G X`: the ring of invariant global functions on `X`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete (2) 34, Springer (1994), Chapter 0, §1.

The definition follows `TauCeti.DescentDatum.invariants`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.SchemeAction

universe u

variable {S : Scheme.{u}} (G : Over S) [MonObj G] (X : Over S) [ModObj G X]

/-- The invariant global functions on `X`: those whose pullbacks along the action `G × X ⟶ X` and
along the projection `G × X ⟶ X` agree. -/
def invariants : Subring Γ(X.left, ⊤) :=
  RingHom.eqLocus γ[G,X].left.appTop.hom (snd G X).left.appTop.hom

variable {G X}

/-- A global function is invariant if and only if its two pullbacks to `G × X` agree. -/
@[simp]
theorem mem_invariants_iff {r : Γ(X.left, ⊤)} :
    r ∈ invariants G X ↔ γ[G,X].left.appTop r = (snd G X).left.appTop r :=
  Iff.rfl

end TauCeti.SchemeAction
