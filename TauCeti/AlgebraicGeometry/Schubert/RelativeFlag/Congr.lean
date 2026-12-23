/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Basic

/-!
# Flag bundles with equal lists of ranks

Let `E` be a quasi-coherent module on a scheme `X`. Two lists of quotient ranks
`q : Fin n → ℕ` and `r : Fin m → ℕ` with `n = m` and the same entries give the same flag
bundle of `E`. When the lengths agree only by a computation, for instance the number of steps
inserted in a gap of a flag, the two lists have different types. The isomorphism
`AlgebraicGeometry.Scheme.Modules.flagBundleCongr` over `X` compares their flag bundles. It
matches the steps at corresponding positions.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.flagBundleCongr E h hr`: the isomorphism over `X` from the flag
  bundle of ranks `q` to that of ranks `r`, for `h : n = m` and `hr : ∀ i, q i = r (i.cast h)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flagBundleCongr_hom_left_flagBundleπ` and
  `AlgebraicGeometry.Scheme.Modules.flagBundleCongr_inv_left_flagBundleπ`: the comparison on each
  step.
* `AlgebraicGeometry.Scheme.Modules.flagBundleCongr_refl`, `flagBundleCongr_symm` and
  `flagBundleCongr_trans`: compatibility with identities, inverses and composition.

## Source

Adapted from the comparisons of flag bundles with computed lists of ranks in Richard Eager's
unpublished Lean formalization of Grassmannians (`Grassmannians.Refinement.RelativeEnds` and
`Grassmannians.Refinement.OrderedRanks.flagBundle_complete`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {n m l : ℕ}
  {q : Fin n → ℕ} {r : Fin m → ℕ} {s : Fin l → ℕ}

/-- Flag bundles whose lists of ranks have equal lengths and equal entries are isomorphic
over the base. -/
noncomputable def flagBundleCongr (h : n = m) (hr : ∀ i, q i = r (i.cast h)) :
    Over.mk (E.flagBundleToBase q) ≅ Over.mk (E.flagBundleToBase r) :=
  eqToIso (by subst h; obtain rfl : q = r := funext hr; rfl)

/-- For the same list the comparison is the identity. -/
@[simp]
theorem flagBundleCongr_refl (h : n = n) (hr : ∀ i, q i = q (i.cast h)) :
    flagBundleCongr E h hr = Iso.refl _ :=
  eqToIso_refl _

/-- The inverse comparison is the comparison of the lists in the other order. -/
theorem flagBundleCongr_symm (h : n = m) (hr : ∀ i, q i = r (i.cast h)) :
    (flagBundleCongr E h hr).symm =
      flagBundleCongr E h.symm fun i ↦ (hr (i.cast h.symm)).symm := by
  ext
  simp [flagBundleCongr]

/-- Comparing two lists through a third is the direct comparison. -/
theorem flagBundleCongr_trans (h : n = m) (hr : ∀ i, q i = r (i.cast h))
    (h' : m = l) (hs : ∀ i, r i = s (i.cast h')) :
    flagBundleCongr E h hr ≪≫ flagBundleCongr E h' hs =
      flagBundleCongr E (h.trans h') fun i ↦ (hr i).trans (hs (i.cast h)) :=
  eqToIso_trans _ _

/-- The comparison lies over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleCongr_hom_left_toBase (h : n = m) (hr : ∀ i, q i = r (i.cast h)) :
    (flagBundleCongr E h hr).hom.left ≫ E.flagBundleToBase r = E.flagBundleToBase q :=
  Over.w (flagBundleCongr E h hr).hom

/-- The inverse comparison lies over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleCongr_inv_left_toBase (h : n = m) (hr : ∀ i, q i = r (i.cast h)) :
    (flagBundleCongr E h hr).inv.left ≫ E.flagBundleToBase q = E.flagBundleToBase r :=
  Over.w (flagBundleCongr E h hr).inv

/-- The step at position `i` of the target is the step at the same position of the source. -/
@[reassoc (attr := simp)]
theorem flagBundleCongr_hom_left_flagBundleπ (h : n = m) (hr : ∀ i, q i = r (i.cast h))
    (i : Fin m) :
    (flagBundleCongr E h hr).hom.left ≫ E.flagBundleπ r i =
      E.flagBundleπ q (i.cast h.symm) ≫
        eqToHom (congrArg E.grassmannian (hr (i.cast h.symm))) := by
  subst h
  obtain rfl : q = r := funext hr
  simp

/-- The inverse comparison identifies the steps at the same position. -/
@[reassoc (attr := simp)]
theorem flagBundleCongr_inv_left_flagBundleπ (h : n = m) (hr : ∀ i, q i = r (i.cast h))
    (i : Fin n) :
    (flagBundleCongr E h hr).inv.left ≫ E.flagBundleπ q i =
      E.flagBundleπ r (i.cast h) ≫ eqToHom (congrArg E.grassmannian (hr i).symm) := by
  subst h
  obtain rfl : q = r := funext hr
  simp

end AlgebraicGeometry.Scheme.Modules
