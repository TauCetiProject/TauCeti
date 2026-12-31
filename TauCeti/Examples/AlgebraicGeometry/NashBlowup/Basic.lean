/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic

/-!
# Checks for the Nash blowup

* The projection of the Nash blowup is proper, for every scheme locally of finite type over a field
  and every `d`.
* Over the smooth locus of dimension `d` the Nash blowup is the smooth locus itself.
* The Nash blowup of `Spec k` in dimension `0` is `Spec k`.
* The Nash blowup of `Spec k` in dimension `1` is empty, so its projection to `Spec k` is not a
  modification, although the smooth locus of `Spec k` is dense: in
  `TauCeti.AlgebraicGeometry.isModification_nashBlowupHom` it is the smooth locus of dimension `d`
  that has to be dense.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NashBlowupExample

variable (k : Type u) [Field k]

-- **Check.** The projection of the Nash blowup is proper.
example (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (d : ℕ) :
    IsProper (nashBlowupHom k X d) :=
  inferInstance

-- **Check.** The Nash blowup of the smooth locus of dimension `d` is the smooth locus.
example (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ) :
    IsIso (nashBlowupHom R (smoothLocusOfDim R X d) d) :=
  inferInstance

/-- `Spec k` as a scheme over itself. -/
noncomputable local instance overSelf : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩

/-- `Spec k` is étale over itself. -/
local instance etale_overSelf : Etale (Spec (.of k) ↘ Spec (.of k)) :=
  inferInstanceAs (Etale (𝟙 (Spec (.of k))))

-- **Check.** The Nash blowup of `Spec k` in dimension `0` is `Spec k`.
example : IsIso (nashBlowupHom k (Spec (.of k)) 0) :=
  inferInstance

/-- **Check.** The Nash blowup of `Spec k` in dimension `1` is empty. -/
theorem isEmpty_nashBlowup_one : IsEmpty (nashBlowup k (Spec (.of k)) 1) :=
  isEmpty_nashBlowup k _ 1 one_ne_zero

/-- **Check.** The projection of the Nash blowup of `Spec k` in dimension `1` is not a
modification. -/
theorem not_isModification_nashBlowupHom_one :
    ¬ IsModification (nashBlowupHom k (Spec (.of k)) 1) := fun _ ↦ by
  have := isEmpty_nashBlowup_one k
  obtain ⟨x⟩ := (nashBlowupHom k (Spec (.of k)) 1).denseRange.nonempty_iff.mpr inferInstance
  exact isEmptyElim x

end TauCeti.NashBlowupExample
