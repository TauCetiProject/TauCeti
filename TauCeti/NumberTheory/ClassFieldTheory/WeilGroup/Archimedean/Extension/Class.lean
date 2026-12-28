/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension.Basic
public import TauCeti.GroupTheory.GroupExtension.Cohomology

/-!
# The class of the real Weil extension

The real Weil extension `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1` is nonsplit and induces the
Galois action on `ℂˣ`. For every normalized section, its factor set represents a
nonzero class in `H²(Gal(ℂ/ℝ), ℂˣ)`.
-/

public section

open TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- The factor set of any normalized section of `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1` has nonzero
class in `H²(Gal(ℂ/ℝ), ℂˣ)` for the Galois action on complex units. -/
theorem _root_.GroupExtension.Section.cohomologyClass_factorSet_weilGroupReal_ne_zero
    (σ : extension.Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ inducesAction_extension).cohomologyClass ≠ 0 := by
  exact (σ.nonempty_splitting_iff_cohomologyClass_factorSet_eq_zero hσ
    inducesAction_extension).not.mp not_nonempty_splitting_extension

end TauCeti.ClassFieldTheory.WeilGroupReal
