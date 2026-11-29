/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight

/-!
# Schur modules on the unitary group

Weyl's unitarian trick preserves irreducibility and distinguishes the nonzero Schur modules
by their Young diagrams after restriction from `GL n ℂ` to `U(n)`.
-/

public section

open Representation

namespace TauCeti

/-- The restriction of a Schur module to `U(n)` is irreducible exactly when its diagram has
at most `n` rows. -/
@[simp] theorem isIrreducible_weylRepOfShape_comp_toUnits_iff {n : ℕ} {μ : YoungDiagram} :
    Representation.IsIrreducible (k := ℂ) (V := (weylModuleOfShape ℂ n μ).toSubmodule)
      ((weylRepOfShape ℂ n μ).comp Unitary.toUnits) ↔ μ.colLen 0 ≤ n :=
  (isPolynomialRep_weylRepOfShape n μ).isRationalRep.isIrreducible_comp_toUnits_iff.trans
    (isIrreducible_weylRepOfShape_iff μ)

/-- On the unitary group, a nonzero Schur module still determines its shape. -/
theorem nonempty_equiv_weylRepOfShape_comp_toUnits_iff {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ n μ).comp Unitary.toUnits)
      ((weylRepOfShape ℂ n ν).comp Unitary.toUnits)) ↔ μ = ν := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  have hρ := (isPolynomialRep_weylRepOfShape n μ).isRationalRep
  have hσ := (isPolynomialRep_weylRepOfShape n ν).isRationalRep
  refine (nonempty_equiv_weylRepOfShape_iff ℂ hμ).mp ⟨.mk e.toLinearEquiv fun g ↦ ?_⟩
  apply LinearMap.ext
  exact (IsRationalRep.isIntertwiningMap_of_comp_toUnits
    (W := (weylModuleOfShape ℂ n μ).toSubmodule)
    (W' := (weylModuleOfShape ℂ n ν).toSubmodule) hρ hσ
    ⟨fun u x ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' u) x⟩).isIntertwining g

end TauCeti
