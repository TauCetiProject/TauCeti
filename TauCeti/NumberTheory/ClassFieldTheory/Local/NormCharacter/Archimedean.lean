/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Basic
public import TauCeti.RingTheory.Norm.Archimedean
import TauCeti.Topology.Algebra.Group.Units.Real
/-! # Norm characters over ℝ

For every finite field extension of ℝ the norm character is continuous.
In degree two it is the sign of a real unit. -/
public section
namespace TauCeti.ClassFieldTheory
variable (L : Type*) [Field L] [Algebra ℝ L]
/-- The norm character of a quadratic field extension of ℝ is the sign of a real unit. -/
theorem normCharacter_real_of_isQuadraticExtension [Algebra.IsQuadraticExtension ℝ L] :
    normCharacter ℝ L =
      (Units.posSubgroup ℝ).signIndicatorHom (Units.index_posSubgroup ℝ).dvd := by
  ext a : 1
  have h := index_normGroup_real_dvd_two L
  rw [normGroup_def] at h
  rw [normCharacter_apply_of_index_dvd_two h, Subgroup.signIndicatorHom_apply,
    ← normGroup_def, normGroup_real_of_isQuadraticExtension]
/-- The real norm character is continuous into the discrete group of integer signs. -/
theorem continuous_normCharacter_real [FiniteDimensional ℝ L] :
    Continuous (normCharacter ℝ L) := by
  rw [continuous_normCharacter_iff ℝ L (index_normGroup_real_dvd_two L), normGroup_real_eq]
  split
  · exact isOpen_univ
  · exact Units.isOpen_posSubgroup_real
end TauCeti.ClassFieldTheory
