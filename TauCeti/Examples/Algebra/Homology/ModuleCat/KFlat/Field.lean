/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Field
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# A K-flat complex over a field which is bounded on no side

Over a field `k`, the complex with `k` in every integer degree and zero differentials is K-flat,
and it is bounded neither above nor below. So `CochainComplex.isKFlat_of_isVonNeumannRegularRing`
applies to complexes which the criteria for bounded above complexes of flat modules do not reach.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.FieldKFlat

/-- The complex with the ring `R` in every integer degree and zero differentials. -/
abbrev complex (R : Type u) [Ring R] : CochainComplex (ModuleCat.{u} R) ℤ :=
  graded (.up ℤ) fun _ ↦ ModuleCat.of R R

example (k : Type u) [Field k] : (complex k).IsKFlat := inferInstance

example (k : Type u) [Field k] :
    MorphismProperty.IsMonoidal (quasiIso (ModuleCat.{u} k) (.up ℤ)) := inferInstance

variable (R : Type u) [Ring R] [Nontrivial R]

/-- The complex with `R` in every degree is not bounded above. -/
theorem not_isStrictlyLE_complex (n : ℤ) : ¬ (complex R).IsStrictlyLE n := fun _ ↦
  not_subsingleton R (ModuleCat.subsingleton_of_isZero
    ((complex R).isZero_of_isStrictlyLE n (n + 1)))

/-- The complex with `R` in every degree is not bounded below. -/
theorem not_isStrictlyGE_complex (n : ℤ) : ¬ (complex R).IsStrictlyGE n := fun _ ↦
  not_subsingleton R (ModuleCat.subsingleton_of_isZero
    ((complex R).isZero_of_isStrictlyGE n (n - 1)))

end TauCeti.FieldKFlat
