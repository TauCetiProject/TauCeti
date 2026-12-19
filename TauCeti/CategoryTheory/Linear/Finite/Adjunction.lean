/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import TauCeti.CategoryTheory.Linear.Finite.Adjoint
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Right adjoints between finite linear categories

A right exact linear functor between finite linear abelian categories has a right adjoint.
Finite generation and the ascending chain condition supply actual representing quotients;
the finite-dimensional Hom spaces in the target supply their finite evaluation maps.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe v u v' u'

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
  (hC : IsFiniteLinear k C) (hD : IsFiniteLinear k D) (F : C ⥤ D)
  [F.Linear k] [PreservesFiniteColimits F]

include hC hD in
/-- A right exact linear functor between finite linear categories has a right adjoint. -/
theorem IsFiniteLinear.isLeftAdjoint_of_preservesFiniteColimits : F.IsLeftAdjoint := by
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let _ := F.additive_of_preservesBinaryBiproducts
  let _ := hC.isNoetherianObject
  obtain ⟨G, _, _, hgen⟩ := isFiniteLinear_iff_exists_projective_generator.mp hC
  let _ : ∀ Y : D, FiniteDimensional k (F.obj G ⟶ Y) := hD.finite_hom (F.obj G)
  exact F.isLeftAdjoint_of_finite_generator (k := k) G hgen

/-- The actual right adjoint supplied by finiteness and right exactness. -/
noncomputable def finiteLinearRightAdjoint : D ⥤ C := by
  let _ := hC.isLeftAdjoint_of_preservesFiniteColimits hD F
  exact F.rightAdjoint

/-- The finite linear right adjoint is right adjoint to the given right exact functor. -/
noncomputable def finiteLinearAdjunction : F ⊣ finiteLinearRightAdjoint hC hD F := by
  let _ := hC.isLeftAdjoint_of_preservesFiniteColimits hD F
  exact Adjunction.ofIsLeftAdjoint F

end TauCeti
