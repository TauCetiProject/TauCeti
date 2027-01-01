/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.CycleChainMap
public import TauCeti.CategoryTheory.DG.CochainComplex.Shift.Basic

/-!
# Shifts of complex-valued DG functors

Postcomposition with the signed DG shift shifts the chain maps on degree-zero cycles.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe v u w

variable (R : Type v) [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  {B : Type w} [DGCategory R B]

namespace DGFunctor

variable (M : DGFunctor R B (CochainComplex A ℤ)) (n : ℤ)

/-- Shift the values of a DG functor, including the Koszul sign on homogeneous arrows. -/
abbrev shift : DGFunctor R B (CochainComplex A ℤ) :=
  ⟨M.toEnrichedFunctor.comp _ (CochainComplexDG.shiftFunctor R n)⟩

/-- A shifted functor sends a degree-zero cycle to the shift of its chain map. -/
@[simp↓]
theorem cycleChainMap_shift {X Y : B} (f : dgCycles R X Y) :
    (shift R M n).toEnrichedFunctor.cycleChainMap f =
      (M.toEnrichedFunctor.cycleChainMap f)⟦n⟧' := by
  apply CochainComplex.HomComplex.Cochain.ofHom_injective
  -- The shifted source and target compute to the shifts of the two values.
  erw [EnrichedFunctor.ofHom_cycleChainMap, ← CochainComplexDG.dgMap_shiftFunctor_ofHom R,
    EnrichedFunctor.ofHom_cycleChainMap]
  exact EnrichedFunctor.comp_dgMap _ _ _

end DGFunctor

end TauCeti
