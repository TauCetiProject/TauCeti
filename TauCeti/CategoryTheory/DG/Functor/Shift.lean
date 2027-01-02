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
@[expose] def shift : DGFunctor R B (CochainComplex A ℤ) :=
  ⟨M.toEnrichedFunctor.comp _ (CochainComplexDG.shiftFunctor R n)⟩

/-- Shifting a DG functor shifts each of its values. -/
@[simp]
theorem shift_obj (X : B) :
    (shift R M n).toEnrichedFunctor.obj X = (M.toEnrichedFunctor.obj X)⟦n⟧ :=
  (rfl)

/-- On homogeneous arrows the shifted functor applies the signed DG shift. -/
@[simp]
theorem dgMap_shift {X Y : B} {p : ℤ} (f : DGHom R p X Y) :
    (shift R M n).toEnrichedFunctor.dgMap p f =
      (CochainComplexDG.shiftFunctor R n).dgMap p (M.toEnrichedFunctor.dgMap p f) :=
  EnrichedFunctor.comp_dgMap _ _ f

/-- A shifted functor sends a degree-zero cycle to the shift of its chain map. -/
@[simp↓]
theorem cycleChainMap_shift {X Y : B} (f : dgCycles R X Y) :
    (shift R M n).toEnrichedFunctor.cycleChainMap f =
      (M.toEnrichedFunctor.cycleChainMap f)⟦n⟧' := by
  apply CochainComplex.HomComplex.Cochain.ofHom_injective
  rw [EnrichedFunctor.ofHom_cycleChainMap, dgMap_shift,
    ← EnrichedFunctor.ofHom_cycleChainMap]
  exact CochainComplexDG.dgMap_shiftFunctor_ofHom R n _

end DGFunctor

end TauCeti
