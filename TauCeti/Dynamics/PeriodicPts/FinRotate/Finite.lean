/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Dynamics.PeriodicPts.FinRotate
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# Cyclic enumeration of an orbit in a finite type

A self-map of a finite nonempty type has a periodic point, and the orbit of this point is a finite
sequence without repetitions that the map permutes cyclically. This file states it for a map
`g ∘ f` that goes through a second type `T`, in which the images under `f` do not repeat either: if
`g ∘ f` has no fixed points, this is a cycle that alternates between the two types.
-/

public section

namespace Function

/-- If `f : S → T` and `g : T → S` satisfy `g (f s) ≠ s` for all `s` in the finite nonempty type
`S`, then some points `s 0, …, s (k - 1)`, `2 ≤ k`, are permuted cyclically by `g ∘ f`, and neither
they nor their images under `f` repeat. -/
theorem exists_injective_finRotate_eq {S T : Type*} [Finite S] [Nonempty S] (f : S → T)
    (g : T → S) (hfg : ∀ s, g (f s) ≠ s) : ∃ (k : ℕ) (s : Fin k → S), 2 ≤ k ∧ Injective s ∧
      Injective (f ∘ s) ∧ ∀ t, s (finRotate k t) = g (f (s t)) := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ periodicPts (g ∘ f) :=
    ⟨_, iterate_mem_periodicPts_of_card_le le_rfl (Classical.arbitrary S)⟩
  have hinj : Injective fun t : Fin (minimalPeriod (g ∘ f) y) => (g ∘ f)^[t] y := fun s t h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod s.isLt t.isLt h)
  have hrot (t : Fin (minimalPeriod (g ∘ f) y)) :
      (g ∘ f)^[finRotate _ t] y = g (f ((g ∘ f)^[t] y)) :=
    (iterate_finRotate (g ∘ f) y rfl t).symm
  refine ⟨_, _, ?_, hinj, fun s t h => (finRotate _).injective (hinj ?_), hrot⟩
  · have h0 := minimalPeriod_pos_of_mem_periodicPts hy
    have h1 : minimalPeriod (g ∘ f) y ≠ 1 := fun h =>
      hfg y (minimalPeriod_eq_one_iff_isFixedPt.1 h)
    omega
  · simpa only [hrot, comp_apply] using congrArg g h

end Function
