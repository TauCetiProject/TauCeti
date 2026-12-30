/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Pulling back σ-algebras along iterates

For a σ-algebra `K` on `X` and a map `f : X → X` (or an equivalence `e : X ≃ X`), these lemmas
compare the pullbacks `K.comap (f^[n])` and `K.comap (e.symm^[n])` along iterates.

* `MeasurableSpace.comap_iterate_add_comap_symm_iterate`: pulling `K.comap (e.symm^[m])` back
  along `e^[m + j]` gives `K.comap (e^[j])`.
* `MeasurableSpace.iInf_comap_iterate_le`: the tail σ-algebra `⨅ n, K.comap (f^[n])` lies below
  `K`.
* `MeasurableSpace.antitone_comap_iterate`, `MeasurableSpace.monotone_comap_symm_iterate`: when
  `K.comap e ≤ K`, the pullbacks `K.comap (e^[n])` decrease and `K.comap (e.symm^[n])` increase.
* `MeasurableSpace.comap_comap_symm_iterate_le`,
  `MeasurableSpace.comap_iterate_comap_symm_iterate_le`: when `K.comap e ≤ K`, pulling back along
  `e` or its forward iterates maps each `K.comap (e.symm^[m])` into itself.
* `Measurable.comap_iterate_le`: the pullbacks of a sub-σ-algebra along the iterates of a
  measurable map are sub-σ-algebras.
-/

public section

namespace MeasurableSpace

variable {X : Type*} {K : MeasurableSpace X}

/-- Pulling `K.comap (e.symm^[m])` back along `e^[m + j]` gives `K.comap (e^[j])`. -/
theorem comap_iterate_add_comap_symm_iterate (e : X ≃ X) (K : MeasurableSpace X) (m j : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[m + j]) = K.comap (e^[j]) := by
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, Function.iterate_add_apply]
  exact e.left_inv.iterate m _

/-- The tail σ-algebra `⨅ n, K.comap (f^[n])` of any map `f` lies below `K`, since its `n = 0`
term is `K` itself. -/
theorem iInf_comap_iterate_le (f : X → X) : ⨅ n : ℕ, K.comap (f^[n]) ≤ K :=
  (iInf_le _ 0).trans_eq (by rw [Function.iterate_zero, MeasurableSpace.comap_id])

/-- If pulling back along `f` maps `K` into itself, the pullbacks `K.comap (f^[n])` decrease. -/
theorem antitone_comap_iterate {f : X → X} (h : K.comap f ≤ K) :
    Antitone fun n : ℕ ↦ K.comap (f^[n]) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, the pullbacks `K.comap (e.symm^[n])`
increase. -/
theorem monotone_comap_symm_iterate {e : X ≃ X} (h : K.comap e ≤ K) :
    Monotone fun n : ℕ ↦ K.comap (e.symm^[n]) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  refine MeasurableSpace.comap_mono ?_
  calc K = (K.comap e).comap e.symm := by
        rw [MeasurableSpace.comap_comp, e.self_comp_symm, MeasurableSpace.comap_id]
    _ ≤ K.comap e.symm := MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, it maps each `K.comap (e.symm^[m])` into
itself. -/
theorem comap_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m : ℕ) :
    (K.comap (e.symm^[m])).comap e ≤ K.comap (e.symm^[m]) := by
  have hcomm : Function.Commute (⇑e.symm) (⇑e) := fun x ↦ by simp
  rw [MeasurableSpace.comap_comp, (hcomm.iterate_left m).comp_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h

/-- If pulling back along `e` maps `K` into itself, so does pulling back along the forward
iterates of `e` on each `K.comap (e.symm^[m])`. -/
theorem comap_iterate_comap_symm_iterate_le {e : X ≃ X} (h : K.comap e ≤ K) (m p : ℕ) :
    (K.comap (e.symm^[m])).comap (e^[p]) ≤ K.comap (e.symm^[m]) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (comap_comap_symm_iterate_le h m)).trans ih

end MeasurableSpace

/-- The pullbacks of a sub-σ-algebra along the iterates of a measurable map are
sub-σ-algebras. -/
theorem Measurable.comap_iterate_le {X : Type*} {mX : MeasurableSpace X} {f : X → X}
    (hf : Measurable f) {K : MeasurableSpace X} (hle : K ≤ mX) (m : ℕ) :
    K.comap (f^[m]) ≤ mX :=
  (MeasurableSpace.comap_mono hle).trans (hf.iterate m).comap_le
