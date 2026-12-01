/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Distance

/-!
# The flat circle

The flat circle `S¹ = ℝ / ℤ` is the flat torus `TauCeti.FlatTorus 1`. This file reads it through
the projection `π : ℝ → S¹` (`TauCeti.FlatTorus.circleMk`), the projection of the flat torus
composed with the identification of `ℝ` with `ℝ¹`. Two reals have the same image exactly when they
differ by an integer (`TauCeti.FlatTorus.circleMk_eq_circleMk_iff`), and the distance of `S¹` is
the distance of `ℝ` up to translations by integers: `π` does not increase distances
(`TauCeti.FlatTorus.dist_circleMk_circleMk_le`), and every point `b` of `S¹` lifts to a real at
distance `d(π t, b)` from any given real `t`
(`TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`).

## Main definitions

* `TauCeti.FlatTorus.circleMk`: the projection `ℝ → ℝ / ℤ` onto the flat circle.

## Main results

* `TauCeti.FlatTorus.circleMk_eq_circleMk_iff`: two reals have the same image exactly when they
  differ by an integer.
* `TauCeti.FlatTorus.dist_circleMk_circleMk_le`: the projection does not increase distances.
* `TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`: the distance of the flat circle is
  attained by lifts.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings) and Chapter 6 (lengths and distances).
-/

public section

noncomputable section

open Function

namespace TauCeti.FlatTorus

/-- The projection `ℝ → ℝ / ℤ` onto the flat circle. -/
def circleMk (t : ℝ) : FlatTorus 1 :=
  mk (EuclideanSpace.single 0 t)

theorem circleMk_def (t : ℝ) : circleMk t = mk (EuclideanSpace.single 0 t) :=
  (rfl)

@[fun_prop]
theorem continuous_circleMk : Continuous circleMk :=
  continuous_mk.comp (Isometry.of_dist_eq fun s t ↦
    PiLp.dist_single_same 2 (fun _ : Fin 1 ↦ ℝ) 0 s t).continuous

theorem circleMk_surjective : Surjective circleMk := fun b ↦ by
  obtain ⟨x, rfl⟩ := mk_surjective b
  exact ⟨x 0, congrArg mk (PiLp.unique_single x).symm⟩

/-- Two reals have the same image in the flat circle exactly when they differ by an integer. -/
theorem circleMk_eq_circleMk_iff {s t : ℝ} : circleMk s = circleMk t ↔ ∃ k : ℤ, s = t + k := by
  rw [circleMk, circleMk, mk_eq_mk_iff, ← PiLp.single_sub, mem_lattice_iff]
  constructor
  · rintro h
    obtain ⟨k, hk⟩ := h 0
    exact ⟨k, by simpa [sub_eq_iff_eq_add'] using hk⟩
  · rintro ⟨k, rfl⟩ i
    exact ⟨k, by rw [Subsingleton.elim i 0]; simp⟩

@[simp]
theorem circleMk_add_intCast (t : ℝ) (k : ℤ) : circleMk (t + k) = circleMk t :=
  circleMk_eq_circleMk_iff.2 ⟨k, rfl⟩

@[simp]
theorem circleMk_sub_intCast (t : ℝ) (k : ℤ) : circleMk (t - k) = circleMk t := by
  rw [sub_eq_add_neg, ← Int.cast_neg, circleMk_add_intCast]

/-- The projection onto the flat circle does not increase distances. -/
theorem dist_circleMk_circleMk_le (s t : ℝ) : dist (circleMk s) (circleMk t) ≤ |s - t| := by
  simpa [circleMk, Real.dist_eq] using dist_mk_mk_le (EuclideanSpace.single (0 : Fin 1) s)
    (EuclideanSpace.single (0 : Fin 1) t)

/-- **The distance of the flat circle is attained by lifts.** Every point `b` of the flat circle
lifts to a real `s` at distance `d(π t, b)` from `t`. -/
theorem exists_circleMk_eq_and_abs_sub_eq (t : ℝ) (b : FlatTorus 1) :
    ∃ s : ℝ, circleMk s = b ∧ |s - t| = dist (circleMk t) b := by
  obtain ⟨u, rfl⟩ := circleMk_surjective b
  obtain ⟨z, hz, htz⟩ := exists_mk_eq_and_dist_eq (EuclideanSpace.single (0 : Fin 1) t)
    (EuclideanSpace.single (0 : Fin 1) u)
  have hz0 : z = EuclideanSpace.single 0 (z 0) := PiLp.unique_single z
  refine ⟨z 0, ?_, ?_⟩
  · rw [circleMk_def, ← hz0]
    exact hz
  · have hz' : dist (EuclideanSpace.single (0 : Fin 1) t) z = |z 0 - t| := by
      conv_lhs => rw [hz0]
      rw [PiLp.dist_single_same, Real.dist_eq, abs_sub_comm]
    exact hz'.symm.trans htz

end TauCeti.FlatTorus
