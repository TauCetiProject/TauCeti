/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Alternating maps under elementary row operations

Adding multiples of one argument `w k` of an alternating map to its other arguments does not
change its value (`AlternatingMap.map_eq_of_forall_eq_add_smul`): each added multiple repeats an
argument. This is the alternating-map form of Mathlib's
`Matrix.det_eq_of_forall_row_eq_smul_add_const`, for alternating maps with values in any module
over any commutative semiring. It is the step that computes a wedge of differentials after a
change of affine coordinates.
-/

public section

namespace AlternatingMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **Adding multiples of one argument to the others.** If `v i = w i + c i • w k` for every `i`,
with `c k = 0`, then an alternating map takes the same value on `v` and on `w`. -/
theorem map_eq_of_forall_eq_add_smul [Finite ι] (f : M [⋀^ι]→ₗ[R] N)
    {v w : ι → M} (c : ι → R) (k : ι) (hk : c k = 0) (h : ∀ i, v i = w i + c i • w k) :
    f v = f w := by
  classical
  have := Fintype.ofFinite ι
  -- Perform the row operations one index at a time, over an increasing set of indices.
  suffices H : ∀ s : Finset ι,
      f (fun i ↦ if i ∈ s then w i + c i • w k else w i) = f w by
    simpa [← h] using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    by_cases hjk : j = k
    · subst hjk
      refine Eq.trans ?_ ih
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij
        simp [hk]
      · simp [hij]
    · let u : ι → M := fun i ↦ if i ∈ s then w i + c i • w k else w i
      have hu : (fun i ↦ if i ∈ insert j s then w i + c i • w k else w i) =
          Function.update u j (u j + c j • u k) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [u, hj, hk]
        · simp only [Finset.mem_insert, hij, false_or, Function.update_of_ne hij, u]
      rw [hu, f.map_update_add, f.map_update_smul, f.map_update_self _ hjk, smul_zero, add_zero,
        Function.update_eq_self, ih]

end AlternatingMap
