/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.II

/-!
# Galois property of `SimplexCategory.II`

This file supplements `Mathlib.AlgebraicTopology.SimplicialObject.II` with the Galois condition
characterizing Gabriel–Zisman's cut map `SimplexCategory.II.map'`:

* `SimplexCategory.II.castSucc_lt_map'_iff`: `i.castSucc < map' f x ↔ (f i).castSucc < x`.
-/

public section

namespace SimplexCategory.II

/-- The Galois condition characterizing `II.map' f`: the elements below `II.map' f x` are the
`i` with `f i < x`. -/
@[simp]
lemma castSucc_lt_map'_iff {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (x : Fin (m + 2))
    (i : Fin (n + 1)) : i.castSucc < map' f x ↔ (f i).castSucc < x := by
  constructor
  · intro h
    by_contra! hx
    rw [map'] at h
    exact h.not_ge (Finset.min'_le _ _ ((castSucc_mem_finset_iff f x i).2 hx))
  · intro h
    by_contra! hle
    obtain ⟨y, hy⟩ := Fin.eq_castSucc_of_ne_last (hle.trans_lt (Fin.castSucc_lt_last i)).ne
    rw [← hy, Fin.castSucc_le_castSucc_iff] at hle
    exact h.not_ge (((map'_eq_castSucc_iff f x y).1 hy.symm).1.trans
      (Fin.castSucc_le_castSucc_iff.2 (f.monotone hle)))

end SimplexCategory.II
