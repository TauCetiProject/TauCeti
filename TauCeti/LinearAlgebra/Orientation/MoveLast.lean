/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Moving the last basis vector to the front with a sign flip

For a basis `B` indexed by `Fin (n + 1)`, the basis `(-B last, B 0, …, B (n - 1))` obtained by
moving the last vector to the front and negating it has orientation `-(-1) ^ n` times that of
`B` (`Module.Basis.exists_coe_eq_cons_neg_last`). This is the comparison between a product
basis `(tangential directions, inward normal)` and the outward-normal-first convention for
boundary orientations. `Orientation.neg_neg_one_pow_smul_eq_iff` unfolds the sign `-(-1) ^ n`
by the parity of `n`.
-/

public section

noncomputable section

variable {R E : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] {n : ℕ}

/-- Moving the last vector of a basis to the front and negating it multiplies the orientation by
`-(-1) ^ n`. -/
theorem Module.Basis.exists_coe_eq_cons_neg_last (B : Module.Basis (Fin (n + 1)) R E) :
    ∃ B' : Module.Basis (Fin (n + 1)) R E,
      ⇑B' = Fin.cons (-B (Fin.last n)) (B ∘ Fin.castSucc) ∧
        B'.orientation = -((-1 : Rˣ) ^ n • B.orientation) := by
  classical
  refine ⟨(B.reindex (Fin.last n).cycleRange).unitsSMul (Function.update 1 0 (-1)), ?_, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Fin.cycleRange_symm_zero, Function.update_self, Units.neg_smul, one_smul, Fin.cons_zero]
    · simp only [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
        Fin.cycleRange_symm_succ, Fin.succAbove_last, Function.update_of_ne (Fin.succ_ne_zero i),
        Pi.one_apply, one_smul, Fin.cons_succ, Function.comp_apply]
  · rw [Module.Basis.orientation_neg_single, Module.Basis.orientation_reindex_cycleRange,
      Fin.val_last]

/-- The sign `-(-1) ^ n` relating two orientations, unfolded by the parity of `n`. -/
theorem Orientation.neg_neg_one_pow_smul_eq_iff {ι : Type*} (X Y : Orientation R E ι) :
    -((-1 : Rˣ) ^ n • X) = Y ↔ X = if Even n then -Y else Y := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_smul]
    simp only [hn, ↓reduceIte]
    exact neg_eq_iff_eq_neg (G := Orientation R E ι)
  · rw [hn.neg_one_pow, Module.Ray.units_smul_of_neg _ (by simp)]
    simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]
    exact Iff.of_eq (congrArg (· = Y) (neg_neg X))
