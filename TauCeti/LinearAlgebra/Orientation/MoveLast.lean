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
moving the last vector to the front and negating it, `Module.Basis.consNegLast`, has orientation
`-(-1) ^ n` times that of `B` (`Module.Basis.orientation_consNegLast`). This is the comparison
between a product basis `(tangential directions, inward normal)` and the outward-normal-first
convention for boundary orientations. `Orientation.neg_neg_one_pow_smul_eq_iff` unfolds the sign
`-(-1) ^ n` by the parity of `n`.
-/

public section

noncomputable section

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {n : ℕ}

namespace Module.Basis

/-- The basis `(-B last, B 0, …, B (n - 1))`: the last vector of `B` moved to the front and
negated. -/
def consNegLast (B : Module.Basis (Fin (n + 1)) R E) : Module.Basis (Fin (n + 1)) R E :=
  (B.reindex (Fin.last n).cycleRange).unitsSMul (Function.update 1 0 (-1))

theorem consNegLast_zero (B : Module.Basis (Fin (n + 1)) R E) :
    B.consNegLast 0 = -B (Fin.last n) := by
  classical
  simp only [consNegLast, unitsSMul_apply, reindex_apply, Fin.cycleRange_symm_zero,
    Function.update_self, Units.neg_smul, one_smul]

theorem consNegLast_succ (B : Module.Basis (Fin (n + 1)) R E) (i : Fin n) :
    B.consNegLast i.succ = B i.castSucc := by
  classical
  simp only [consNegLast, unitsSMul_apply, reindex_apply, Fin.cycleRange_symm_succ,
    Fin.succAbove_last, Function.update_of_ne (Fin.succ_ne_zero i), Pi.one_apply, one_smul]

@[simp]
theorem coe_consNegLast (B : Module.Basis (Fin (n + 1)) R E) :
    ⇑B.consNegLast = Fin.cons (-B (Fin.last n)) (B ∘ Fin.castSucc) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [consNegLast_zero, Fin.cons_zero]
  · rw [consNegLast_succ, Fin.cons_succ, Function.comp_apply]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Moving the last vector of a basis to the front and negating it multiplies the orientation by
`-(-1) ^ n`. -/
@[simp]
theorem orientation_consNegLast (B : Module.Basis (Fin (n + 1)) R E) :
    B.consNegLast.orientation = -((-1 : Rˣ) ^ n • B.orientation) := by
  classical
  rw [consNegLast, orientation_neg_single, orientation_reindex_cycleRange, Fin.val_last]

end Module.Basis

variable [PartialOrder R] [IsStrictOrderedRing R]

/-- The sign `-(-1) ^ n` relating two orientations, unfolded by the parity of `n`. -/
theorem Orientation.neg_neg_one_pow_smul_eq_iff {ι : Type*} (X Y : Orientation R E ι) :
    -((-1 : Rˣ) ^ n • X) = Y ↔ X = if Even n then -Y else Y := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_smul]
    simp only [hn, ↓reduceIte]
    exact neg_eq_iff_eq_neg (G := Orientation R E ι)
  · rw [hn.neg_one_pow, Module.Ray.units_smul_of_neg _ (by simp)]
    simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]
    -- `rw [neg_neg]` fails: the negation on `Module.Ray` is not syntactically `InvolutiveNeg.neg`.
    exact Iff.of_eq (congrArg (· = Y) (neg_neg X))
