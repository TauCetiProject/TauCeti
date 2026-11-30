/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetParameter
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.RhoShift

/-!
# The dominant weight of a theta-lift target row

The target row with stem length `a`, tail length `m`, and half-gap `(a + m)^8` is a
strictly decreasing integer sequence. Its dominant weight can therefore be read off
without making any choices of highest-weight coordinates. The Weyl dimension uses
only differences of row entries, so it is unchanged by a common translation of the row.
-/

public section

namespace TauCeti.OneSidedBound

/-- The dominant weight with rho-shifted row `targetParameter (a + 1) κ ((a + m)^8)`,
truncated to `a + m` entries. -/
def targetWeight (a m κ : ℕ) : DominantWeight (a + m) :=
  DominantWeight.ofRhoShift (fun i ↦ targetParameter (a + 1) κ ((a + m) ^ 8) i) <| by
    by_cases h : a + m = 0
    · intro i
      have hi := i.isLt
      omega
    · have hg : a + m ≤ (a + m) ^ 8 := Nat.le_self_pow (by decide) _
      have hrow : StrictAnti (targetParameter (a + 1) κ ((a + m) ^ 8)) :=
        strictAnti_targetParameter_iff.mpr ⟨by omega, fun _ ↦ by omega⟩
      exact fun _ _ hij ↦ hrow (Fin.lt_def.mp hij)

/-- Each dominant-weight coordinate is the target row entry with its index added back. -/
@[simp] theorem targetWeight_val (a m κ : ℕ) (i : Fin (a + m)) :
    (targetWeight a m κ).val i = targetParameter (a + 1) κ ((a + m) ^ 8) i + i := by
  simp [targetWeight]

/-- The shifted coordinates used in Weyl's formula are the original target row. -/
@[simp] theorem rhoShift_targetWeight (a m κ : ℕ) :
    (targetWeight a m κ).rhoShift = fun i : Fin (a + m) ↦
      targetParameter (a + 1) κ ((a + m) ^ 8) i := by
  funext i
  simp

end TauCeti.OneSidedBound
