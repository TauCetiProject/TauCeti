/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import TauCeti.GroupTheory.DoubleCoset.ClassSum

/-!
# Exchanging class sums

Let `Γ`, `K` be subgroups of a group `G` and `Γ'`, `K'` subgroups of a group `G'`, with
`Γ \ G / K` and `Γ' \ G' / K'` finite. For a function `F` on `G × G'`, the class sum over
`Γ \ G / K` of the class sums over `Γ' \ G' / K'` is the class sum in the other order. For complex
valued functions, class sums commute with multiplication by constants.

## Main results

* `TauCeti.doubleCosetClassSum_comm`: the two iterated class sums agree.
* `TauCeti.doubleCosetClassSum_const_mul`, `TauCeti.doubleCosetClassSum_mul_const`: constants
  pass through class sums of complex functions.

## References

The statements are `New.classSum_comm`, `New.mul_classSum` and `New.classSum_mul` in
`src/Lib/Adelic/Hecke/ClassSums.lean` of leanprover-community/riemann-hypothesis at bc0e48a9c6
(Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
There the pairs `(Γ, K)` have finite type; here only the class sets are finite, and multiplication
by constants needs no finiteness.
-/

public section

namespace TauCeti

variable {G G' W : Type*} [Group G] [Group G'] [AddCommGroup W] [Module ℚ W]

/-- **Class sums over finitely many classes commute**:
`S_{Γ,K}(g ↦ S_{Γ',K'}(F g)) = S_{Γ',K'}(g' ↦ S_{Γ,K}(g ↦ F g g'))`. -/
theorem doubleCosetClassSum_comm (Γ K : Subgroup G) (Γ' K' : Subgroup G')
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)] [Finite (DoubleCoset.Quotient (Γ' : Set G') K')]
    (F : G → G' → W) :
    doubleCosetClassSum Γ K (fun g ↦ doubleCosetClassSum Γ' K' (F g)) =
      doubleCosetClassSum Γ' K' fun g' ↦ doubleCosetClassSum Γ K fun g ↦ F g g' := by
  -- The inner class sum is additive, and so is evaluation at a point of `G'`.
  let φ : (G' → W) →+ W :=
    { toFun := doubleCosetClassSum Γ' K'
      map_zero' := by simp [doubleCosetClassSum_def]
      map_add' := doubleCosetClassSum_add }
  have hev (g' : G') := map_doubleCosetClassSum (Γ := Γ) (K := K) (Pi.evalAddMonoidHom _ g') F
  simp only [Pi.evalAddMonoidHom_apply] at hev
  exact (map_doubleCosetClassSum (Γ := Γ) (K := K) φ F).symm.trans
    (congrArg (doubleCosetClassSum Γ' K') (funext hev))

/-- Class sums of complex functions commute with left multiplication by a constant. -/
theorem doubleCosetClassSum_const_mul (Γ K : Subgroup G) (c : ℂ) (f : G → ℂ) :
    doubleCosetClassSum Γ K (fun g ↦ c * f g) = c * doubleCosetClassSum Γ K f := by
  simpa only [Pi.smul_def, smul_eq_mul] using doubleCosetClassSum_smul (Γ := Γ) (K := K) c f

/-- Class sums of complex functions commute with right multiplication by a constant. -/
theorem doubleCosetClassSum_mul_const (Γ K : Subgroup G) (c : ℂ) (f : G → ℂ) :
    doubleCosetClassSum Γ K (fun g ↦ f g * c) = doubleCosetClassSum Γ K f * c := by
  simpa only [mul_comm _ c] using doubleCosetClassSum_const_mul Γ K c f

end TauCeti
