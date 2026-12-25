/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Relabel

/-!
# Moving the phases of a slicing by a real number

For a slicing `s` of a pretriangulated category and a real number `c`, the family
`φ ↦ P (φ + c)` is again a slicing, `s.shift c`: its slices are those of `s`, each with its phase
decreased by `c`. The extreme phases of a nonzero object for `s.shift c` are those for `s`
decreased by `c`, and for `c ≠ 0` the slicing `s.shift c` differs from `s` whenever the category
has a nonzero object, also for integer `c`, where `P (φ + 1)` is `P φ` shifted by `1`, not `P φ`.

The slicing `s.shift c` is the slicing `s` relabelled by the translation `φ ↦ φ - c`, for the action
of the invertible lifts of degree one circle maps on slicings
(`TauCeti.Slicing.translate_smul`).

## Main definitions

* `TauCeti.Slicing.shift`: the slicing `φ ↦ P (φ + c)`.

## Main results

* `TauCeti.Slicing.shift_zero`, `TauCeti.Slicing.shift_shift`: `s.shift 0 = s` and
  `(s.shift a).shift b = s.shift (a + b)`.
* `TauCeti.Slicing.translate_smul`, `TauCeti.Slicing.translate_inv_smul`: relabelling by the
  translation `φ ↦ c + φ` gives `s.shift (-c)`, and by its inverse `s.shift c`.
* `TauCeti.Slicing.shift_phiPlus`, `TauCeti.Slicing.shift_phiMinus`: for nonzero `E`, the extreme
  phases of `E` for `s.shift c` are those for `s` decreased by `c`.
* `TauCeti.Slicing.shift_injective`, `TauCeti.Slicing.shift_ne_self`: when `C` has a nonzero
  object, `c ↦ s.shift c` is injective, and `s.shift c ≠ s` for `c ≠ 0`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, Definition 3.3, and §8, Lemma 8.2.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {E : C}

/-- The slicing `φ ↦ P (φ + c)` for a real number `c`: the slices of `s`, each with its phase
decreased by `c`. -/
def shift (c : ℝ) : Slicing C :=
  CircleDeg1Lift.translate (Multiplicative.ofAdd (-c)) • s

/-- The slices of `s.shift c`: `(s.shift c).P φ = s.P (φ + c)`. -/
@[simp]
lemma shift_def (c φ : ℝ) : (s.shift c).P φ = s.P (φ + c) := by
  rw [shift, P_smul, CircleDeg1Lift.translate_inv_apply, neg_neg, add_comm]

/-- Relabelling the phases by the translation `φ ↦ c + φ` gives `s.shift (-c)`. -/
@[simp]
lemma translate_smul (c : ℝ) :
    CircleDeg1Lift.translate (Multiplicative.ofAdd c) • s = s.shift (-c) := by
  rw [shift, neg_neg]

/-- Relabelling the phases by the inverse of the translation `φ ↦ c + φ` gives `s.shift c`. -/
@[simp]
lemma translate_inv_smul (c : ℝ) :
    (CircleDeg1Lift.translate (Multiplicative.ofAdd c))⁻¹ • s = s.shift c := by
  rw [← map_inv, ← ofAdd_neg, translate_smul, neg_neg]

/-- Moving the phases by `0` gives back `s`. -/
@[simp]
lemma shift_zero : s.shift 0 = s :=
  Slicing.ext (funext fun φ ↦ by rw [shift_def, add_zero])

/-- Moving the phases by `a` and then by `b` moves them by `a + b`. -/
@[simp]
lemma shift_shift (a b : ℝ) : (s.shift a).shift b = s.shift (a + b) :=
  Slicing.ext (funext fun φ ↦ by rw [shift_def, shift_def, shift_def, add_assoc, add_comm b])

/-- For nonzero `E`, `φ⁺(E)` for `s.shift c` is `φ⁺(E)` for `s` decreased by `c`. -/
theorem shift_phiPlus (c : ℝ) (hE : ¬ IsZero E) : (s.shift c).phiPlus E = s.phiPlus E - c := by
  rw [shift, phiPlus_smul _ _ hE, CircleDeg1Lift.translate_apply, neg_add_eq_sub]

/-- For nonzero `E`, `φ⁻(E)` for `s.shift c` is `φ⁻(E)` for `s` decreased by `c`. -/
theorem shift_phiMinus (c : ℝ) (hE : ¬ IsZero E) :
    (s.shift c).phiMinus E = s.phiMinus E - c := by
  rw [shift, phiMinus_smul _ _ hE, CircleDeg1Lift.translate_apply, neg_add_eq_sub]

/-- When `C` has a nonzero object `E`, slicings moved by different real numbers differ. -/
theorem shift_injective (hE : ¬ IsZero E) : Function.Injective s.shift := fun a b h ↦ by
  have ha := s.shift_phiPlus a hE
  rw [h, s.shift_phiPlus b hE] at ha
  linarith

/-- For `c ≠ 0`, `s.shift c` differs from `s` when `C` has a nonzero object `E`. -/
theorem shift_ne_self {c : ℝ} (hc : c ≠ 0) (hE : ¬ IsZero E) : s.shift c ≠ s := fun h ↦
  hc (s.shift_injective hE (h.trans s.shift_zero.symm))

end Slicing

end TauCeti
