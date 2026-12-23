/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# The adele ring of `ℚ`

The only infinite place of `ℚ` is real, so the adele ring of `ℚ` is the product of `ℝ` and the
finite adele ring `𝔸_f`.

## Main definitions

* `NumberField.AdeleRing.ratEquiv`: the ring isomorphism `𝔸 ≃ ℝ × 𝔸_f` for `ℚ`.

## Main results

* `NumberField.AdeleRing.ratEquiv_algebraMap`: the isomorphism is diagonal on `ℚ`.
-/

public noncomputable section

open IsDedekindDomain

namespace NumberField.AdeleRing

/-- The adele ring of `ℚ` is `ℝ × 𝔸_f`: the only infinite place of `ℚ` is real. -/
def ratEquiv : AdeleRing ℤ ℚ ≃+* ℝ × FiniteAdeleRing ℤ ℚ :=
  RingEquiv.prodCongr
    ((RingEquiv.piUnique fun v : InfinitePlace ℚ ↦ v.Completion).trans
      (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace))
    (RingEquiv.refl _)

/-- The second coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the finite part. -/
@[simp]
theorem ratEquiv_snd (x : AdeleRing ℤ ℚ) : (ratEquiv x).2 = x.2 :=
  (rfl)

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is diagonal on `ℚ`. -/
@[simp]
theorem ratEquiv_algebraMap (q : ℚ) :
    ratEquiv (algebraMap ℚ (AdeleRing ℤ ℚ) q) =
      ((q : ℝ), algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :=
  Prod.ext (eq_ratCast (((RingHom.fst _ _).comp ratEquiv.toRingHom).comp
    (algebraMap ℚ (AdeleRing ℤ ℚ))) q) ((ratEquiv_snd _).trans (algebraMap_snd_def ℤ ℚ q))

end NumberField.AdeleRing
