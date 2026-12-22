/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Absolute values lying over the `p`-adic absolute value on `ℚ`

An absolute value `w` on a division algebra over `ℚ` satisfies
`w.LiesOver (Rat.AbsoluteValue.padic p)` exactly when it agrees with `padicNorm p` on `ℚ`.

Let `F` be a normed division ring (such as a normed field) which is a normed algebra over `ℚ_[p]`,
not necessarily complete, such as `ℂ_[p]` or an algebraic closure of `ℚ_[p]`. For a ring
homomorphism `σ : E →+* F` from a field over `ℚ`, the absolute value `x ↦ ‖σ x‖` of `E`
(Mathlib's `NumberField.place σ`) restricts on `ℚ` to the `p`-adic absolute value
`Rat.AbsoluteValue.padic p`, in the sense of Mathlib's `AbsoluteValue.LiesOver`: a rational number
has the same norm in `F` as in `ℚ_[p]`. This is the normalisation of the places of a number field
read through `p`-adic embeddings, and the input of their classification by the primes above `p`.

## Main results

* `AbsoluteValue.liesOver_padic_iff` characterizes lying over `p` by restriction to `ℚ`.
* `RingHom.place_liesOver_padic`: `x ↦ ‖σ x‖` lies over the `p`-adic absolute value of `ℚ`.
-/

public section

/-- An absolute value lies over the p-adic absolute value exactly when its restriction
to rational numbers agrees with the p-adic norm. -/
theorem AbsoluteValue.liesOver_padic_iff {K : Type*} [DivisionRing K] [Algebra ℚ K]
    (w : AbsoluteValue K ℝ) (p : ℕ) [Fact p.Prime] :
    w.LiesOver (Rat.AbsoluteValue.padic p) ↔ ∀ x : ℚ, w x = padicNorm p x := by
  simp [AbsoluteValue.liesOver_iff, AbsoluteValue.ext_iff]

open NumberField

namespace RingHom

variable {E : Type*} [Field E] [Algebra ℚ E] {F : Type*} [NormedDivisionRing F] (σ : E →+* F)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- On `ℚ`, the absolute value `x ↦ ‖σ x‖` is the `p`-adic absolute value. The field `E` is any
field over `ℚ`, not necessarily a number field: for instance an algebraic closure of `ℚ`. -/
instance place_liesOver_padic : (place σ).LiesOver (Rat.AbsoluteValue.padic p) :=
  ⟨AbsoluteValue.ext fun q ↦ by
    -- `F` is a normed algebra over `ℚ_[p]`, so a rational number has the same norm in both
    have hq : ‖(q : F)‖ = ‖(q : ℚ_[p])‖ := by
      rw [← map_ratCast (algebraMap ℚ_[p] F), norm_algebraMap']
    simp [place_apply, hq]⟩

end RingHom
