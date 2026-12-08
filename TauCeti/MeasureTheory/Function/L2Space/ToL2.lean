/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `L²` class of a function, as a total operation

`TauCeti.toL2 P f` is the class in `Lp E 2 P` of a function `f : Ω → E` when `f` is square
integrable for `P`, and `0` otherwise. It lets a definition name the class of a function before
its square integrability is proved, as in the closed span of a family of random variables.

## Main definitions

* `TauCeti.toL2 P f`: the class of `f` in `Lp E 2 P`, with value `0` when `¬ MemLp f 2 P`.

## Main results

* `TauCeti.toL2_of_memLp`, `TauCeti.toL2_of_not_memLp`: the two cases of the definition.
* `TauCeti.coeFn_toL2`: for a square-integrable `f`, the class `toL2 P f` is `f` almost
  everywhere.
* `TauCeti.toL2_congr_ae`: almost everywhere equal functions have the same class.
* `TauCeti.toL2_coeFn`: `toL2 P` of a representative of a class is that class.
* `TauCeti.toL2_const`: on a finite measure space the class of a constant function is
  `MeasureTheory.Lp.const`.
* `TauCeti.inner_toL2`: the inner product of two classes is the integral of the pointwise inner
  product.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  {f g : Ω → E}

open Classical in
/-- The `L²` class of a function, and `0` when the function is not square integrable. -/
noncomputable def toL2 (P : Measure Ω) (f : Ω → E) : Lp E 2 P :=
  if h : MemLp f 2 P then h.toLp f else 0

open Classical in
theorem toL2_def (P : Measure Ω) (f : Ω → E) :
    toL2 P f = if h : MemLp f 2 P then h.toLp f else 0 :=
  (rfl)

/-- The class of a square-integrable function is its `MeasureTheory.MemLp.toLp`. -/
theorem toL2_of_memLp (h : MemLp f 2 P) : toL2 P f = h.toLp f := by
  rw [toL2_def, dite_eq_left h]

/-- The class of a function that is not square integrable is `0`. -/
theorem toL2_of_not_memLp (h : ¬ MemLp f 2 P) : toL2 P f = 0 := by
  rw [toL2_def, dite_eq_right h]

/-- For a square-integrable `f`, the class `toL2 P f` is `f` almost everywhere. -/
theorem coeFn_toL2 (h : MemLp f 2 P) : toL2 P f =ᵐ[P] f := by
  rw [toL2_of_memLp h]
  exact h.coeFn_toLp

/-- Functions that are equal almost everywhere have the same `L²` class, whether or not they are
square integrable. -/
theorem toL2_congr_ae (hfg : f =ᵐ[P] g) : toL2 P f = toL2 P g := by
  by_cases h : MemLp f 2 P
  · rw [toL2_of_memLp h, toL2_of_memLp (h.ae_eq hfg)]
    exact MemLp.toLp_congr _ _ hfg
  · rw [toL2_of_not_memLp h, toL2_of_not_memLp fun h' ↦ h (h'.ae_eq hfg.symm)]

/-- The class of a representative of `F : Lp E 2 P` is `F`. -/
@[simp]
theorem toL2_coeFn (F : Lp E 2 P) : toL2 P (F : Ω → E) = F := by
  rw [toL2_of_memLp (Lp.memLp F), Lp.toLp_coeFn]

/-- On a finite measure space the class of a constant function is `MeasureTheory.Lp.const`. -/
@[simp]
theorem toL2_const [IsFiniteMeasure P] (c : E) : toL2 P (fun _ ↦ c) = Lp.const 2 P c := by
  rw [toL2_of_memLp (memLp_const c), MemLp.toLp_const]

/-- The inner product of the classes of two square-integrable functions is the integral of their
pointwise inner product. -/
theorem inner_toL2 {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) : ⟪toL2 P f, toL2 P g⟫_𝕜 = ∫ ω, ⟪f ω, g ω⟫_𝕜 ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 hf, coeFn_toL2 hg] with ω h₁ h₂
  rw [h₁, h₂]

end TauCeti
