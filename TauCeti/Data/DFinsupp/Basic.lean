/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.DFinsupp.Defs

/-!
# Dependent finitely supported functions

Construct a `DFinsupp` from a dependent function with finite support: the dependent analogue of
`Finsupp.ofSupportFinite`.

`Pi.single_eq_single_iff_heq` transfers `DFinsupp.single_eq_single_iff` to dependent functions.
-/

public section

/-- Equality of one-point families `Pi.single i x` and `Pi.single j y` in a dependent product: the
analogue of `Pi.single_eq_single_iff` for a family of types. -/
theorem Pi.single_eq_single_iff_heq {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, Zero (β i)]
    {i j : ι} {x : β i} {y : β j} :
    Pi.single i x = Pi.single j y ↔ i = j ∧ x ≍ y ∨ x = 0 ∧ y = 0 := by
  rw [← DFinsupp.single_eq_pi_single, ← DFinsupp.single_eq_pi_single, DFunLike.coe_fn_eq,
    DFinsupp.single_eq_single_iff]

namespace DFinsupp

variable {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]

/-- The dependent finitely supported function induced by a dependent function `f` whose support
`{i | f i ≠ 0}` is finite. This is the dependent analogue of `Finsupp.ofSupportFinite`. -/
noncomputable def ofSupportFinite (f : ∀ i, β i) (hf : {i | f i ≠ 0}.Finite) : Π₀ i, β i :=
  ⟨f, Trunc.mk ⟨hf.toFinset.val, fun _ ↦ or_iff_not_imp_right.2 hf.mem_toFinset.2⟩⟩

/-- As a dependent function, `DFinsupp.ofSupportFinite f hf` is `f`. -/
@[simp]
lemma ofSupportFinite_coe (f : ∀ i, β i) (hf : {i | f i ≠ 0}.Finite) :
    ⇑(ofSupportFinite f hf) = f :=
  (rfl)

/-- Evaluating `DFinsupp.ofSupportFinite f hf` returns the original function `f`. -/
@[simp]
lemma ofSupportFinite_apply (f : ∀ i, β i) (hf : {i | f i ≠ 0}.Finite) (i : ι) :
    ofSupportFinite f hf i = f i :=
  (rfl)

end DFinsupp
