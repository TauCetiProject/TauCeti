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
`Finsupp.ofSupportFinite`. Restriction along an injective map of indices, `DFinsupp.comapDomain`,
is bundled as an additive homomorphism, as `Finsupp.comapDomain.addMonoidHom` is for `Finsupp`.
-/

public section

namespace DFinsupp

variable {ι : Type*} {β : ι → Type*} [∀ i, Zero (β i)]

/-- The dependent finitely supported function induced by a dependent function `f` whose support
`{i | f i ≠ 0}` is finite. This is the dependent analogue of `Finsupp.ofSupportFinite`. -/
noncomputable def ofSupportFinite (f : ∀ i, β i) (hf : {i | f i ≠ 0}.Finite) : Π₀ i, β i :=
  ⟨f, Trunc.mk ⟨hf.toFinset.val, fun _ ↦ or_iff_not_imp_right.2 hf.mem_toFinset.2⟩⟩

/-- Evaluating `DFinsupp.ofSupportFinite f hf` returns the original function `f`. -/
@[simp]
lemma ofSupportFinite_apply (f : ∀ i, β i) (hf : {i | f i ≠ 0}.Finite) (i : ι) :
    ofSupportFinite f hf i = f i :=
  (rfl)

section ComapDomain

variable {κ : Type*}

/-- `DFinsupp.comapDomain` as an additive monoid homomorphism: the dependent analogue of
`Finsupp.comapDomain.addMonoidHom`. -/
noncomputable def comapDomain.addMonoidHom {β : ι → Type*} [∀ i, AddZeroClass (β i)] (h : κ → ι)
    (hh : Function.Injective h) : (Π₀ i, β i) →+ Π₀ k, β (h k) where
  toFun := comapDomain h hh
  map_zero' := comapDomain_zero h hh
  map_add' := comapDomain_add h hh

/-- The bundled restriction evaluates as `DFinsupp.comapDomain`. -/
@[simp]
theorem comapDomain.addMonoidHom_apply {β : ι → Type*} [∀ i, AddZeroClass (β i)] (h : κ → ι)
    (hh : Function.Injective h) (f : Π₀ i, β i) :
    comapDomain.addMonoidHom h hh f = comapDomain h hh f :=
  (rfl)

/-- Restricting a single entry whose index is outside the range of the reindexing map gives `0`:
the dependent analogue of `Finsupp.comapDomain_single_of_notMem_range`. -/
@[simp]
theorem comapDomain_single_of_notMem_range [DecidableEq ι] {h : κ → ι}
    (hh : Function.Injective h) {i : ι} (hi : i ∉ Set.range h) (x : β i) :
    comapDomain h hh (single i x) = 0 := by
  ext k
  rw [comapDomain_apply, zero_apply]
  exact single_eq_of_ne fun e ↦ hi ⟨k, e⟩

end ComapDomain

end DFinsupp
