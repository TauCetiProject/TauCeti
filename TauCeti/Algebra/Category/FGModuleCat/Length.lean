/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.CategoryTheory.Subobject.Length
import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Category.FGModuleCat.Subobject
import TauCeti.Algebra.Category.ModuleCat.Length

/-!
# The length of a finitely generated module as an object of `FGModuleCat`

The length `CategoryTheory.length X` of a finitely generated module `X` as an object of
`FGModuleCat A` is its length as a module (`FGModuleCat.length_eq`), over any ring `A`.

## Main results

* `FGModuleCat.length_eq`: `CategoryTheory.length X = Module.length A X.obj`.

## Implementation notes

The subobjects of `X` in `FGModuleCat A` are the finitely generated submodules of `X.obj`
(`FGModuleCat.subobjectModule`), so `length X ≤ Module.length A X.obj`. If `X.obj` is Noetherian,
all its submodules are finitely generated, so the two lengths agree. Otherwise the finitely
generated submodules contain a strictly increasing sequence (`isNoetherian_iff_fg_wellFounded`), so
both lengths are infinite.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Chapter VI, Section 1.
-/

public section

open CategoryTheory

universe w v

variable {A : Type v} [Ring A]

/-- **The length of a finitely generated module as an object of `FGModuleCat A`** is its length as
a module, over any ring `A`. -/
theorem FGModuleCat.length_eq (X : FGModuleCat.{w} A) : length X = Module.length A X.obj := by
  have h₁ := (coe_length X).trans (Order.krullDim_eq_of_orderIso X.subobjectModule)
  have h₂ := (coe_length X.obj).trans
    (Order.krullDim_eq_of_orderIso (ModuleCat.subobjectModule X.obj))
  rw [← ModuleCat.length_eq, ← WithBot.coe_inj, h₁, h₂]
  refine le_antisymm (Order.krullDim_le_of_strictMono _ (OrderEmbedding.subtype _).strictMono) ?_
  by_cases hX : IsNoetherian A X.obj
  · exact Order.krullDim_le_of_strictMono (fun N ↦ ⟨N, IsNoetherian.noetherian N⟩) fun _ _ h ↦ h
  · rw [isNoetherian_iff_fg_wellFounded, WellFoundedGT,
      RelEmbedding.wellFounded_iff_isEmpty, not_isEmpty_iff] at hX
    obtain ⟨f⟩ := hX
    exact le_top.trans (Order.krullDim_nat ▸ Order.krullDim_le_of_strictMono f
      fun _ _ h ↦ f.map_rel_iff.2 h)
