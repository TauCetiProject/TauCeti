/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Artinian.Module

/-!
# Injective endomorphisms on quotients by Artinian submodules

An injective linear endomorphism preserving an Artinian submodule stays injective on the
quotient by that submodule: the descending chain condition makes the endomorphism surjective on
the submodule being divided out. Specialised to a central scalar, this lets regularity pass to
subquotients over a noncommutative ring.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An injective linear endomorphism preserving an Artinian submodule `N` induces an injective
endomorphism of the quotient by `N`. -/
theorem injective_mapQ_of_injective (N : Submodule R M) [IsArtinian R N] (f : Module.End R M)
    (hf : N ≤ N.comap f) (hinj : Function.Injective f) :
    Function.Injective (N.mapQ N f hf) := by
  have hN : Function.Surjective (f.restrict hf) :=
    IsArtinian.surjective_of_injective_endomorphism _
      ((f.injective_restrict_iff hf).mpr (by simp [LinearMap.ker_eq_bot.mpr hinj]))
  refine (injective_iff_map_eq_zero _).mpr fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    intro hx
    rw [mapQ_apply, Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hN ⟨f x, hx⟩
    have hxy : (y : M) = x :=
      hinj (by simpa [LinearMap.restrict_apply] using congrArg Subtype.val hy)
    exact (Quotient.mk_eq_zero N).mpr (hxy ▸ y.property)

end Submodule

namespace IsSMulRegular

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A central scalar that is regular on `M` stays regular on the quotient by an Artinian
submodule. -/
theorem quotient_of_isArtinian {a : R} (h : IsSMulRegular M a) (hcentral : a ∈ Set.center R)
    (N : Submodule R M) [IsArtinian R N] : IsSMulRegular (M ⧸ N) a := by
  have hf : N ≤ N.comap (Module.End.smulLeft a hcentral) := fun x hx ↦ N.smul_mem a hx
  -- `IsSMulRegular M a` unfolds to injectivity of `a • ·`, which is `⇑(smulLeft a hcentral)`.
  have hinj := N.injective_mapQ_of_injective _ hf h
  refine fun x y hxy ↦ hinj ?_
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  simpa [Submodule.mapQ_apply, Module.End.smulLeft_apply, ← Submodule.Quotient.mk_smul] using hxy

end IsSMulRegular
