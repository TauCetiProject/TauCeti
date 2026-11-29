/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Complex conjugation and the extension of finite adeles

Let `L / E` be an extension of CM fields. Complex conjugation of `L` restricts to that of `E`
(`NumberField.IsCMField.complexConj_algebraMap`), and the finite adeles of both fields carry the
star structure induced by complex conjugation. The extension map
`IsDedekindDomain.finiteAdeleExtension : 𝔸ᶠ[E] → 𝔸ᶠ[L]` commutes with these stars: both
`a ↦ ext (star a)` and `a ↦ star (ext a)` are continuous ring homomorphisms extending `E → L`, so
they agree by density of `E` in its finite adeles
(`IsDedekindDomain.eq_finiteAdeleExtension_of_continuous`).

## Main results

* `IsDedekindDomain.finiteAdeleExtension_star`: `ext (star a) = star (ext a)`.
-/

public section

open NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace IsDedekindDomain

variable (E L : Type*) [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L]

/-- **The extension of finite adeles commutes with complex conjugation.** For an extension `L / E`
of CM fields, the extension map of finite adeles sends the conjugate of a finite adele of `E` to the
conjugate of its image. -/
@[simp]
theorem finiteAdeleExtension_star (a : 𝔸ᶠ[E]) :
    finiteAdeleExtension (𝓞 E) E (𝓞 L) L (star a) =
      star (finiteAdeleExtension (𝓞 E) E (𝓞 L) L a) := by
  -- `a ↦ star (ext (star a))` is a continuous ring homomorphism extending `E → L`.
  let f : 𝔸ᶠ[E] →+* 𝔸ᶠ[L] := (finiteAdeleConj L : 𝔸ᶠ[L] →+* 𝔸ᶠ[L]).comp
    ((finiteAdeleExtension (𝓞 E) E (𝓞 L) L).comp (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))
  have hf : f = finiteAdeleExtension (𝓞 E) E (𝓞 L) L := by
    refine eq_finiteAdeleExtension_of_continuous _ _ _ _ ?_ fun x ↦ ?_
    · simp only [f, RingHom.coe_comp, RingHom.coe_coe, coe_finiteAdeleConj]
      fun_prop
    · -- On `E`, conjugation of `L` restricts to that of `E`.
      simp only [f, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, coe_finiteAdeleConj,
        ← FiniteAdeleRing.algebraMap_complexConj, finiteAdeleExtension_algebraMap,
        complexConj_algebraMap, complexConj_apply_apply]
  have h := congrArg star (RingHom.congr_fun hf a)
  simpa [f] using h

end IsDedekindDomain
