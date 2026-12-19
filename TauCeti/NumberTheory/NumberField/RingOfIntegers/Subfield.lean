/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic

/-!
# The algebraic integers of a number field inside a larger field

Let `L` be a field of characteristic zero and `K` an intermediate field of `L / ℚ` of finite
degree over `ℚ`. The elements of `K` integral over `ℤ`, as the subring
`(integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring` of `L`, are the image of the ring of
integers `𝓞 K` under the inclusion of `K`, so they form a finitely generated `ℤ`-module. For
`L = ℂ` this is the coefficient ring of lattices cut out of a complex vector space by
integrality conditions inside a number field, such as Deligne–Serre's lattice of modular forms
whose expansions at every cusp lie in the integers of `ℚ(ζ_N)`.

## Main results

* `IntermediateField.instModuleFiniteIntIntegralClosureInfToSubfield`: the algebraic integers of an
  intermediate field finite over `ℚ` form a finitely generated `ℤ`-module.
-/

public section

open NumberField

namespace IntermediateField

variable {L : Type*} [Field L] [CharZero L]

/-- In a field `L` of characteristic zero, the elements of an intermediate field `K` of `L / ℚ`
finite over `ℚ` that are integral over `ℤ` form a finitely generated `ℤ`-module: they are the
image of the ring of integers `𝓞 K`. -/
instance instModuleFiniteIntIntegralClosureInfToSubfield (K : IntermediateField ℚ L)
    [FiniteDimensional ℚ K] :
    Module.Finite ℤ ((integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring : Subring L) := by
  have : NumberField K := {}
  -- the inclusion of `K` into `L`, as a `ℤ`-algebra map
  let ι : K →ₐ[ℤ] L := K.val.toRingHom.toIntAlgHom
  have hι : Function.Injective ι := K.val.injective
  let f : 𝓞 K →ₗ[ℤ] ((integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring : Subring L) :=
    { toFun x := ⟨ι x, ⟨x.isIntegral_coe.map ι, (x : K).property⟩⟩
      map_add' x y := by ext; simp [ι]
      map_smul' c x := by ext; simp [ι] }
  refine Module.Finite.of_surjective f fun ⟨y, hyO, hyK⟩ ↦ ?_
  exact ⟨⟨⟨y, hyK⟩, (isIntegral_algHom_iff ι hι).mp hyO⟩, rfl⟩

end IntermediateField
