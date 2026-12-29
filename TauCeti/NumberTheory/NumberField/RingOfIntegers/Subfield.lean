/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over

/-!
# Rings of integers of intermediate fields

Let `L` be a field of characteristic zero and `K` an intermediate field of `L / ℚ` of finite
degree over `ℚ`. The elements of `K` integral over `ℤ`, as the subring
`(integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring` of `L`, are the image of the ring of
integers `𝓞 K` under the inclusion of `K`, so they form a finitely generated `ℤ`-module. For
`L = ℂ` this is the coefficient ring of lattices cut out of a complex vector space by
integrality conditions inside a number field, such as Deligne–Serre's lattice of modular forms
whose expansions at every cusp lie in the integers of `ℚ(ζ_N)`.
Contraction of an ideal is compatible with viewing an intermediate field inside a smaller
ambient field.

## Main results

* `IntermediateField.instModuleFiniteIntIntegralClosureInfToSubfield`: the algebraic integers of an
  intermediate field finite over `ℚ` form a finitely generated `ℤ`-module.
* `Ideal.under_restrict_eq_map`: contraction through a larger intermediate field agrees with
  direct contraction under the equivalence to the restricted intermediate field.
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

namespace Ideal

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Contraction to an intermediate field agrees with contraction through a larger intermediate
field after transporting the prime along the equivalence to the restricted intermediate field. -/
theorem under_restrict_eq_map (Q : Ideal (𝓞 L)) {E F : IntermediateField K L}
    (hEF : E ≤ F) :
    (Q.under (𝓞 F)).under (𝓞 ↥(restrict hEF)) =
      (Q.under (𝓞 E)).map (RingOfIntegers.mapAlgEquiv (restrictAlgEquiv hEF) :
        𝓞 E →+* 𝓞 ↥(restrict hEF)) := by
  let e := RingOfIntegers.mapAlgEquiv (restrictAlgEquiv hEF)
  let incl := (algebraMap (𝓞 F) (𝓞 L)).comp (algebraMap (𝓞 ↥(restrict hEF)) (𝓞 F))
  -- Both maps send an integer of `E` to its underlying element in `L`.
  have he : incl.comp (e : 𝓞 E →+* 𝓞 ↥(restrict hEF)) = algebraMap (𝓞 E) (𝓞 L) :=
    RingHom.ext fun x ↦ RingOfIntegers.coe_injective rfl
  simp only [under_def, comap_comap]
  rw [← he, ← comap_comap (e : 𝓞 E →+* 𝓞 ↥(restrict hEF))]
  exact (map_comap_of_surjective (e : 𝓞 E →+* 𝓞 ↥(restrict hEF)) e.surjective _).symm

end Ideal
