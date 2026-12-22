/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Finite generation in towers of fields

Every subfield of a finitely generated field is finitely generated. In particular a
characterization of global fields by Kronecker dimension among finitely generated fields
can be applied inside any subfield.

The key step is descent for a relative extension. An intermediate field has finite
transcendence degree, so it is algebraic over some finitely generated subextension.
It then embeds in the relative algebraic closure of that subextension in the ambient field,
which is finite by `TauCeti.finiteDimensional_algebraicClosure`.

We use `Field.FG` for generation over the prime field and `Algebra.EssFiniteType` for
generation as a field over a specified base. The prime-field comparison follows Mathlib's
`Field.fg_iff_fg_top_bot` and `Subfield.bot_eq_of_charZero`, using only the absence of
proper subfields in the base.
-/

public section

/-- In a tower of fields `k ⊆ K ⊆ L`, finite generation of `L / k` implies finite
generation of `K / k`. -/
theorem Algebra.EssFiniteType.left_of_field (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.EssFiniteType k L] : Algebra.EssFiniteType k K := by
  have : FinTrdeg k K := by
    let i := IsScalarTower.toAlgHom k K L
    exact FinTrdeg.of_trdeg (Cardinal.lift_lt_aleph0.mp
      ((lift_trdeg_le_of_injective i i.injective).trans_lt
        (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0 k L))))
  obtain ⟨E, hE, hK⟩ := FinTrdeg.exists_fg_isAlgebraic k K
  have : Algebra.EssFiniteType k E := IntermediateField.essFiniteType_iff.mpr hE
  have : Algebra.EssFiniteType E L := .of_comp k E L
  let i := IsScalarTower.toAlgHom E K L
  let j : K →ₐ[E] algebraicClosure E L := i.codRestrict _ fun x ↦
    (map_mem_algebraicClosure_iff i).mpr
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x))
  have : Module.Finite E K := Module.Finite.of_injective j.toLinearMap j.injective
  exact .comp k E K

namespace Field

/-- Over any prime field, finite generation as a field is equivalent to finite generation
as an extension of that field. This generalizes `Field.fg_iff_essFiniteType` to a specified
prime field such as `ℚ` or `ZMod p`. -/
theorem fg_iff_essFiniteType_of_subsingleton_subfield (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Subsingleton (Subfield k)] : Field.FG K ↔ Algebra.EssFiniteType k K := by
  have h : (algebraMap k K).fieldRange = ⊥ := by
    rw [RingHom.fieldRange_eq_map, Subsingleton.elim (⊤ : Subfield k) ⊥, Subfield.map_bot]
  rw [← IntermediateField.fg_top_iff, fg_iff, IntermediateField.FG]
  refine exists_congr fun s ↦ ?_
  rw [← IntermediateField.toSubfield_eq_top, IntermediateField.adjoin_toSubfield,
    Subfield.closure_union, ← RingHom.coe_fieldRange]
  simp only [Subfield.closure_eq, h, bot_sup_eq]

/-- A field extension is finitely generated over the prime field exactly when its base is
finitely generated over the prime field and the extension itself is finitely generated. -/
theorem fg_iff_fg_and_essFiniteType (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Field.FG L ↔ Field.FG K ∧ Algebra.EssFiniteType K L := by
  let k := (⊥ : Subfield K)
  rw [fg_iff_essFiniteType_of_subsingleton_subfield k L, fg_iff_essFiniteType]
  exact ⟨fun _ ↦ ⟨.left_of_field k K L, .of_comp k K L⟩, fun ⟨_, _⟩ ↦ .comp k K L⟩

end Field
