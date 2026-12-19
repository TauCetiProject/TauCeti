/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The fixed field of the automorphism group of a normal extension

For a normal extension `E / F`, the fixed field `E ^ Aut(E/F)` sits between `F` and `E` with
`F ⊆ E ^ Aut(E/F)` purely inseparable and `E ^ Aut(E/F) ⊆ E` Galois. This is the splitting of
Stacks, Fields, Lemma 9.27.3(2), whose proof reads "We set `E_insep = E^{Aut(E/F)}`. Details
omitted." Mathlib has the Galois half as `IsGalois.of_fixed_field`; the purely inseparable half
is new here. The two are stated separately, one conclusion each.

Order matters for the consumer (`TauCeti.Ring.IsJapanese.of_isPurelyInseparable`):
the purely inseparable step has to sit *below* the separable one, because the integral closure
of a polynomial ring in a separable extension is no longer a polynomial ring.

## Main results

* `TauCeti.mem_range_algebraMap_of_isSeparable_of_fixed`: for `E / F` normal, a separable element
  of `E` fixed by `Gal(E/F)` lies in `F`.
* `TauCeti.IntermediateField.isPurelyInseparable_fixedField_top`: for `E / F` normal, the fixed
  field of `Gal(E/F)` is purely inseparable over `F`.

## Provenance

The mathematics is Stacks, Fields, Lemma 9.27.3(2) (tag 030M), the splitting used by Stacks
10.161.12 (tag 032N) in its normalization-finiteness argument.
-/

public section

namespace TauCeti

/-- In a normal extension `E / F`, an element of `E` that is separable over `F` and fixed by every
automorphism of `E` over `F` lies in `F`: each of its conjugates is its image under some
automorphism. Without separability the fixed field can be a nontrivial purely inseparable
extension of `F`; `TauCeti.IntermediateField.isPurelyInseparable_fixedField_top` bounds it. -/
theorem mem_range_algebraMap_of_isSeparable_of_fixed {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Normal F E] {x : E} (hsep : IsSeparable F x) (hx : ∀ σ : Gal(E/F), σ x = x) :
    x ∈ Set.range (algebraMap F E) := by
  rw [← Algebra.mem_bot]
  by_contra h
  obtain ⟨y, hne, hy⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep (Normal.splits ‹_› _)).mp h
  obtain ⟨σ, rfl⟩ := hy.symm.exists_algEquiv
  exact hne (hx σ).symm

/-- Source: Stacks, Fields, Lemma 9.27.3(2): "`F ⊂ E_insep` is purely inseparable", with
`E_insep = E^{Aut(E/F)}` (proof: "Details omitted"). For a normal extension `E / F`, the fixed
field of the full automorphism group is purely inseparable over `F`. -/
theorem IntermediateField.isPurelyInseparable_fixedField_top (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Normal F E] :
    IsPurelyInseparable F (IntermediateField.fixedField (⊤ : Subgroup Gal(E/F))) := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  -- The explicit inclusion avoids inferring the intermediate field through a scalar tower.
  have hsep : IsSeparable F (x : E) :=
    hx.map (IntermediateField.val _) Subtype.val_injective
  obtain ⟨a, ha⟩ :=
    mem_range_algebraMap_of_isSeparable_of_fixed hsep fun σ ↦ x.property ⟨σ, Subgroup.mem_top σ⟩
  exact ⟨a, Subtype.ext <| (IntermediateField.coe_algebraMap_apply _ a).trans ha⟩

end TauCeti
