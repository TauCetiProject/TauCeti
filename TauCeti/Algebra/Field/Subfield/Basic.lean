/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Subfield algebra structures and equivalences

When `k` is an `R`-algebra and `S` is a subfield of `k` containing the image of
`algebraMap R k`, codomain restriction equips `S` with an `R`-algebra structure forming a
scalar tower `R → S → k`.

`RingEquiv.subfieldCongr` identifies two equal subfields. This file also records that it keeps
the underlying element of the ambient field, the subfield analogue of Mathlib's
`RingEquiv.coe_subringCongr_apply`. Finally, the prime subfield is itself a prime field.

## Main definitions

* `Subfield.restrictAlgebra`: the `R`-algebra structure on a subfield `S` containing the image of
  `algebraMap R k`.
* `RingHom.botSubfieldEquiv`: a division ring homomorphism identifies the prime subfields.

## Main results

* `Subfield.isScalarTower_restrictAlgebra`: the scalar tower `IsScalarTower R S k` for
  `S.restrictAlgebra`.
* `RingEquiv.coe_subfieldCongr_apply`: `RingEquiv.subfieldCongr` keeps the underlying element
  of the ambient field.
* `RingHom.botSubfieldEquiv_apply_coe`: the induced prime-subfield equivalence acts by the
  original homomorphism on underlying elements.
* `Subfield.subsingleton_subfield_bot`: the prime subfield is a prime field, its only subfield
  being itself.
-/

public section

namespace Subfield

variable {R k : Type*} [CommSemiring R] [Field k] [Algebra R k]

/-- When the structure map `algebraMap R k` takes values in a subfield `S` of `k`, codomain
restriction equips `S` with an `R`-algebra structure. -/
@[instance_reducible]
def restrictAlgebra (S : Subfield k) (hR : ∀ r : R, algebraMap R k r ∈ S) : Algebra R S :=
  RingHom.toAlgebra ((algebraMap R k).codRestrict S hR)

/-- The restricted `R`-algebra structure on a subfield `S` of `k` containing the image of `R`
forms a scalar tower `R → S → k`. -/
theorem isScalarTower_restrictAlgebra (S : Subfield k)
    (hR : ∀ r : R, algebraMap R k r ∈ S) :
    let := S.restrictAlgebra hR
    IsScalarTower R S k := by
  let := S.restrictAlgebra hR
  refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
  rw [Algebra.algebraMap_ofSubsemiring_apply, RingHom.algebraMap_toAlgebra,
    RingHom.codRestrict_apply]

end Subfield

namespace RingEquiv

variable {K : Type*} [DivisionRing K] {s t : Subfield K}

/-- `RingEquiv.subfieldCongr` keeps the underlying element of the ambient field. -/
@[simp]
theorem coe_subfieldCongr_apply (h : s = t) (x : s) : (subfieldCongr h x : K) = x :=
  rfl

end RingEquiv

/-- A division ring homomorphism `f` induces an isomorphism between the prime subfields. -/
noncomputable def RingHom.botSubfieldEquiv {K L : Type*} [DivisionRing K] [DivisionRing L]
    (f : K →+* L) : (⊥ : Subfield K) ≃+* (⊥ : Subfield L) :=
  let g := f.comp (⊥ : Subfield K).subtype
  have hrange : g.fieldRange = (⊥ : Subfield L) :=
    calc
      g.fieldRange = ((⊥ : Subfield K).subtype.fieldRange).map f :=
        (RingHom.map_fieldRange f (⊥ : Subfield K).subtype).symm
      _ = (⊥ : Subfield K).map f :=
        congrArg (Subfield.map f) (Subfield.fieldRange_subtype _)
      _ = ⊥ := Subfield.map_bot f
  g.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hrange)

/-- The prime-subfield equivalence induced by `f` acts by `f` on underlying elements. -/
@[simp]
theorem RingHom.botSubfieldEquiv_apply_coe {K L : Type*} [DivisionRing K] [DivisionRing L]
    (f : K →+* L) (x : (⊥ : Subfield K)) : (f.botSubfieldEquiv x : L) = f x := by
  rw [botSubfieldEquiv]
  simp only [RingEquiv.trans_apply, RingEquiv.coe_subfieldCongr_apply,
    RingHom.rangeRestrictFieldEquiv_apply_coe, RingHom.comp_apply, Subfield.coe_subtype]

/-- The prime subfield of a division ring is a prime field: it has no proper subfield. -/
instance Subfield.subsingleton_subfield_bot {K : Type*} [DivisionRing K] :
    Subsingleton (Subfield (⊥ : Subfield K)) :=
  subsingleton_of_top_le_bot fun x _ ↦ by
    have hx : (x : K) ∈ (⊥ : Subfield (⊥ : Subfield K)).map (⊥ : Subfield K).subtype := by
      rw [Subfield.map_bot]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 hx
    exact (Subtype.ext hyx : y = x) ▸ hy
