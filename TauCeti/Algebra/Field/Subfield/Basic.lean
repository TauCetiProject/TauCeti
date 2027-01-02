/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Subfield algebra structures and equivalences

When `k` is an `R`-algebra and `S` is a subfield of `k` containing the image of
`algebraMap R k`, codomain restriction equips `S` with an `R`-algebra structure forming a
scalar tower `R → S → k`.

`RingEquiv.subfieldCongr` identifies two equal subfields. This file also records that it, like
`Subfield.inclusion`, keeps the underlying element of the ambient field, the subfield analogues of
Mathlib's `RingEquiv.coe_subringCongr_apply` and `Subring.coe_inclusion`. A ring endomorphism of
a field is an algebra homomorphism over its fixed field. Finally, the prime
subfield is itself a prime field, and each of its elements is a quotient of coprime integers; in
particular it is countable.

## Main definitions

* `Subfield.restrictAlgebra`: the `R`-algebra structure on a subfield `S` containing the image of
  `algebraMap R k`.
* `RingHom.toAlgHomEqLocusField`: a ring endomorphism of a field, as an algebra homomorphism over
  its fixed field.
* `RingHom.botSubfieldEquiv`: a division ring homomorphism identifies the prime subfields.

## Main results

* `Subfield.isScalarTower_restrictAlgebra`: the scalar tower `IsScalarTower R S k` for
  `S.restrictAlgebra`.
* `Subfield.coe_inclusion`, `Subfield.subtype_comp_inclusion`: `Subfield.inclusion` keeps the
  underlying element of the ambient field.
* `RingEquiv.coe_subfieldCongr_apply`: `RingEquiv.subfieldCongr` keeps the underlying element
  of the ambient field.
* `RingHom.algebraMap_fieldRange_comp_rangeRestrictField`: a homomorphism to a field is its
  corestriction to its image followed by the inclusion of the image.
* `RingHom.botSubfieldEquiv_apply_coe`: the induced prime-subfield equivalence acts by the
  original homomorphism on underlying elements.
* `Subfield.subsingleton_subfield_bot`: the prime subfield is a prime field, its only subfield
  being itself.
* `Subfield.exists_isCoprime_of_mem_bot`: an element of the prime subfield of a field is a
  quotient of coprime integers.
* `Subfield.countable_bot`: the prime subfield of a division ring is countable.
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

namespace Subfield

variable {K : Type*} [DivisionRing K] {S T : Subfield K}

/-- `Subfield.inclusion` keeps the underlying element of the ambient division ring, the subfield
analogue of Mathlib's `Subring.coe_inclusion`. -/
@[simp]
theorem coe_inclusion (h : S ≤ T) (x : S) : (inclusion h x : K) = x :=
  rfl

/-- Following `Subfield.inclusion` by the inclusion of the larger subfield is the inclusion of the
smaller one. -/
@[simp]
theorem subtype_comp_inclusion (h : S ≤ T) : T.subtype.comp (inclusion h) = S.subtype :=
  rfl

end Subfield

namespace RingEquiv

variable {K : Type*} [DivisionRing K] {s t : Subfield K}

/-- `RingEquiv.subfieldCongr` keeps the underlying element of the ambient field. -/
@[simp]
theorem coe_subfieldCongr_apply (h : s = t) (x : s) : (subfieldCongr h x : K) = x :=
  rfl

end RingEquiv

namespace RingHom

variable {K : Type*} [Field K] (σ : K →+* K)

/-- A ring endomorphism `σ` of a field, as an algebra homomorphism over its fixed field
`σ.eqLocusField (RingHom.id K)`. -/
@[expose] def toAlgHomEqLocusField : K →ₐ[σ.eqLocusField (RingHom.id K)] K :=
  { σ with commutes' := fun r ↦ r.property }

/-- `RingHom.toAlgHomEqLocusField σ` acts as `σ`. -/
@[simp]
theorem coe_toAlgHomEqLocusField : ⇑σ.toAlgHomEqLocusField = σ :=
  rfl

end RingHom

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

/-- A homomorphism `f : K →+* L` of fields is its corestriction to the image `f K` followed by the
structure map of `L` as an algebra over `f K`. -/
@[simp]
theorem RingHom.algebraMap_fieldRange_comp_rangeRestrictField {K L : Type*} [DivisionRing K]
    [Field L] (f : K →+* L) : (algebraMap f.fieldRange L).comp f.rangeRestrictField = f :=
  RingHom.ext fun x ↦ by simp [Subfield.algebraMap_ofSubfield]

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

/-- An element `x` of the prime subfield of a field `K` is a quotient of coprime integers: there
are coprime `a b : ℤ` with `b` nonzero in `K` and `x * b = a`. -/
theorem Subfield.exists_isCoprime_of_mem_bot {K : Type*} [Field K] {x : K}
    (hx : x ∈ (⊥ : Subfield K)) : ∃ a b : ℤ, IsCoprime a b ∧ (b : K) ≠ 0 ∧ x * b = a := by
  rw [← closure_empty, mem_closure_iff, Subring.closure_empty] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := Subring.mem_bot.1 hy
  obtain ⟨b, rfl⟩ := Subring.mem_bot.1 hz
  rcases eq_or_ne (b : K) 0 with hb | hb
  · exact ⟨0, 1, isCoprime_zero_left.2 isUnit_one, by simp, by simp [hb]⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  -- Divide `a` and `b` by their greatest common divisor `g`.
  set g := gcd a b
  have ha : ((a / g : ℤ) : K) * g = a := by
    rw [← Int.cast_mul, Int.ediv_mul_cancel (gcd_dvd_left a b)]
  have hb' : ((b / g : ℤ) : K) * g = b := by
    rw [← Int.cast_mul, Int.ediv_mul_cancel (gcd_dvd_right a b)]
  have hg : (g : K) ≠ 0 := right_ne_zero_of_mul (hb' ▸ hb)
  have hbg : ((b / g : ℤ) : K) ≠ 0 := left_ne_zero_of_mul (hb' ▸ hb)
  refine ⟨a / g, b / g, isCoprime_div_gcd_div_gcd (p := a) hb0, hbg, ?_⟩
  rw [← ha, ← hb', mul_div_mul_right _ _ hg, div_mul_cancel₀ _ hbg]

/-- The prime subfield of a division ring is countable, as the subfield generated by the empty
set. -/
instance Subfield.countable_bot {K : Type*} [DivisionRing K] : Countable (⊥ : Subfield K) :=
  Cardinal.mk_le_aleph0_iff.1 <| by
    simpa [← Subfield.closure_empty] using Subfield.cardinalMk_closure_le_max (∅ : Set K)
