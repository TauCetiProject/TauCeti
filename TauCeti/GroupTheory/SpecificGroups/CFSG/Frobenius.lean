/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.SepClosedSubfield
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Closure

/-!
# The field Frobenius of a Lie-type index

On the ordinary and graph-twisted branches of the CFSG list the Steinberg endomorphism starts from
the map `x ↦ x ^ q` on the algebraic closure of the prime field, where `q` is the Frobenius
parameter recorded by the index; on the Suzuki--Ree and Tits branches the Steinberg map is instead
an odd power of a half-Frobenius, whose square is that same `x ↦ x ^ q`. Either way `𝔽_q` is the
field of definition, so the map is worth having for every valid index. This file constructs it,
`TauCeti.ValidLieTypeIndex.frobeniusEquiv`, and identifies the field it fixes.

The construction is Mathlib's iterated Frobenius. Writing `q = p ^ e` with
`TauCeti.LieTypeIndex.fieldExponent`, the map is the `e`-fold iterate of the `p`-power Frobenius of
`TauCeti.ValidLieTypeIndex.Closure`, which is a ring *automorphism* because an algebraically closed
field is perfect. Its fixed field is the copy of `𝔽_q` inside the closure: it has exactly `q`
elements, it is the unique subfield with that many, and every element of the closure is fixed by
some positive iterate. So the ambient field of a group of Lie type is the union of the finite
fields that its Frobenius powers cut out, and the field of definition attached to the index is the
one cut out by `frobeniusEquiv` itself.

Nothing here concerns a group. The graph-twisted branches compose this map with a diagram
automorphism and the Suzuki--Ree branches replace it by an odd power of a half-Frobenius, and both
of those act on a group and not on the field; the field-level map is the same `x ↦ x ^ q` on every
branch, which is why it is defined for every valid index and not only for the untwisted ones.

## Main definitions

* `TauCeti.ValidLieTypeIndex.frobeniusEquiv`: the `q`-power Frobenius automorphism of the closure.
* `TauCeti.ValidLieTypeIndex.fixedField`: the subfield it fixes.

## Main results

* `TauCeti.ValidLieTypeIndex.frobeniusEquiv_apply` and
  `TauCeti.ValidLieTypeIndex.iterate_frobeniusEquiv_apply`: the Frobenius and its iterates raise to
  the corresponding powers of `q`.
* `TauCeti.ValidLieTypeIndex.card_fixedField`: the fixed field has `q` elements.
* `TauCeti.ValidLieTypeIndex.eq_fixedField_of_natCard`: it is the only subfield with `q` elements.
* `TauCeti.ValidLieTypeIndex.nonempty_fixedField_ringEquiv_galoisField`: it is a copy of
  `GaloisField p e`.
* `TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`: a chosen embedding of that `GaloisField`
  into the closure, with image exactly the fixed field.
* `TauCeti.ValidLieTypeIndex.mem_frobeniusFixedSubfield_iff_iterate_frobeniusEquiv_eq`: the `k`-th
  iterate fixes the subfield at exponent `e * k`, which for `k ≠ 0` is the field of `q ^ k`
  elements.
* `TauCeti.ValidLieTypeIndex.extensionGaloisFieldEmbedding` and
  `TauCeti.ValidLieTypeIndex.mem_range_extensionGaloisFieldEmbedding_iff`: a chosen embedding of
  `GaloisField p (e * k)` into the closure, with image the solutions of `x ^ (q ^ k) = x`.
* `TauCeti.ValidLieTypeIndex.exists_iterate_frobeniusEquiv_eq`: every element of the closure is
  fixed by some positive iterate.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
* D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Number 3, §2.
-/

public section

namespace TauCeti.ValidLieTypeIndex

noncomputable section

variable (d : ValidLieTypeIndex)

/-! ## The Frobenius automorphism -/

/-- The `q`-power Frobenius of the algebraic closure attached to a valid Lie-type index, where
`q = d.fieldOrder`.

It is the `fieldExponent`-fold iterate of the `p`-power Frobenius, and is an automorphism rather
than merely an endomorphism because an algebraically closed field is perfect. -/
def frobeniusEquiv : d.Closure ≃+* d.Closure :=
  iterateFrobeniusEquiv d.Closure d.characteristic d.fieldExponent

/-- The Frobenius attached to an index raises to the power recorded by the index. -/
@[simp]
theorem frobeniusEquiv_apply (x : d.Closure) : d.frobeniusEquiv x = x ^ d.fieldOrder := by
  rw [frobeniusEquiv, iterateFrobeniusEquiv_def, ← d.fieldOrder_eq_characteristic_pow]

/-- The Frobenius attached to an index is the `q`-power map. This is the form iteration and
composition arguments use, `frobeniusEquiv_apply` being the pointwise one.

This is not a `simp` lemma: `simp only [coe_frobeniusEquiv]` already proves
`frobeniusEquiv_apply`, so annotating it would make that lemma a `simpNF` violation. -/
theorem coe_frobeniusEquiv : ⇑d.frobeniusEquiv = (· ^ d.fieldOrder) :=
  funext d.frobeniusEquiv_apply

/-- Iterating the Frobenius attached to an index raises to the corresponding power of `q`. This is
the form the graph-twisted branches use: their Steinberg map has an `r`-th power equal to the plain
`Frob_{q ^ r}`, with `r` the order of the diagram automorphism. -/
theorem iterate_frobeniusEquiv_apply (k : ℕ) (x : d.Closure) :
    (d.frobeniusEquiv : d.Closure → d.Closure)^[k] x = x ^ d.fieldOrder ^ k := by
  rw [coe_frobeniusEquiv, pow_iterate]

/-! ## The field of definition -/

/-- The subfield of the algebraic closure fixed by the Frobenius attached to a valid Lie-type
index: the copy of `𝔽_q` inside the closure, with `q = d.fieldOrder`. -/
def fixedField : Subfield d.Closure :=
  frobeniusFixedSubfield d.Closure d.characteristic d.fieldExponent

/-- The fixed field is the Frobenius-fixed subfield at the exponent recorded by the index. -/
theorem fixedField_def :
    d.fixedField = frobeniusFixedSubfield d.Closure d.characteristic d.fieldExponent := (rfl)

variable {d}

/-- Membership in the fixed field is the equation `x ^ q = x`. -/
@[simp]
theorem mem_fixedField {x : d.Closure} : x ∈ d.fixedField ↔ x ^ d.fieldOrder = x := by
  rw [fixedField, mem_frobeniusFixedSubfield, d.fieldOrder_eq_characteristic_pow]

/-- The fixed field is the fixed-point set of the Frobenius, which is what makes it the field of
definition of the group cut out by that Frobenius. -/
theorem mem_fixedField_iff_frobeniusEquiv_eq {x : d.Closure} :
    x ∈ d.fixedField ↔ d.frobeniusEquiv x = x := by
  rw [mem_fixedField, frobeniusEquiv_apply]

variable (d)

/-- The fixed field is finite. The exponent is positive on every branch of the index, so unlike the
general statement this needs no side condition. -/
instance : Finite d.fixedField :=
  finite_frobeniusFixedSubfield d.Closure d.characteristic d.fieldExponent
    d.fieldExponent_pos.ne'

/-- **The field of definition has `q` elements.** The subfield of the algebraic closure fixed by
the Frobenius attached to a valid Lie-type index has exactly `d.fieldOrder` elements.

This is not a `simp` lemma: `mem_fixedField` already rewrites the membership under the coercion,
so the left-hand side is not in `simp`-normal form. -/
theorem card_fixedField : Nat.card d.fixedField = d.fieldOrder := by
  rw [fixedField,
    card_frobeniusFixedSubfield d.Closure d.characteristic d.fieldExponent
      d.fieldExponent_pos.ne',
    ← d.fieldOrder_eq_characteristic_pow]

/-- The fixed field is the unique subfield of the closure with `d.fieldOrder` elements, so the
index determines it without reference to the Frobenius that cut it out. -/
theorem eq_fixedField_of_natCard {F : Subfield d.Closure}
    (hF : Nat.card F = d.fieldOrder) : F = d.fixedField :=
  eq_frobeniusFixedSubfield_of_natCard d.Closure d.characteristic d.fieldExponent
    (by rw [hF, d.fieldOrder_eq_characteristic_pow])

/-- The fixed field is a copy of Mathlib's `GaloisField`, non-canonically. -/
theorem nonempty_fixedField_ringEquiv_galoisField :
    Nonempty (d.fixedField ≃+* GaloisField d.characteristic d.fieldExponent) :=
  nonempty_frobeniusFixedSubfield_ringEquiv_galoisField d.Closure d.characteristic d.fieldExponent
    d.fieldExponent_pos.ne'

/-- A chosen isomorphism from Mathlib's finite field of order `d.fieldOrder` to the fixed field
inside the closure. There is no canonical such isomorphism; this choice is used only to compare
matrix constructions whose coefficients live in the two realizations of the same finite field. -/
noncomputable def galoisFieldEquivFixedField :
    GaloisField d.characteristic d.fieldExponent ≃+* d.fixedField :=
  (Classical.choice d.nonempty_fixedField_ringEquiv_galoisField).symm

/-- The embedding of Mathlib's finite field of order `d.fieldOrder` into the algebraic closure,
obtained from a chosen isomorphism with the Frobenius-fixed field. -/
noncomputable def galoisFieldEmbedding :
    GaloisField d.characteristic d.fieldExponent →+* d.Closure :=
  d.fixedField.subtype.comp d.galoisFieldEquivFixedField.toRingHom

/-- The finite-field embedding is the inclusion of the chosen fixed-field representative. -/
@[simp]
theorem galoisFieldEmbedding_apply
    (x : GaloisField d.characteristic d.fieldExponent) :
    d.galoisFieldEmbedding x = d.galoisFieldEquivFixedField x :=
  (rfl)

/-- The image of the chosen finite-field embedding is exactly the Frobenius-fixed field, viewed
as a subring of the closure. -/
theorem range_galoisFieldEmbedding :
    RingHom.range d.galoisFieldEmbedding = d.fixedField.toSubring := by
  rw [galoisFieldEmbedding, ← RingHom.map_range,
    RingHom.range_eq_top.mpr d.galoisFieldEquivFixedField.surjective, ← RingHom.range_eq_map]
  exact Subring.range_subtype _

/-- The image of the chosen finite-field embedding is the subring of the closure fixed by the
`q`-power Frobenius. -/
theorem range_galoisFieldEmbedding_eq_frobeniusFixedSubring :
    RingHom.range d.galoisFieldEmbedding =
      frobeniusFixedSubring d.Closure d.characteristic d.fieldExponent := by
  rw [range_galoisFieldEmbedding, fixedField_def, toSubring_frobeniusFixedSubfield]

variable {d}

/-- An element of the closure belongs to the image of the chosen finite-field embedding exactly
when it is fixed by the `q`-power Frobenius.

This is not a `simp` lemma: `RingHom.mem_range` already unfolds the left-hand side into an
existential, so it is not in `simp`-normal form. -/
theorem mem_range_galoisFieldEmbedding_iff {x : d.Closure} :
    x ∈ RingHom.range d.galoisFieldEmbedding ↔ x ^ d.fieldOrder = x := by
  rw [d.range_galoisFieldEmbedding]
  exact d.mem_fixedField

/-- The elements fixed by the `k`-th iterate of the Frobenius are the fixed subfield at exponent
`fieldExponent * k`, which for `k ≠ 0` is by `card_frobeniusFixedSubfield` the field of `q ^ k`
elements. This identifies the field of definition of a graph-twisted family's ambient untwisted
group: the degree `r` extension of `𝔽_q`, with `r` the order of the diagram automorphism. -/
theorem mem_frobeniusFixedSubfield_iff_iterate_frobeniusEquiv_eq {k : ℕ} {x : d.Closure} :
    x ∈ frobeniusFixedSubfield d.Closure d.characteristic (d.fieldExponent * k) ↔
      (d.frobeniusEquiv : d.Closure → d.Closure)^[k] x = x := by
  rw [← Subfield.mem_toSubring, toSubring_frobeniusFixedSubfield,
    mem_frobeniusFixedSubring_mul_iff_iterate_eq, frobeniusEquiv, coe_iterateFrobeniusEquiv]

variable (d) in
/-- A chosen isomorphism from Mathlib's field `GaloisField p (e * k)` with `q ^ k` elements to the
subfield of the closure fixed by the `q ^ k`-power Frobenius, for `k ≠ 0`. As for
`galoisFieldEquivFixedField`, there is no canonical such isomorphism. -/
noncomputable def extensionGaloisFieldEquivFixedSubfield (k : ℕ) (hk : k ≠ 0) :
    GaloisField d.characteristic (d.fieldExponent * k) ≃+*
      frobeniusFixedSubfield d.Closure d.characteristic (d.fieldExponent * k) :=
  (Classical.choice (nonempty_frobeniusFixedSubfield_ringEquiv_galoisField d.Closure
    d.characteristic (d.fieldExponent * k) (mul_ne_zero d.fieldExponent_pos.ne' hk))).symm

variable (d) in
/-- **A chosen embedding of the field with `q ^ k` elements into the closure**, for `k ≠ 0`: the
isomorphism `extensionGaloisFieldEquivFixedSubfield` followed by the inclusion. A graph-twisted
family is realized over the field with `q ^ k` elements for `k` the order of its diagram
automorphism. As for `galoisFieldEmbedding`, only its image matters. -/
noncomputable def extensionGaloisFieldEmbedding (k : ℕ) (hk : k ≠ 0) :
    GaloisField d.characteristic (d.fieldExponent * k) →+* d.Closure :=
  (frobeniusFixedSubfield d.Closure d.characteristic (d.fieldExponent * k)).subtype.comp
    (d.extensionGaloisFieldEquivFixedSubfield k hk).toRingHom

/-- The embedding of the field with `q ^ k` elements is the inclusion of the chosen fixed-subfield
representative. -/
@[simp]
theorem extensionGaloisFieldEmbedding_apply {k : ℕ} (hk : k ≠ 0)
    (x : GaloisField d.characteristic (d.fieldExponent * k)) :
    d.extensionGaloisFieldEmbedding k hk x = d.extensionGaloisFieldEquivFixedSubfield k hk x :=
  (rfl)

/-- The image of the chosen embedding of the field with `q ^ k` elements is exactly the subfield
fixed by the `q ^ k`-power Frobenius, viewed as a subring of the closure. -/
theorem range_extensionGaloisFieldEmbedding {k : ℕ} (hk : k ≠ 0) :
    (d.extensionGaloisFieldEmbedding k hk).range =
      (frobeniusFixedSubfield d.Closure d.characteristic (d.fieldExponent * k)).toSubring := by
  rw [extensionGaloisFieldEmbedding, ← RingHom.map_range,
    RingHom.range_eq_top.mpr (d.extensionGaloisFieldEquivFixedSubfield k hk).surjective,
    ← RingHom.range_eq_map]
  exact Subring.range_subtype _

/-- The image of the chosen embedding of the field with `q ^ k` elements is the subring of the
closure fixed by the `q ^ k`-power Frobenius. -/
theorem range_extensionGaloisFieldEmbedding_eq_frobeniusFixedSubring {k : ℕ} (hk : k ≠ 0) :
    (d.extensionGaloisFieldEmbedding k hk).range =
      frobeniusFixedSubring d.Closure d.characteristic (d.fieldExponent * k) := by
  rw [range_extensionGaloisFieldEmbedding, toSubring_frobeniusFixedSubfield]

/-- An element of the closure lies in the image of the chosen embedding of the field with `q ^ k`
elements exactly when it is fixed by the `q ^ k`-power map.

This is not a `simp` lemma: `RingHom.mem_range` already unfolds the left-hand side into an
existential, so it is not in `simp`-normal form. -/
theorem mem_range_extensionGaloisFieldEmbedding_iff {k : ℕ} (hk : k ≠ 0) {x : d.Closure} :
    x ∈ (d.extensionGaloisFieldEmbedding k hk).range ↔ x ^ d.fieldOrder ^ k = x := by
  rw [range_extensionGaloisFieldEmbedding, Subfield.mem_toSubring, mem_frobeniusFixedSubfield,
    d.fieldOrder_eq_characteristic_pow, ← pow_mul]

/-- **The closure is the union of the finite fields inside it.** Every element of the algebraic
closure attached to a valid Lie-type index is fixed by some positive iterate of the Frobenius,
hence lies in a finite subfield of the closure.

Together with `card_fixedField` this places the field of definition of the index inside an
exhaustive tower of finite subfields, and it is why the closure, though itself infinite, carries no
element that is not algebraic over a field of definition. -/
theorem exists_iterate_frobeniusEquiv_eq (x : d.Closure) :
    ∃ k ≠ 0, (d.frobeniusEquiv : d.Closure → d.Closure)^[k] x = x := by
  obtain ⟨n, hn, hx⟩ := exists_mem_frobeniusFixedSubfield d.Closure d.characteristic x
  exact ⟨n, hn, mem_frobeniusFixedSubfield_iff_iterate_frobeniusEquiv_eq.mp
    (frobeniusFixedSubfield_le_of_dvd (dvd_mul_left n d.fieldExponent) hx)⟩

end

end TauCeti.ValidLieTypeIndex
