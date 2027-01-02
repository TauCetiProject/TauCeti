/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
import TauCeti.Data.DFinsupp.Basic
import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Reciprocity

/-!
# The tame image of a function field

Let `K / k` be a field extension. The tame symbols `K₂ᴹ(K) → k(P)ˣ` at the places `P` of `K / k`
form a homomorphism to the group of the families of units `w P ∈ k(P)ˣ`. Its kernel is the tame
kernel `TauCeti.tameKernel k K`. Its image is the **tame image** `TauCeti.tameImage k K`.

For a function field, two conditions are necessary for a family to lie in the tame image: it is
trivial at all but finitely many places, and by Weil reciprocity the product of the norms
`N_{k(P)/k} (w P)` is one. The cokernel of `K₂ᴹ(K) → ⨁_P k(P)ˣ` is a group attached to the curve,
and these conditions are sufficient exactly when the norm to `kˣ` is injective on that cokernel.

The sequence `K₂ᴹ(K) → ⨁_P k(P)ˣ → kˣ` itself is given by the homomorphisms
`TauCeti.totalTameHom` and `TauCeti.totalNormHom`. Its exactness is a statement on the tame image
(`TauCeti.exact_totalTameHom_totalNormHom_iff`).

## Main definitions

* `TauCeti.tameImage k K`: the families of tame symbols of the classes of `K₂ᴹ(K)`.
* `TauCeti.totalTameHom`: the tame symbols at all places, as a homomorphism to the direct sum of the
  groups of units of the residue fields.

## Main results

* `TauCeti.mem_tameImage_iff_exists_tame_eq`: the tame image consists of the families of tame
  values of symbol candidates.
* `TauCeti.finite_setOf_ne_one_of_mem_tameImage`: a family in the tame image is trivial at all but
  finitely many places.
* `TauCeti.finprod_normUnits_eq_one_of_mem_tameImage`: Weil reciprocity for the tame image, and
  `TauCeti.totalNormHom_totalTameHom` is the same for the two homomorphisms.
* `TauCeti.mulSingle_mul_mulSingle_inv_mem_tameImage`: a constant can be moved from a place to any
  linearly equivalent place.
* `TauCeti.exact_totalTameHom_totalNormHom_iff`: the sequence of the two homomorphisms is exact
  exactly when the tame image contains all families with finite support whose norms multiply to one.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Localization Theorem III.6.5 and Weil Reciprocity Formula V.6.12.1.
-/

public section

namespace TauCeti

open AlgebraicGeometry Divisor Function SymbolCandidate

open scoped DirectSum

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k K) in
/-- The **tame image** of `K / k`: the subgroup of the families of units of the residue fields at
the places of `K / k` that are the tame symbols of a class of `K₂ᴹ(K)`. -/
noncomputable def tameImage : Subgroup (∀ P : Place k K, P.ResidueFieldˣ) :=
  (MonoidHom.pi fun P : Place k K ↦ P.tameHom.toMultiplicativeLeft).range

/-- A family lies in the tame image exactly when it is the family of tame symbols of a class of
`K₂ᴹ(K)`. -/
theorem mem_tameImage_iff {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔
      ∃ z : MilnorK.degree K 2, ∀ P : Place k K, P.tameHom z = .ofMul (w P) := by
  simp only [tameImage, MonoidHom.mem_range, funext_iff, Multiplicative.ofAdd.surjective.exists,
    MonoidHom.pi_apply, AddMonoidHom.coe_toMultiplicativeLeft, comp_apply, toAdd_ofAdd,
    ← Additive.toMul.apply_eq_iff_eq (y := Additive.ofMul _), toMul_ofMul]

/-- The tame image consists of the families of tame values of symbol candidates. -/
theorem mem_tameImage_iff_exists_tame_eq {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔ ∃ α : SymbolCandidate K, ∀ P : Place k K, tame P α = w P := by
  simp only [mem_tameImage_iff, toK2_surjective.exists, Place.tameHom_toK2,
    EmbeddingLike.apply_eq_iff_eq]

/-- The tame values of a pair of functions form a family in the tame image. -/
theorem _root_.Units.tameValue_mem_tameImage (f g : Kˣ) :
    (fun P : Place k K ↦ P.tameValue f g) ∈ tameImage k K :=
  mem_tameImage_iff_exists_tame_eq.2 ⟨.single (f, g) 1, fun P ↦ by simp⟩

/-- The **total tame symbol** `K₂ᴹ(K) → ⨁_P k(P)ˣ` of a function field, written additively. Its
component at `P` is the tame symbol `TauCeti.Place.tameHom P`. It is the total tame symbol
`TauCeti.SymbolGroup.totalTameSymbolHom` of the valuations of the places, read in the residue fields
of the places. -/
noncomputable def totalTameHom (hK : IsFunctionField k K) :
    MilnorK.degree K 2 →+ ⨁ P : Place k K, Additive P.ResidueFieldˣ :=
  (DirectSum.map fun P : Place k K ↦ (Units.map
    (P.residueFieldEquivValuationSubring.symm : _ →* P.ResidueField)).toAdditive).comp
    ((SymbolGroup.totalTameSymbolHom (fun P : Place k K ↦ P.valuation) fun f ↦ by
      simpa only [Place.ord_valuation] using Place.finite_setOf_ord_ne_zero hK (f : K)).comp
        (MilnorK.degreeTwoEquiv K).toLinearMap.toAddMonoidHom)

@[simp]
theorem totalTameHom_apply (hK : IsFunctionField k K) (z : MilnorK.degree K 2) (P : Place k K) :
    totalTameHom hK z P = P.tameHom z := by
  simp [totalTameHom, Place.tameHom_apply]

/-- **A family in the tame image is trivial at all but finitely many places.** -/
theorem finite_setOf_ne_one_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    {P | w P ≠ 1}.Finite := by
  obtain ⟨z, hz⟩ := mem_tameImage_iff.1 hw
  simpa [hz, ofMul_eq_zero] using DFinsupp.finite_support (totalTameHom hK z)

/-- **Weil reciprocity for the tame image**: the norms of a family in the tame image multiply to
one. -/
theorem finprod_normUnits_eq_one_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    ∏ᶠ P, Algebra.normUnits k (w P) = 1 := by
  obtain ⟨α, hα⟩ := mem_tameImage_iff_exists_tame_eq.1 hw
  simp only [← hα, finprod_normUnits_tame_eq_one hK α]

/-- The tame image contains the family with the constant `c` at one place, its inverse at a linearly
equivalent place, and one elsewhere. -/
theorem mulSingle_mul_mulSingle_inv_mem_tameImage [DecidableEq (Place k K)]
    (hK : IsFunctionField k K) {P Q : Place k K} (h : (Place.orderSystem hK).LinearlyEquivalent
      (WeilDivisor.ofPoint P) (WeilDivisor.ofPoint Q)) (c : kˣ) :
    (Pi.mulSingle P (Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c) *
      (Pi.mulSingle Q (Units.map (algebraMap k Q.ResidueField : k →* Q.ResidueField) c))⁻¹ :
        ∀ R : Place k K, R.ResidueFieldˣ) ∈ tameImage k K := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simp
  -- the family is given by `{c, t}` for a function `t` whose divisor is `P - Q`
  obtain ⟨t, ht⟩ := (linearlyEquivalent_iff hK).1 h
  convert (Units.map (algebraMap k K : k →* K) c).tameValue_mem_tameImage (k := k) t using 1
  funext R
  rw [R.tameValue_map_algebraMap_left, ← coeff_principal hK, ht]
  rcases eq_or_ne R P with rfl | hRP
  · simp [hPQ, WeilDivisor.coeff_ofPoint_of_ne hPQ]
  rcases eq_or_ne R Q with rfl | hRQ
  · simp [hRP, WeilDivisor.coeff_ofPoint_of_ne hRP]
  · simp [hRP, hRQ, WeilDivisor.coeff_ofPoint_of_ne hRP, WeilDivisor.coeff_ofPoint_of_ne hRQ]

/-! ### Exactness for the tame symbols and the norms on the direct sum -/

/-- **Weil reciprocity**: the total norm of the total tame symbol is trivial. -/
@[simp]
theorem totalNormHom_totalTameHom (hK : IsFunctionField k K) (z : MilnorK.degree K 2) :
    totalNormHom k K (totalTameHom hK z) = 0 := by
  rw [totalNormHom_apply, ofMul_eq_zero]
  exact finprod_normUnits_eq_one_of_mem_tameImage hK
    (mem_tameImage_iff.2 ⟨z, fun P ↦ by rw [totalTameHom_apply, ofMul_toMul]⟩)

/-- The sequence `K₂ᴹ(K) → ⨁_P k(P)ˣ → kˣ` is exact at the middle term exactly when every family
with finite support whose norms multiply to one lies in the tame image. -/
theorem exact_totalTameHom_totalNormHom_iff (hK : IsFunctionField k K) :
    Exact (totalTameHom hK) (totalNormHom k K) ↔ ∀ w : ∀ P : Place k K, P.ResidueFieldˣ,
      {P | w P ≠ 1}.Finite → ∏ᶠ P, Algebra.normUnits k (w P) = 1 → w ∈ tameImage k K := by
  refine ⟨fun h w hw hnorm ↦ ?_, fun h w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · have hw' : {P | Additive.ofMul (w P) ≠ 0}.Finite := by simpa [ofMul_eq_zero] using hw
    obtain ⟨z, hz⟩ := (h (DFinsupp.ofSupportFinite (fun P ↦ Additive.ofMul (w P)) hw')).1 (by
      simpa [totalNormHom_apply, DFinsupp.ofSupportFinite_apply] using hnorm)
    exact mem_tameImage_iff.2 ⟨z, fun P ↦ by
      rw [← totalTameHom_apply hK, hz, DFinsupp.ofSupportFinite_apply]⟩
  · obtain ⟨z, hz⟩ := mem_tameImage_iff.1 (h (fun P ↦ (w P).toMul) (DFinsupp.finite_support w)
      (by rwa [totalNormHom_apply, ofMul_eq_zero] at hw))
    exact ⟨z, DFinsupp.ext fun P ↦ by rw [totalTameHom_apply, hz, ofMul_toMul]⟩
  · rintro ⟨z, rfl⟩
    exact totalNormHom_totalTameHom hK z

end TauCeti
