/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
import TauCeti.FieldTheory.FunctionField.Place.Zeros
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

## Main definitions

* `TauCeti.tameImage k K`: the families of tame symbols of the classes of `K₂ᴹ(K)`.

## Main results

* `TauCeti.mem_tameImage_iff_exists_tame_eq`: the tame image consists of the families of tame
  values of symbol candidates.
* `TauCeti.finite_mulSupport_of_mem_tameImage`: a family in the tame image is trivial at all but
  finitely many places.
* `TauCeti.finprod_normUnits_eq_one_of_mem_tameImage`: Weil reciprocity for the tame image.
* `TauCeti.finprod_normUnits_mul`: multiplicativity of the product of the norms on families with
  finite support.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Localization Theorem III.6.5 and Weil Reciprocity Formula V.6.12.1.
-/

public section

namespace TauCeti

open Function SymbolCandidate

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k K) in
/-- The **tame image** of `K / k`: the subgroup of the families of units of the residue fields at
the places of `K / k` that are the tame symbols of a class of `K₂ᴹ(K)`. -/
def tameImage : Subgroup (∀ P : Place k K, P.ResidueFieldˣ) where
  carrier := {w | ∃ z : MilnorK.degree K 2, ∀ P : Place k K, P.tameHom z = .ofMul (w P)}
  one_mem' := ⟨0, fun P ↦ by simp⟩
  mul_mem' := by
    rintro v w ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, fun P ↦ by rw [map_add, hy, hz, Pi.mul_apply, ofMul_mul]⟩
  inv_mem' := by
    rintro w ⟨z, hz⟩
    exact ⟨-z, fun P ↦ by rw [map_neg, hz, Pi.inv_apply, ofMul_inv]⟩

/-- A family lies in the tame image exactly when it is the family of tame symbols of a class of
`K₂ᴹ(K)`. -/
theorem mem_tameImage_iff {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔
      ∃ z : MilnorK.degree K 2, ∀ P : Place k K, P.tameHom z = .ofMul (w P) :=
  Iff.rfl

/-- The tame image consists of the families of tame values of symbol candidates. -/
theorem mem_tameImage_iff_exists_tame_eq {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔ ∃ α : SymbolCandidate K, ∀ P : Place k K, tame P α = w P := by
  simp only [mem_tameImage_iff, toK2_surjective.exists, Place.tameHom_toK2,
    EmbeddingLike.apply_eq_iff_eq]

/-- The tame values of a pair of functions form a family in the tame image. -/
theorem tameValue_mem_tameImage (f g : Kˣ) :
    (fun P : Place k K ↦ P.tameValue f g) ∈ tameImage k K :=
  mem_tameImage_iff_exists_tame_eq.2 ⟨.single (f, g) 1, fun P ↦ by simp⟩

/-- **A family in the tame image is trivial at all but finitely many places.** -/
theorem finite_mulSupport_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    {P | w P ≠ 1}.Finite := by
  obtain ⟨α, hα⟩ := mem_tameImage_iff_exists_tame_eq.1 hw
  refine (α.support.finite_toSet.biUnion fun fg _ ↦
    (Place.finite_setOf_ord_ne_zero hK (fg.1 : K)).union
      (Place.finite_setOf_ord_ne_zero hK (fg.2 : K))).subset fun P hP ↦ ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at h
  exact hP (hα P ▸ tame_of_forall_ord_eq_zero P fun fg hfg ↦ h fg hfg)

/-- **Weil reciprocity for the tame image**: the norms of a family in the tame image multiply to
one. -/
theorem finprod_normUnits_eq_one_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    ∏ᶠ P, Algebra.normUnits k (w P) = 1 := by
  obtain ⟨α, hα⟩ := mem_tameImage_iff_exists_tame_eq.1 hw
  simp only [← hα, finprod_normUnits_tame_eq_one hK α]

/-- The norms of a family with finite support have finite support. -/
private theorem finite_mulSupport_normUnits {w : ∀ P : Place k K, P.ResidueFieldˣ}
    (hw : {P | w P ≠ 1}.Finite) : (mulSupport fun P ↦ Algebra.normUnits k (w P)).Finite :=
  hw.subset fun P hP h ↦ hP (by simp only [h, map_one])

/-- The product of the norms is multiplicative on the families with finite support. -/
theorem finprod_normUnits_mul {v w : ∀ P : Place k K, P.ResidueFieldˣ}
    (hv : {P | v P ≠ 1}.Finite) (hw : {P | w P ≠ 1}.Finite) :
    ∏ᶠ P, Algebra.normUnits k ((v * w) P) =
      (∏ᶠ P, Algebra.normUnits k (v P)) * ∏ᶠ P, Algebra.normUnits k (w P) := by
  simp only [Pi.mul_apply, map_mul]
  exact finprod_mul_distrib (finite_mulSupport_normUnits hv) (finite_mulSupport_normUnits hw)

end TauCeti
