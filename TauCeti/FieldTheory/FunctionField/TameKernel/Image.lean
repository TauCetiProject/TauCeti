/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.TameKernel.Basic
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
* `TauCeti.finite_setOf_ne_one_of_mem_tameImage`: a family in the tame image is trivial at all but
  finitely many places.
* `TauCeti.finprod_normUnits_eq_one_of_mem_tameImage`: Weil reciprocity for the tame image.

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

/-- **A family in the tame image is trivial at all but finitely many places.** -/
theorem finite_setOf_ne_one_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    {P | w P ≠ 1}.Finite := by
  obtain ⟨α, hα⟩ := mem_tameImage_iff_exists_tame_eq.1 hw
  refine (divisorSupport hK α).finite_toSet.subset fun P hP ↦ by_contra fun h ↦ hP ?_
  rw [← hα P]
  exact tame_of_forall_ord_eq_zero P ((notMem_divisorSupport_iff hK).1 h)

/-- **Weil reciprocity for the tame image**: the norms of a family in the tame image multiply to
one. -/
theorem finprod_normUnits_eq_one_of_mem_tameImage (hK : IsFunctionField k K)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : w ∈ tameImage k K) :
    ∏ᶠ P, Algebra.normUnits k (w P) = 1 := by
  obtain ⟨α, hα⟩ := mem_tameImage_iff_exists_tame_eq.1 hw
  simp only [← hα, finprod_normUnits_tame_eq_one hK α]

end TauCeti
