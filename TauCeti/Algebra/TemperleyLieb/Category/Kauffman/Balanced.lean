/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Braiding
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced

/-!
# The twist of the Kauffman braiding

The Temperley–Lieb category is pivotal, so the Kauffman braiding of `TLCat R δ` at
`δ = -(A ^ 2 + A⁻¹ ^ 2)` has a balanced structure (`Units.kauffmanBalanced`). Its twist on
one strand is `-A ^ 3` (`Units.kauffmanBalanced_twist_one`), the value of a kink.
-/

public section

open CategoryTheory MonoidalCategory

namespace Units

open TauCeti TauCeti.TLCat TauCeti.TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} (A : Rˣ) (hA : δ = jonesDelta A)

/-- The balanced structure of the Kauffman braiding that is given by the pivotal structure of the
Temperley–Lieb category. -/
@[implicit_reducible]
noncomputable def kauffmanBalanced :
    letI := A.kauffmanBraiding hA
    BalancedCategory (TLCat R δ) :=
  letI := A.kauffmanBraiding hA
  balancedOfBraidedPivotal (TLCat R δ)

theorem kauffmanBalanced_def :
    letI := A.kauffmanBraiding hA
    A.kauffmanBalanced hA = balancedOfBraidedPivotal (TLCat R δ) := (rfl)

/-- **The twist of one strand is `-A ^ 3`.** The priority is high because
`balancedOfBraidedPivotal_twist_hom_app` also applies to the left-hand side, and rewrites it to the
Drinfeld isomorphism. -/
@[simp high]
theorem kauffmanBalanced_twist_one :
    letI := A.kauffmanBraiding hA
    letI := A.kauffmanBalanced hA
    (BalancedCategory.twist (C := TLCat R δ)).hom.app (of 1) = (-(A : R) ^ 3) • 𝟙 (of 1) := by
  let := A.kauffmanBraiding hA
  have h := kauffmanCrossing_kink (coevaluation_comp_evaluation_one_of_eq hA)
  rw [← kauffmanBraiding_one_one_eq_kauffmanCrossing hA] at h
  refine (balancedOfBraidedPivotal_twist_hom_app (C := TLCat R δ) (of 1)).trans ?_
  rw [pivotalIsoApp_hom, Category.id_comp, drinfeldIso_inv_eq]
  exact h

end Units
