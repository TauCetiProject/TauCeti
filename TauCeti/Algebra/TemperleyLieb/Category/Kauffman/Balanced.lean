/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Braiding
public import TauCeti.Algebra.TemperleyLieb.Category.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced

/-!
# The twist of the Kauffman braiding

The Temperley–Lieb category is pivotal, so the Kauffman braiding of `TLCat R δ` at
`δ = -(A ^ 2 + A⁻¹ ^ 2)` has a balanced structure (`TauCeti.TLCat.kauffmanBalanced`). Its twist on
one strand is `-A ^ 3` (`TauCeti.TLCat.kauffmanBalanced_twist_one`), the value of a kink.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} (A : Rˣ) (hA : δ = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2))

/-- The balanced structure of the Kauffman braiding that is given by the pivotal structure of the
Temperley–Lieb category. -/
@[implicit_reducible]
noncomputable def kauffmanBalanced :
    letI := kauffmanBraiding A hA
    BalancedCategory (TLCat R δ) :=
  letI := kauffmanBraiding A hA
  balancedOfBraidedPivotal (TLCat R δ)

/-- **The twist of one strand is `-A ^ 3`.** -/
theorem kauffmanBalanced_twist_one :
    letI := kauffmanBraiding A hA
    letI := kauffmanBalanced A hA
    (BalancedCategory.twist (C := TLCat R δ)).hom.app (of 1) = (-(A : R) ^ 3) • 𝟙 (of 1) := by
  let := kauffmanBraiding A hA
  have hδ : η_ (of 1 : TLCat R δ) (of 1) ≫ ε_ (of 1 : TLCat R δ) (of 1) =
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 𝟙 (𝟙_ (TLCat R δ)) := by
    rw [coevaluation_comp_evaluation_one, ← hA]
  have h := kauffmanCrossing_kink hδ
  have hβ : (BraidedCategory.braiding (of 1 : TLCat R δ) (of 1)).hom =
      kauffmanCrossing (of 1 : TLCat R δ) A := by
    refine (kauffmanBraiding_one_one hA).trans ?_
    rw [kauffmanCrossing_def, coevaluation_one, evaluation_one]
    rfl
  rw [← hβ] at h
  refine (balancedOfBraidedPivotal_twist_hom_app (C := TLCat R δ) (of 1)).trans ?_
  rw [pivotalIsoApp_hom, Category.id_comp, drinfeldIso_inv_eq]
  exact h

end TauCeti.TLCat
