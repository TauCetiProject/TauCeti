/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-!
# The Milnor sequence for a homological functor

For a distinguished triangle whose second arrow is the product difference of a tower,
`CategoryTheory.Functor.milnor_shortExact` identifies the two ends of the triangle sequence
when the product comparisons in degrees `q - 1` and `q` are isomorphisms. Taking
`H := DerivedCategory.homologyFunctor C 0` gives the cohomology case of the triangle argument
in [Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory.Functor

-- Typeclass search does not unfold the composite functor in the product family.
local instance hasProductCompForMilnor {B E : Type*} [Category* B] [Category* E]
    (K : ℕᵒᵖ ⥤ B) (G : B ⥤ E)
    [h : HasProduct fun n : ℕ ↦ G.obj (K.obj (op n))] :
    HasProduct (fun n : ℕ ↦ (K ⋙ G).obj (op n)) := h

variable {D A : Type*} [Category* D] [Category* A] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (CategoryTheory.shiftFunctor D n).Additive]
  [Pretriangulated D] [Abelian A]
  (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj (op n)]
  (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
  {L : D} (i : L ⟶ ∏ᶜ (fun n : ℕ ↦ F.obj (op n)))
  (p : ∏ᶜ (fun n : ℕ ↦ F.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
  (hT : Triangle.mk i F.towerDifference p ∈ distTriang D) (q : ℤ)

local notation "cmp" F:arg H:arg k:arg =>
  piComparison (Functor.shift H k) (fun n : ℕ ↦ Functor.obj F (op n))

local notation "T" => Triangle.mk i F.towerDifference p

section Left

variable [HasProduct fun n : ℕ ↦ (H.shift (q - 1)).obj (F.obj (op n))]
  [IsIso (piComparison (H.shift (q - 1)) (fun n : ℕ ↦ F.obj (op n)))]

/-- The connecting map induces a map from lim¹, the cokernel of the product difference
in degree `q - 1`. -/
def milnorIn : (F ⋙ H.shift (q - 1)).towerLimOne ⟶ (H.shift q).obj L :=
  (cokernel.mapIso ((H.shift (q - 1)).map F.towerDifference) _
    (asIso (cmp F H (q - 1))) (asIso (cmp F H (q - 1)))
    (F.map_towerDifference_piComparison (H.shift (q - 1)))).inv ≫ Triangle.homologyι T H hT q

@[reassoc (attr := simp)]
lemma cokernel_π_milnorIn :
    cokernel.π (F ⋙ H.shift (q - 1)).towerDifference ≫ F.milnorIn H i p hT q =
      CategoryTheory.inv (cmp F H (q - 1)) ≫ H.homologySequenceδ T (q - 1) q (by omega) := by
  rw [milnorIn, cokernel.mapIso_inv, cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    asIso_inv]
  exact congrArg (fun f ↦ CategoryTheory.inv (cmp F H (q - 1)) ≫ f)
    (Triangle.cokernel_π_homologyι T H hT q)

end Left

variable [HasProduct fun n : ℕ ↦ (H.shift q).obj (F.obj (op n))]

/-- The first arrow of the triangle induces a map to the limit in degree `q`. -/
def milnorOut : (H.shift q).obj L ⟶ (F ⋙ H.shift q).towerLim :=
  Triangle.homologyπ T H hT q ≫ kernel.map ((H.shift q).map F.towerDifference) _
    (cmp F H q) (cmp F H q) (F.map_towerDifference_piComparison (H.shift q))

@[reassoc (attr := simp)]
lemma milnorOut_kernel_ι :
    F.milnorOut H i p hT q ≫ kernel.ι (F ⋙ H.shift q).towerDifference =
      (H.shift q).map i ≫ cmp F H q := by
  rw [milnorOut, Category.assoc, kernel.map, kernel.lift_ι]
  exact Triangle.homologyπ_kernel_ι_assoc T H hT q (cmp F H q)

variable [HasProduct fun n : ℕ ↦ (H.shift (q - 1)).obj (F.obj (op n))]
  [IsIso (piComparison (H.shift (q - 1)) (fun n : ℕ ↦ F.obj (op n)))]

/-- The Milnor complex from lim¹ in degree `q - 1` to the limit in degree `q`. -/
@[expose, simps]
def milnor : ShortComplex A :=
  ShortComplex.mk (F.milnorIn H i p hT q) (F.milnorOut H i p hT q) (by
    simp only [milnorIn, milnorOut, Category.assoc, Triangle.homologyι_π_assoc,
      zero_comp, comp_zero])

/-- When both product comparisons are invertible, the Milnor complex is short exact. -/
theorem milnor_shortExact [IsIso (cmp F H q)] : (F.milnor H i p hT q).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (Triangle.homologyShortExactSequence_shortExact T H hT q)
  let e₁ := cokernel.mapIso ((H.shift (q - 1)).map F.towerDifference)
    (F ⋙ H.shift (q - 1)).towerDifference
    (asIso (cmp F H (q - 1))) (asIso (cmp F H (q - 1)))
    (F.map_towerDifference_piComparison (H.shift (q - 1)))
  let e₃ := kernel.mapIso ((H.shift q).map F.towerDifference) (F ⋙ H.shift q).towerDifference
    (asIso (cmp F H q)) (asIso (cmp F H q)) (F.map_towerDifference_piComparison (H.shift q))
  refine ShortComplex.isoMk e₁ (Iso.refl ((H.shift q).obj L)) e₃ ?_ ?_
  · exact (e₁.hom_inv_id_assoc (Triangle.homologyι T H hT q)).trans
      (Category.comp_id _).symm
  · exact Category.id_comp (F.milnorOut H i p hT q)

end CategoryTheory.Functor
