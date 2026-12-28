/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-!
# The Milnor sequence for a homological functor

For a distinguished triangle whose second arrow is the product difference of a tower,
`CategoryTheory.Functor.milnorShortExactSequence_shortExact` identifies the two ends of the
triangle sequence when the product comparisons in degrees `q - 1` and `q` are isomorphisms. Taking
`H := DerivedCategory.homologyFunctor C 0` gives the cohomology case of the triangle argument
in [Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated

namespace CategoryTheory.Functor

attribute [local instance] Limits.hasProduct_comp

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

/-- The product comparison in degree `q - 1` identifies the cokernel of the mapped difference
with lim¹ of the mapped tower. -/
private def towerLimOneComparisonIso :
    cokernel ((H.shift (q - 1)).map F.towerDifference) ≅
      (F ⋙ H.shift (q - 1)).towerLimOne :=
  cokernel.mapIso ((H.shift (q - 1)).map F.towerDifference)
    (F ⋙ H.shift (q - 1)).towerDifference
    (asIso (cmp F H (q - 1))) (asIso (cmp F H (q - 1)))
    (map_towerDifference_comp_piComparison (H.shift (q - 1)) F)

/-- The connecting map induces a map from lim¹, the cokernel of the product difference
in degree `q - 1`. -/
def milnorι : (F ⋙ H.shift (q - 1)).towerLimOne ⟶ (H.shift q).obj L :=
  (F.towerLimOneComparisonIso H q).inv ≫ Triangle.homologyι T H hT q

/-- On the product in degree `q - 1`, the inclusion is the connecting map after the inverse
product comparison. -/
@[reassoc (attr := simp)]
lemma cokernel_π_milnorι :
    cokernel.π (F ⋙ H.shift (q - 1)).towerDifference ≫ F.milnorι H i p hT q =
      CategoryTheory.inv (cmp F H (q - 1)) ≫ H.homologySequenceδ T (q - 1) q (by omega) := by
  simpa [milnorι, towerLimOneComparisonIso] using Triangle.cokernel_π_homologyι T H hT q

end Left

variable [HasProduct fun n : ℕ ↦ (H.shift q).obj (F.obj (op n))]

/-- The product comparison in degree `q` identifies the kernel of the mapped difference
with the limit of the mapped tower. -/
private def towerLimComparisonIso [IsIso (cmp F H q)] :
    Limits.kernel ((H.shift q).map F.towerDifference) ≅ (F ⋙ H.shift q).towerLim :=
  kernel.mapIso ((H.shift q).map F.towerDifference) (F ⋙ H.shift q).towerDifference
    (asIso (cmp F H q)) (asIso (cmp F H q)) (map_towerDifference_comp_piComparison (H.shift q) F)

/-- The first arrow of the triangle induces a map to the limit in degree `q`. -/
def milnorπ : (H.shift q).obj L ⟶ (F ⋙ H.shift q).towerLim :=
  Triangle.homologyπ T H hT q ≫ kernel.map ((H.shift q).map F.towerDifference) _
    (cmp F H q) (cmp F H q) (map_towerDifference_comp_piComparison (H.shift q) F)

/-- The projection followed by the kernel inclusion is the image of the first triangle arrow
followed by the product comparison. -/
@[reassoc (attr := simp)]
lemma milnorπ_kernel_ι :
    F.milnorπ H i p hT q ≫ kernel.ι (F ⋙ H.shift q).towerDifference =
      (H.shift q).map i ≫ cmp F H q := by
  simpa [milnorπ] using Triangle.homologyπ_kernel_ι_assoc T H hT q (cmp F H q)

variable [HasProduct fun n : ℕ ↦ (H.shift (q - 1)).obj (F.obj (op n))]
  [IsIso (piComparison (H.shift (q - 1)) (fun n : ℕ ↦ F.obj (op n)))]

/-- The two arrows of the Milnor complex compose to zero. -/
@[reassoc (attr := simp)]
lemma milnorι_milnorπ :
    F.milnorι H i p hT q ≫ F.milnorπ H i p hT q = 0 := by
  simp only [milnorι, milnorπ, Category.assoc, Triangle.homologyι_π_assoc,
    zero_comp, comp_zero]

/-- The Milnor complex from lim¹ in degree `q - 1` to the limit in degree `q`. -/
-- Expose the projections for the same `simps` interface as `Triangle.homologyShortExactSequence`.
@[expose, simps]
def milnorShortExactSequence : ShortComplex A :=
  ShortComplex.mk (F.milnorι H i p hT q) (F.milnorπ H i p hT q)
    (F.milnorι_milnorπ H i p hT q)

/-- When both product comparisons are invertible, the Milnor complex is short exact. -/
theorem milnorShortExactSequence_shortExact [IsIso (cmp F H q)] :
    (F.milnorShortExactSequence H i p hT q).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (Triangle.homologyShortExactSequence_shortExact T H hT q)
  refine ShortComplex.isoMk (F.towerLimOneComparisonIso H q)
    (Iso.refl ((H.shift q).obj L)) (F.towerLimComparisonIso H q) ?_ ?_
  · simp only [Triangle.homologyShortExactSequence_f, milnorShortExactSequence_f, Iso.refl_hom,
      milnorι]
    exact ((F.towerLimOneComparisonIso H q).hom_inv_id_assoc (Triangle.homologyι T H hT q)).trans
      (Category.comp_id _).symm
  · simp only [Triangle.homologyShortExactSequence_g, milnorShortExactSequence_g, Iso.refl_hom,
      towerLimComparisonIso, kernel.mapIso_hom, asIso_hom]
    exact Category.id_comp (F.milnorπ H i p hT q)

end CategoryTheory.Functor
