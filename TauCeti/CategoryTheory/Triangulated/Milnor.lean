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

Let `F` be a tower and let `L` be the first object of a distinguished triangle whose second
arrow is the product difference of `F`. Write `H^q` for `H.shift q` for a homological functor `H`.
When the product comparisons in degrees `q - 1` and `q` are isomorphisms,
`CategoryTheory.Functor.milnorShortExactSequence_shortExact` gives the short exact sequence
`0 ⟶ lim¹ H^(q-1)(Fₙ) ⟶ H^q(L) ⟶ lim H^q(Fₙ) ⟶ 0`.
Here lim¹ is the cokernel of the product difference in degree `q - 1`.
Taking `H := DerivedCategory.homologyFunctor C 0` gives the cohomology case of the triangle argument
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

/-- The connecting map induces a map from lim¹, the cokernel of the product difference
in degree `q - 1`. -/
def milnorι : (F ⋙ H.shift (q - 1)).towerLimOne ⟶ (H.shift q).obj L :=
  (F.towerLimOneComparisonIso (H.shift (q - 1))).inv ≫ Triangle.homologyι T H hT q

/-- On the product in degree `q - 1`, the inclusion is the connecting map after the inverse
product comparison. -/
@[reassoc (attr := simp)]
lemma cokernel_π_milnorι :
    cokernel.π (F ⋙ H.shift (q - 1)).towerDifference ≫ F.milnorι H i p hT q =
      CategoryTheory.inv (cmp F H (q - 1)) ≫ H.homologySequenceδ T (q - 1) q (by omega) := by
  simpa [milnorι] using Triangle.cokernel_π_homologyι T H hT q

/-- The inclusion is monic under the product comparison hypothesis in degree `q - 1`. -/
instance mono_milnorι : Mono (F.milnorι H i p hT q) := by
  unfold milnorι
  infer_instance

end Left

variable [HasProduct fun n : ℕ ↦ (H.shift q).obj (F.obj (op n))]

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

private lemma milnorπ_eq [IsIso (cmp F H q)] :
    F.milnorπ H i p hT q =
      Triangle.homologyπ T H hT q ≫ (F.towerLimComparisonIso (H.shift q)).hom := by
  apply (cancel_mono (kernel.ι (F ⋙ H.shift q).towerDifference)).1
  rw [milnorπ_kernel_ι, Category.assoc, towerLimComparisonIso_hom_kernel_ι]
  exact (Triangle.homologyπ_kernel_ι_assoc T H hT q (cmp F H q)).symm

/-- The projection is epic when the product comparison in degree `q` is invertible. -/
instance epi_milnorπ [IsIso (cmp F H q)] : Epi (F.milnorπ H i p hT q) := by
  rw [milnorπ_eq]
  infer_instance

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
@[expose, simps, implicit_reducible]
def milnorShortExactSequence : ShortComplex A :=
  ShortComplex.mk (F.milnorι H i p hT q) (F.milnorπ H i p hT q)
    (F.milnorι_milnorπ H i p hT q)

/-- When both product comparisons are invertible, the Milnor complex is short exact. -/
theorem milnorShortExactSequence_shortExact [IsIso (cmp F H q)] :
    (F.milnorShortExactSequence H i p hT q).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (Triangle.homologyShortExactSequence_shortExact T H hT q)
  -- The objects `X₁`, `X₂` and `X₃` of `milnorShortExactSequence` reduce to the mapped
  -- tower's lim¹ in degree `q - 1`, `(H.shift q).obj L` and the mapped tower's limit in degree `q`.
  -- This identifies the sources and targets of the two squares with those of the comparison maps.
  refine ShortComplex.isoMk (F.towerLimOneComparisonIso (H.shift (q - 1)))
    (Iso.refl ((H.shift q).obj L)) (F.towerLimComparisonIso (H.shift q)) ?_ ?_
  · simp only [Triangle.homologyShortExactSequence_f, milnorShortExactSequence_f, Iso.refl_hom,
      milnorι, Iso.hom_inv_id_assoc]
    -- The middle object reduces to `(H.shift q).obj L` on both sides.
    exact (Category.comp_id _).symm
  · simp only [Triangle.homologyShortExactSequence_g, milnorShortExactSequence_g, Iso.refl_hom,
      milnorπ_eq]
    -- The same middle object is the source of the projection.
    exact Category.id_comp _

end CategoryTheory.Functor
