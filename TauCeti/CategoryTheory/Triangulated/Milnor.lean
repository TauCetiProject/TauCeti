/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence
import TauCeti.CategoryTheory.Limits.IsLimit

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

The component of the projection to the limit at any stage `n` is the map induced by
`i` followed by the product projection to `Fₙ`
(`CategoryTheory.Functor.milnorπ_towerLimCone_π_app`).
If the comparison in degree `q - 1` is invertible and the comparison in degree `q` is monic,
this component at `N` is monic if lim¹ vanishes in degree `q - 1` and the transitions
from all `n ≥ N` to `N` are monic in degree `q`
(`CategoryTheory.Functor.mono_map_π_of_isZero_towerLimOne`). This is the argument at one
object of the site in [Stacks Project, Tag 0D6L](https://stacks.math.columbia.edu/tag/0D6L).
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

/-- For a distinguished product-difference triangle, the component at `n` of the Milnor
projection is the map induced by the first arrow followed by the projection to `Fₙ`. -/
-- This is a rewrite rule. Simplification already expands the cone leg and the mapped composite.
@[reassoc]
lemma milnorπ_towerLimCone_π_app (n : ℕ) :
    F.milnorπ H i p hT q ≫ (F ⋙ H.shift q).towerLimCone.π.app (op n) =
      (H.shift q).map (i ≫ Pi.π _ n) := by
  -- The cone point depends on towerLimCone, so apply the leg formula through the abbreviation.
  calc
    _ = F.milnorπ H i p hT q ≫ kernel.ι (F ⋙ H.shift q).towerDifference ≫
        Pi.π (fun k : ℕ ↦ (H.shift q).obj (F.obj (op k))) n :=
      congrArg (F.milnorπ H i p hT q ≫ ·)
        (coneOfTowerDifference_π_app (F := F ⋙ H.shift q)
          (kernel.ι (F ⋙ H.shift q).towerDifference) (kernel.condition _) (op n))
    _ = _ := by rw [milnorπ_kernel_ι_assoc, piComparison_comp_π, Functor.map_comp]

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

include hT in
/-- For a distinguished product-difference triangle with an invertible comparison in
degree `q - 1` and a monic comparison in degree `q`, the map to stage `N` in degree `q` is monic
if lim¹ vanishes in degree `q - 1` and all transitions to `N` from `n ≥ N` are monic in degree `q`.
-/
theorem mono_map_π_of_isZero_towerLimOne [Mono (cmp F H q)] (N : ℕ)
    (hz : IsZero (F ⋙ H.shift (q - 1)).towerLimOne)
    (hm : ∀ n : ℕ, ∀ h : N ≤ n, Mono ((F ⋙ H.shift q).map (homOfLE h).op)) :
    Mono ((H.shift q).map (i ≫ Pi.π _ N)) := by
  have : IsIso (Triangle.homologyπ T H hT q) :=
    (Triangle.homologyShortExactSequence_shortExact T H hT q).isIso_g_iff.mpr
      (hz.of_iso (F.towerLimOneComparisonIso (H.shift (q - 1))))
  have : Mono ((H.shift q).map i) := by
    have e : Triangle.homologyπ T H hT q ≫ kernel.ι ((H.shift q).map F.towerDifference) =
        (H.shift q).map i := Triangle.homologyπ_kernel_ι T H hT q
    rw [← e]
    infer_instance
  have : Mono (F.milnorπ H i p hT q) :=
    mono_of_mono_fac (F.milnorπ_kernel_ι H i p hT q)
  have := (F ⋙ H.shift q).isLimitTowerLimCone.mono_π_app_of_exists_mono_map (op N)
    (fun j ↦ ⟨op (max N j.unop), (homOfLE (le_max_left N j.unop)).op,
      (homOfLE (le_max_right N j.unop)).op, hm _ (le_max_left N j.unop)⟩)
  rw [← F.milnorπ_towerLimCone_π_app H i p hT q N]
  infer_instance

end CategoryTheory.Functor
