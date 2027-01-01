/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.CategoryTheory.ObjectProperty.Coyoneda
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.CategoryTheory.Triangulated.Karoubi.Coproducts

/-!
# Compact objects in triangles

Let `T` be a pretriangulated category with morphisms in `Type v` and let `ι : S ⥤ T` be a functor
from any category. The objects `L` of `T` such that, for every integer `n`, the functor
`ι ⋙ preadditiveCoyoneda.obj (op (L⟦n⟧))` preserves coproducts indexed by `Type v` form a
triangulated subcategory `TauCeti.compactAlong ι` that is closed under isomorphisms and direct
summands. Neither `S` nor `ι` needs an additive structure, and `T` needs no coproducts: the proof
compares the long exact sequences of Hom groups of a distinguished triangle by the five lemma,
summand by summand.

For the identity functor these are the objects compact for coproducts
(`TauCeti.compactAlong_id_iff`), so compact objects satisfy two out of three in distinguished
triangles. For the inclusion `ι` of a full subcategory that has coproducts, the condition
concerns the coproducts of the subcategory, whether or not the inclusion preserves them; for a
full subcategory stable under shifts, an object of the subcategory lies in `compactAlong ι` if and
only if it is compact for coproducts there (`CategoryTheory.ObjectProperty.compactAlong_ι_iff`).

## Main definitions

* `TauCeti.compactAlong ι`: the objects `L` whose shifted Hom functors, restricted along `ι`,
  preserve coproducts.

## Main results

* `TauCeti.compactAlong_id_iff` and `TauCeti.compactAlong_id`: for the identity functor these are
  the compact objects.
* `TauCeti.IsCompactForCoproducts.compactAlong_of_preservesColimitsOfShape`: if `ι` preserves
  coproducts, then compact objects lie in `TauCeti.compactAlong ι`.
* `CategoryTheory.ObjectProperty.compactAlong_ι_iff`: for the inclusion of a full subcategory
  stable under shifts, these are the objects compact for coproducts in the subcategory.
* `TauCeti.compactAlong.instIsTriangulated` and
  `TauCeti.compactAlong.instIsStableUnderRetracts`: they form a triangulated subcategory closed
  under direct summands; `TauCeti.compactAlong.of_distTriang₁`,
  `TauCeti.compactAlong.of_distTriang₂` and `TauCeti.compactAlong.of_distTriang₃` state the
  closure under the vertices of distinguished triangles.
* `TauCeti.IsCompactForCoproducts.of_distTriang₁`, `TauCeti.IsCompactForCoproducts.of_distTriang₂`,
  `TauCeti.IsCompactForCoproducts.of_distTriang₃`: compactness satisfies two out of three in
  distinguished triangles. So the compact objects form a triangulated subcategory
  (`TauCeti.IsCompactForCoproducts.instIsTriangulated`).
* `TauCeti.IsCompactForCoproducts.isIdempotentComplete_fullSubcategory`: in a category with
  countable coproducts, idempotents split in the category of compact objects.
* `TauCeti.sigmaComparisonAddHom_surjective_obj₂`: for a family of distinguished triangles, if
  every morphism from `G` into the coproduct of the first, respectively third, vertices is a finite
  sum of morphisms through the summands, then the same holds for the second vertices.
* `CategoryTheory.ObjectProperty.triangEnvelope_le_isCompactForCoproducts`: the triangulated
  envelope of a class of compact objects consists of compact objects.

## References

* [Stacks Project, Tag 09QH](https://stacks.math.columbia.edu/tag/09QH) (Lemma 13.37.2).
* The statements on two out of three for compact objects follow
  [the compactness development by chrisflav](https://github.com/TauCetiProject/TauCeti/pull/43034).
-/

public section

open CategoryTheory Limits Opposite Pretriangulated ZeroObject

universe v v' u u'

namespace TauCeti

section Preadditive

variable {S : Type u'} [Category.{v'} S] {T : Type u} [Category.{v} T] [Preadditive T]
  (ι : S ⥤ T)

/-- Coproduct preservation by a Hom functor restricted along `ι` depends only on the
isomorphism class of the source. -/
private lemma preservesColimitsOfShape_of_iso {L L' : T} (e : L ≅ L') (J : Type v)
    [PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op L))] :
    PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op L')) :=
  preservesColimitsOfShape_of_natIso
    (Functor.isoWhiskerLeft ι (preadditiveCoyoneda.mapIso e.op)).symm

/-- The Hom functor from a zero object, restricted along `ι`, preserves all coproducts. -/
private lemma preservesColimitsOfShape_of_isZero {L : T} (hL : IsZero L) (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op L)) := by
  classical
  refine preservesColimitsOfShape_discrete_of_hasCoproduct _ fun X _ ↦ ?_
  rw [AddCommGrpCat.preservesColimit_discreteFunctor_iff_bijective]
  -- The summand `(ι ⋙ preadditiveCoyoneda.obj (op L)).obj (X j)` is by definition the Hom group
  -- `L ⟶ ι.obj (X j)`, so `a j` is a morphism out of the zero object `L`.
  exact ⟨fun a b _ ↦ DirectSum.ext fun j ↦ hL.eq_of_src (a j) (b j),
    fun y ↦ ⟨0, hL.eq_of_src _ y⟩⟩

variable [HasShift T ℤ]

/-- The objects `L` such that for every integer `n` the additive Hom functor from `L⟦n⟧`,
restricted along `ι`, preserves coproducts indexed by `Type v`. For the identity functor these
are the objects compact for coproducts. -/
def compactAlong : ObjectProperty T := fun L ↦
  ∀ (n : ℤ) (J : Type v),
    PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op (L⟦n⟧)))

/-- The defining condition of `TauCeti.compactAlong`. -/
lemma compactAlong_iff (L : T) :
    compactAlong ι L ↔ ∀ (n : ℤ) (J : Type v),
      PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op (L⟦n⟧))) :=
  Iff.rfl

namespace compactAlong

variable {ι}

/-- `TauCeti.compactAlong ι` is closed under isomorphisms. -/
lemma of_iso {L L' : T} (hL : compactAlong ι L) (e : L ≅ L') : compactAlong ι L' := fun n J ↦
  have := hL n J
  preservesColimitsOfShape_of_iso ι ((shiftFunctor T n).mapIso e) J

/-- `TauCeti.compactAlong ι` is stable under shifts. -/
lemma shift {L : T} (hL : compactAlong ι L) (a : ℤ) : compactAlong ι (L⟦a⟧) := fun n J ↦
  have := hL (a + n) J
  preservesColimitsOfShape_of_iso ι ((shiftFunctorAdd' T a n (a + n) rfl).app L) J

/-- The additive Hom functor of an object of `TauCeti.compactAlong ι`, restricted along `ι`,
preserves coproducts. -/
lemma preservesColimitsOfShape {L : T} (hL : compactAlong ι L) (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op L)) :=
  have := hL 0 J
  preservesColimitsOfShape_of_iso ι ((shiftFunctorZero T ℤ).app L) J

/-- `TauCeti.compactAlong ι` is closed under direct summands. -/
lemma of_retract {L L' : T} (h : Retract L L') (hL' : compactAlong ι L') :
    compactAlong ι L := fun n J ↦
  -- Composing `preadditiveCoyoneda` with whiskering along `ι` sends `op L` to
  -- `ι ⋙ preadditiveCoyoneda.obj (op L)` by unfolding `Functor.comp` and `whiskeringLeft`, so
  -- the retract of Hom functors is one in the functor category on which `hL' n J` is stated.
  ObjectProperty.prop_of_retract (P := ObjectProperty.preservesColimitsOfShape (Discrete J))
    ((h.map (shiftFunctor T n)).op.map
      (preadditiveCoyoneda ⋙ (Functor.whiskeringLeft S T AddCommGrpCat.{v}).obj ι))
    ((compactAlong_iff ι L').1 hL' n J)

/-- Zero objects lie in `TauCeti.compactAlong ι`. -/
lemma of_isZero [∀ n : ℤ, (shiftFunctor T n).PreservesZeroMorphisms] {L : T} (hL : IsZero L) :
    compactAlong ι L := fun n J ↦
  preservesColimitsOfShape_of_isZero ι ((shiftFunctor T n).map_isZero hL) J

/-- The zero object lies in `TauCeti.compactAlong ι`. -/
lemma zero [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).PreservesZeroMorphisms] :
    compactAlong ι (0 : T) :=
  of_isZero (isZero_zero T)

instance instIsClosedUnderIsomorphisms : (compactAlong ι).IsClosedUnderIsomorphisms where
  of_iso e hL := hL.of_iso e

instance instIsStableUnderShift : (compactAlong ι).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun _ hL ↦ hL.shift a⟩

instance instIsStableUnderRetracts : (compactAlong ι).IsStableUnderRetracts where
  of_retract h hL' := of_retract h hL'

end compactAlong

/-- For the identity functor, `compactAlong` consists of the objects compact for coproducts. -/
@[simp]
lemma compactAlong_id_iff (L : T) :
    compactAlong (𝟭 T) L ↔ IsCompactForCoproducts L := by
  rw [isCompactForCoproducts_iff_preservesColimitsOfShape]
  refine ⟨fun h J ↦ ?_, fun h n J ↦ ?_⟩
  · have := h 0 J
    exact preservesColimitsOfShape_of_natIso
      (Functor.leftUnitor _ ≪≫ preadditiveCoyoneda.mapIso ((shiftFunctorZero T ℤ).app L).symm.op)
  · have := (isCompactForCoproducts_iff_preservesColimitsOfShape _).1
      (((isCompactForCoproducts_iff_preservesColimitsOfShape L).2 h).shift n) J
    exact preservesColimitsOfShape_of_natIso (Functor.leftUnitor _).symm

variable (T) in
/-- For the identity functor, `compactAlong` is the class of the objects compact for coproducts. -/
lemma compactAlong_id : compactAlong (𝟭 T) = IsCompactForCoproducts :=
  funext fun L ↦ propext (compactAlong_id_iff L)

variable {ι} in
/-- If `ι` preserves coproducts, then each object compact for coproducts lies in
`TauCeti.compactAlong ι`. -/
lemma IsCompactForCoproducts.compactAlong_of_preservesColimitsOfShape
    [∀ J : Type v, PreservesColimitsOfShape (Discrete J) ι]
    {L : T} (hL : IsCompactForCoproducts L) : compactAlong ι L := fun n J ↦
  have := (isCompactForCoproducts_iff_preservesColimitsOfShape _).1 (hL.shift n) J
  inferInstance

/-- For the inclusion of a full subcategory stable under shifts, an object of the subcategory lies
in `TauCeti.compactAlong` exactly when it is compact for the coproducts of the subcategory. -/
@[simp]
lemma _root_.CategoryTheory.ObjectProperty.compactAlong_ι_iff
    (P : ObjectProperty T) [P.IsStableUnderShift ℤ]
    (X : P.FullSubcategory) :
    compactAlong P.ι X.obj ↔ IsCompactForCoproducts X := by
  refine ⟨fun h ↦ (isCompactForCoproducts_iff_preservesColimitsOfShape X).2 fun J ↦ ?_,
    fun h n J ↦ ?_⟩
  · have := h.preservesColimitsOfShape J
    exact preservesColimitsOfShape_of_natIso (P.ιCompPreadditiveCoyonedaObjIso X)
  · have := (isCompactForCoproducts_iff_preservesColimitsOfShape _).1 (h.shift n) J
    -- The shift of `X` in the subcategory has underlying object `X.obj⟦n⟧`, up to isomorphism.
    let e : X.obj⟦n⟧ ≅ (X⟦n⟧).obj := ((P.ι.commShiftIso n).app X).symm
    exact preservesColimitsOfShape_of_natIso
      ((P.ιCompPreadditiveCoyonedaObjIso (X⟦n⟧)).symm ≪≫
        Functor.isoWhiskerLeft P.ι (preadditiveCoyoneda.mapIso e.op))

end Preadditive

variable {S : Type u'} [Category.{v'} S] {T : Type u} [Category.{v} T] [Preadditive T]
  [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : S ⥤ T}

namespace compactAlong

/-- The five lemma on the long exact sequence
`Hom(L₂⟦1⟧, -) ⟶ Hom(L₁⟦1⟧, -) ⟶ Hom(L₃, -) ⟶ Hom(L₂, -) ⟶ Hom(L₁, -)` of a distinguished
triangle `L₁ ⟶ L₂ ⟶ L₃ ⟶ L₁⟦1⟧`, restricted along `ι`. -/
private lemma preservesColimitsOfShape_obj₃ {t : Triangle T} (ht : t ∈ distTriang T)
    (J : Type v)
    (h₂' : PreservesColimitsOfShape (Discrete J)
      (ι ⋙ preadditiveCoyoneda.obj (op (t.obj₂⟦(1 : ℤ)⟧))))
    (h₁' : PreservesColimitsOfShape (Discrete J)
      (ι ⋙ preadditiveCoyoneda.obj (op (t.obj₁⟦(1 : ℤ)⟧))))
    (h₂ : PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op t.obj₂)))
    (h₁ : PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op t.obj₁))) :
    PreservesColimitsOfShape (Discrete J) (ι ⋙ preadditiveCoyoneda.obj (op t.obj₃)) := by
  have ht₁ := rot_of_distTriang _ ht
  have ht₂ := rot_of_distTriang _ ht₁
  -- Precomposition with `u : A ⟶ B`, as a natural transformation of restricted Hom functors.
  let φ {A B : T} (u : A ⟶ B) :
      ι ⋙ preadditiveCoyoneda.obj (op B) ⟶ ι ⋙ preadditiveCoyoneda.obj (op A) :=
    Functor.whiskerLeft ι (preadditiveCoyoneda.map u.op)
  have hex {s : Triangle T} (hs : s ∈ distTriang T) (Y : S) :
      Function.Exact ((φ s.mor₂).app Y).hom ((φ s.mor₁).app Y).hom :=
    Triangle.exact_leftComp hs (ι.obj Y)
  exact preservesColimitsOfShape_discrete_of_hasCoproduct _ fun X _ ↦
    AddCommGrpCat.preservesColimit_discreteFunctor_of_exact X
      (φ (-t.mor₁⟦(1 : ℤ)⟧')) (φ t.mor₃) (φ t.mor₂) (φ t.mor₁) (hex ht₂) (hex ht₁) (hex ht)

/-- If the first two vertices of a distinguished triangle lie in `compactAlong ι`, so does the
third. -/
lemma of_distTriang₃ {t : Triangle T} (ht : t ∈ distTriang T) (h₁ : compactAlong ι t.obj₁)
    (h₂ : compactAlong ι t.obj₂) : compactAlong ι t.obj₃ := fun n J ↦ by
  -- Shift the triangle by `n`; its vertices are the `n`-th shifts of those of `t`.
  have ht' := Triangle.shift_distinguished t ht n
  exact preservesColimitsOfShape_obj₃ ht' J ((h₂.shift n) 1 J) ((h₁.shift n) 1 J) (h₂ n J)
    (h₁ n J)

/-- If the first and third vertices of a distinguished triangle lie in `compactAlong ι`, so does
the second. -/
lemma of_distTriang₂ {t : Triangle T} (ht : t ∈ distTriang T) (h₁ : compactAlong ι t.obj₁)
    (h₃ : compactAlong ι t.obj₃) : compactAlong ι t.obj₂ :=
  of_distTriang₃ (inv_rot_of_distTriang _ ht) (h₃.shift (-1)) h₁

/-- If the last two vertices of a distinguished triangle lie in `compactAlong ι`, so does the
first. -/
lemma of_distTriang₁ {t : Triangle T} (ht : t ∈ distTriang T) (h₂ : compactAlong ι t.obj₂)
    (h₃ : compactAlong ι t.obj₃) : compactAlong ι t.obj₁ :=
  ((of_distTriang₃ (rot_of_distTriang _ ht) h₂ h₃).shift (-1)).of_iso
    ((shiftFunctorCompIsoId T (1 : ℤ) (-1) (add_neg_cancel 1)).app t.obj₁)

instance instIsTriangulated : (compactAlong ι).IsTriangulated where
  exists_zero := ⟨0, isZero_zero T, zero⟩
  toIsTriangulatedClosed₂ := .mk' fun _ ht h₁ h₃ ↦ of_distTriang₂ ht h₁ h₃

end compactAlong

/-- Let `T j` be distinguished triangles whose families of vertices have coproducts. If the
comparison maps `⨁ j, (G ⟶ (T j).objᵢ) →+ (G ⟶ ∐ fun j ↦ (T j).objᵢ)` are surjective for the
first and third vertices, then so is the one for the second vertices. -/
theorem sigmaComparisonAddHom_surjective_obj₂ (G : T) {J : Type*} (Δ : J → Triangle T)
    (hΔ : ∀ j, Δ j ∈ distTriang T) [HasCoproduct fun j ↦ (Δ j).obj₁]
    [HasCoproduct fun j ↦ (Δ j).obj₂] [HasCoproduct fun j ↦ (Δ j).obj₃]
    (h₁ : Function.Surjective (sigmaComparisonAddHom G fun j ↦ (Δ j).obj₁))
    (h₃ : Function.Surjective (sigmaComparisonAddHom G fun j ↦ (Δ j).obj₃)) :
    Function.Surjective (sigmaComparisonAddHom G fun j ↦ (Δ j).obj₂) := by
  classical
  intro f
  obtain ⟨c, hc⟩ := h₃ (f ≫ Limits.Sigma.map fun j ↦ (Δ j).mor₂)
  have hπ (j : J) : Sigma.π (fun j ↦ (Δ j).obj₂) j ≫ (Δ j).mor₂ =
      Limits.Sigma.map (fun j ↦ (Δ j).mor₂) ≫ Sigma.π (fun j ↦ (Δ j).obj₃) j := by
    refine Sigma.hom_ext _ _ fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [Sigma.ι_π_of_ne_assoc _ hk, Sigma.ι_π_of_ne _ hk]
  -- The components of `f` in the support of `c` account for the image of `f` in the third vertices.
  let d := ∑ j ∈ c.support, DirectSum.of (fun j ↦ G ⟶ (Δ j).obj₂) j
    (f ≫ Sigma.π (fun j ↦ (Δ j).obj₂) j)
  have hd : (f - sigmaComparisonAddHom G _ d) ≫ Limits.Sigma.map (fun j ↦ (Δ j).mor₂) = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero, ← hc]
    conv_lhs => rw [← DirectSum.sum_support_of c]
    simp only [d, map_sum, sigmaComparisonAddHom_of, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : c j = (f ≫ Sigma.π (fun j ↦ (Δ j).obj₂) j) ≫ (Δ j).mor₂ := by
      rw [← sigmaComparisonAddHom_comp_π G _ c j, hc, Category.assoc, Category.assoc, hπ]
    rw [hcj]
    simp only [Category.assoc, Sigma.ι_map]
  -- The remainder comes from the first vertices.
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (coproductTriangle_distinguished hΔ) _ hd
  obtain ⟨b, rfl⟩ := h₁ a
  refine ⟨DirectSum.map (fun j ↦ Preadditive.rightComp G (Δ j).mor₁) b + d, ?_⟩
  rw [map_add, sigmaComparisonAddHom_postcomp, ← eq_sub_iff_add_eq, ha, coproductTriangle_mor₁]

namespace IsCompactForCoproducts

variable {t : Triangle T}

/-- If the first two vertices of a distinguished triangle are compact, so is the third. -/
theorem of_distTriang₃ (ht : t ∈ distTriang T) (h₁ : IsCompactForCoproducts t.obj₁)
    (h₂ : IsCompactForCoproducts t.obj₂) : IsCompactForCoproducts t.obj₃ := by
  rw [← compactAlong_id_iff] at *
  exact compactAlong.of_distTriang₃ ht h₁ h₂

/-- If the first and third vertices of a distinguished triangle are compact, so is the second. -/
theorem of_distTriang₂ (ht : t ∈ distTriang T) (h₁ : IsCompactForCoproducts t.obj₁)
    (h₃ : IsCompactForCoproducts t.obj₃) : IsCompactForCoproducts t.obj₂ := by
  rw [← compactAlong_id_iff] at *
  exact compactAlong.of_distTriang₂ ht h₁ h₃

/-- If the last two vertices of a distinguished triangle are compact, so is the first. -/
theorem of_distTriang₁ (ht : t ∈ distTriang T) (h₂ : IsCompactForCoproducts t.obj₂)
    (h₃ : IsCompactForCoproducts t.obj₃) : IsCompactForCoproducts t.obj₁ := by
  rw [← compactAlong_id_iff] at *
  exact compactAlong.of_distTriang₁ ht h₂ h₃

/-- The compact objects of a pretriangulated category form a triangulated subcategory. -/
instance instIsTriangulated : ObjectProperty.IsTriangulated (IsCompactForCoproducts (C := T)) :=
  compactAlong_id T ▸ inferInstance

/-- Idempotents split in the category of compact objects of a pretriangulated category with
countable coproducts. -/
instance isIdempotentComplete_fullSubcategory [HasCoproductsOfShape ℕ T] :
    IsIdempotentComplete
      (ObjectProperty.FullSubcategory (IsCompactForCoproducts (C := T))) :=
  have := isIdempotentComplete_of_hasCoproductsOfShape_nat T
  inferInstance

end IsCompactForCoproducts

/-- The triangulated envelope of a class of compact objects consists of compact objects. -/
theorem _root_.CategoryTheory.ObjectProperty.triangEnvelope_le_isCompactForCoproducts
    {P : ObjectProperty T} (hP : P ≤ IsCompactForCoproducts) :
    P.triangEnvelope ≤ IsCompactForCoproducts :=
  P.triangEnvelope_le_iff.2 hP

end TauCeti
