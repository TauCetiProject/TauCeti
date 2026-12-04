/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers

/-!
# Comparison lemma for sheaves of small sets

Let `G : C ⥤ D` be a continuous functor that is cover-dense for a topology `K` on `D`. Mathlib's
comparison lemma `CategoryTheory.Functor.IsDenseSubsite.sheafEquiv` makes restriction along `G`
an equivalence of sheaf categories, provided the value category has limits indexed by the
categories of structured arrows `StructuredArrow X G.op`. For large sites, such as schemes over a
base, these index categories are large, so the comparison lemma applies to sheaves with values in
`Type (max w w')` but not to sheaves with values in the smaller universe `Type w`.

If `K` has cofinal `w`-small covers, restriction along `G` of sheaves with values in `Type w` is an
equivalence as soon as it is one for sheaves with values in `Type (max w w')`: a sheaf with values
in `Type (max w w')` whose restriction has `w`-small sections has `w`-small sections itself, since
every section is determined by its restrictions to a `w`-small family of objects in the image of
`G`, and so comes from a sheaf with values in `Type w`.

## Main declarations

* `CategoryTheory.Functor.IsCoverDense.small_obj`: a sheaf of types on `D` has `w`-small sections
  if its sections over the objects in the image of `G` are `w`-small.
* `CategoryTheory.Functor.isEquivalence_sheafPushforwardContinuous_of_hasCofinalSmallCovers`:
  restriction along `G` is an equivalence for sheaves with values in `Type w` if it is one for
  sheaves with values in `Type (max w w')`.
-/

public section

universe w w' v₁ v₂ u₁ u₂

open CategoryTheory Opposite

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- If `K` has cofinal `w`-small covers and `G` is cover-dense, a sheaf of types on `D` has
`w`-small sections as soon as its sections over the objects `G.obj Y` are `w`-small: a section over
`X` is determined by its restrictions along a `w`-small covering family of morphisms
`G.obj Y ⟶ X`. -/
theorem IsCoverDense.small_obj [K.HasCofinalSmallCovers.{w}] [G.IsCoverDense K]
    (F : Sheaf K (Type w')) (hF : ∀ Y : C, Small.{w} (F.obj.obj (op (G.obj Y))))
    (X : Dᵒᵖ) : Small.{w} (F.obj.obj X) := by
  obtain ⟨ι, Y, f, h⟩ := GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{w}
    (J := K) X.unop
  -- The members of the cofinal family that factor through the image of `G` cover `X`.
  let ι' := { i // Sieve.coverByImage G X.unop (f i) }
  let s (i : ι') : Presieve.CoverByImageStructure G (f i) := i.property.some
  refine small_of_injective (f := fun (x : F.obj.obj X) (i : ι') ↦ F.obj.map (s i).map.op x)
    fun x y hxy ↦ ?_
  refine ((isSheaf_iff_isSheaf_of_type K F.obj).1 F.property _
    (h _ (G.is_cover_of_isCoverDense K X.unop))).isSeparatedFor.ext ?_
  rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
  have hi : F.obj.map (s i).map.op x = F.obj.map (s i).map.op y := congrFun hxy i
  rw [← (s i).fac]
  simp only [op_comp, Functor.map_comp_apply, hi]

/-- **Comparison lemma for sheaves of small sets.** If `K` has cofinal `w`-small covers, `G` is
continuous and cover-dense, and restriction along `G` is an equivalence for sheaves with values in
`Type (max w w')`, then it is an equivalence for sheaves with values in `Type w`. -/
theorem isEquivalence_sheafPushforwardContinuous_of_hasCofinalSmallCovers
    [G.IsContinuous J K] [G.IsCoverDense K] [K.HasCofinalSmallCovers.{w}]
    [(G.sheafPushforwardContinuous (Type (max w w')) J K).IsEquivalence] :
    (G.sheafPushforwardContinuous (Type w) J K).IsEquivalence := by
  let P' := G.sheafPushforwardContinuous (Type (max w w')) J K
  -- Restriction commutes with the universe lift.
  let e : G.sheafPushforwardContinuous (Type w) J K ⋙ sheafCompose J uliftFunctor.{w', w} ≅
      sheafCompose K uliftFunctor.{w', w} ⋙ P' := Iso.refl _
  have := Faithful.of_comp_iso e
  have := Full.of_comp_faithful_iso e
  refine { essSurj := ⟨fun F ↦ ?_⟩ }
  -- The sheaf `H` with values in `Type (max w w')` restricting to the lift of `F` has `w`-small
  -- sections, so it is the lift of a sheaf `H'` with values in `Type w`, which restricts to `F`.
  let ε : P'.obj (P'.inv.obj ((sheafCompose J uliftFunctor.{w', w}).obj F)) ≅
      (sheafCompose J uliftFunctor.{w', w}).obj F :=
    P'.asEquivalence.counitIso.app _
  obtain ⟨H', ⟨i⟩⟩ := (Sheaf.essImage_sheafCompose_uliftFunctor_iff _).2
    (IsCoverDense.small_obj.{w} G _ fun Y ↦
      small_map (β := ULift.{w'} (F.obj.obj (op Y)))
        (((sheafToPresheaf J _).mapIso ε).app (op Y)).toEquiv)
  exact ⟨H', ⟨(sheafCompose J uliftFunctor.{w', w}).preimageIso
    (e.app H' ≪≫ P'.mapIso i ≪≫ ε)⟩⟩

end CategoryTheory.Functor
