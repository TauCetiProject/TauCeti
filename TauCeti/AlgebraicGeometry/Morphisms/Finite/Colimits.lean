/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Limits.Over
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent

/-!
# Finite coproducts of finite morphisms

Schemes with a finite morphism to a fixed scheme `X` are closed under finite coproducts: if `ι`
is finite and every `f i : Y i ⟶ X` is finite, then so is `Sigma.desc f : ∐ Y ⟶ X`
(`TauCeti.IsFinite.sigmaDesc`). This includes the empty coproduct, and extends Mathlib's instance
for binary coproducts, which makes `coprod.desc f g` finite when `f` and `g` are. Consequently a
finite union of open subschemes finite over a scheme is finite over it
(`TauCeti.IsFinite.iSup_ι_comp`).

`TauCeti.IsFinite.isClosedUnderFiniteCoproducts_overObj` states this as closure of
`MorphismProperty.overObj @IsFinite` under finite coproducts in `Over X`.
`TauCeti.IsFinite.isClosedUnderColimitsOfShape_discrete` states it as closure of
`MorphismProperty.costructuredArrowObj L @IsFinite` under coproducts indexed by a finite type
`ι`, for a functor `L : C ⥤ Scheme` such that `C` has coproducts indexed by `ι` and `L` preserves
them. It has the shape of Mathlib's
`AlgebraicGeometry.IsZariskiLocalAtSource.isClosedUnderColimitsOfShape_discrete`.
-/
public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

universe u

/-- Over a fixed scheme `X`, binary coproducts of schemes finite over `X` are finite over `X`. -/
private lemma isClosedUnderBinaryCoproducts_overObj_isFinite (X : Scheme.{u}) :
    (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderBinaryCoproducts := by
  refine CostructuredArrow.isClosedUnderColimitsOfShape (fun D _ ↦ colimit.cocone D)
    (fun D _ ↦ colimit.isColimit D) (fun D _ X s hs ↦ ?_) X
  have := hs ⟨.left⟩
  have := hs ⟨.right⟩
  have hdesc : (colimit.isColimit D).desc (Cocone.mk X s) =
      (HasColimit.isoOfNatIso (diagramIsoPair D)).hom ≫
        coprod.desc (s.app ⟨.left⟩) (s.app ⟨.right⟩) := by
    rw [HasColimit.isoOfNatIso_hom_desc]
    congr
    ext ⟨_ | _⟩ <;> simp
  rw [hdesc]
  infer_instance

/-- Over a fixed scheme `X`, the empty scheme is finite over `X`. -/
private lemma isClosedUnderColimitsOfShape_pEmpty_overObj_isFinite (X : Scheme.{u}) :
    (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderColimitsOfShape
      (Discrete PEmpty.{1}) where
  colimitsOfShape_le Y hY := by
    obtain ⟨t⟩ := (ObjectProperty.colimitsOfShape_isEmpty_iff _ _ _).mp hY
    have : IsEmpty Y.left := isInitial_iff_isEmpty.mp ⟨t.isInitialObj (Over.forget X) Y⟩
    rw [MorphismProperty.overObj_iff (W := @IsFinite)]
    infer_instance

/-- Schemes finite over a fixed scheme `X` are closed under finite coproducts in `Over X`. -/
instance IsFinite.isClosedUnderFiniteCoproducts_overObj (X : Scheme.{u}) :
    (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderFiniteCoproducts := by
  have := isClosedUnderBinaryCoproducts_overObj_isFinite X
  have := isClosedUnderColimitsOfShape_pEmpty_overObj_isFinite X
  exact .mk'

/-- A morphism out of a finite coproduct of schemes is finite if each of its components is. -/
theorem IsFinite.sigmaDesc {X : Scheme.{u}} {ι : Type*} [Finite ι] {Y : ι → Scheme.{u}}
    {f : ∀ i, Y i ⟶ X} (hf : ∀ i, IsFinite (f i)) : IsFinite (Sigma.desc f) :=
  (MorphismProperty.overObj @IsFinite).prop_of_isColimit
    (Over.isColimitLiftCocone _ (Sigma.desc f) (coproductIsCoproduct Y))
    fun ⟨i⟩ ↦ by
      simp only [Over.lift_obj, NatTrans.comp_app, Functor.const_map_app, colimit.cocone_ι,
        colimit.ι_desc, Cofan.mk_ι_app]
      rw [MorphismProperty.overObj_iff (W := @IsFinite)]
      exact hf i

/-- A finite union of open subschemes of a separated scheme over `Y` which are finite over `Y` is
finite over `Y`. -/
theorem IsFinite.iSup_ι_comp {X Y : Scheme.{u}} {ι : Type*} [Finite ι] (f : X ⟶ Y) [IsSeparated f]
    {V : ι → X.Opens} (hV : ∀ i, IsFinite ((V i).ι ≫ f)) : IsFinite ((⨆ i, V i).ι ≫ f) := by
  -- The union is the image of the finite coproduct of the `V i`.
  let 𝒰 := Scheme.Opens.iSupOpenCover V
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite ι)
  have h𝒰 (i : 𝒰.I₀) : IsFinite (𝒰.f i ≫ (⨆ i, V i).ι ≫ f) := by
    have h : 𝒰.f i ≫ (⨆ i, V i).ι ≫ f = (V i).ι ≫ f := by
      simp [𝒰, Scheme.Opens.iSupOpenCover]
    rw [h]
    exact hV i
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  have : LocallyOfFiniteType ((⨆ i, V i).ι ≫ f) :=
    IsZariskiLocalAtSource.of_openCover 𝒰 fun i ↦ have := h𝒰 i; inferInstance
  have : IsFinite (Sigma.desc 𝒰.f ≫ (⨆ i, V i).ι ≫ f) := by
    have h : Sigma.desc 𝒰.f ≫ (⨆ i, V i).ι ≫ f = Sigma.desc fun i ↦ 𝒰.f i ≫ (⨆ i, V i).ι ≫ f :=
      Sigma.hom_ext _ _ fun i ↦ by simp
    rw [h]
    exact IsFinite.sigmaDesc h𝒰
  have : Surjective (Sigma.desc 𝒰.f) := ⟨fun x ↦ by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact ⟨Sigma.ι 𝒰.X i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩⟩
  exact .of_surjective_of_isIntegralHom_comp (Sigma.desc 𝒰.f) ((⨆ i, V i).ι ≫ f)

/-- Objects of `CostructuredArrow L X` whose structure morphism is finite are closed under
coproducts indexed by a finite type `ι`, provided that `C` has such coproducts and `L` preserves
them. -/
instance IsFinite.isClosedUnderColimitsOfShape_discrete {ι : Type*} [Finite ι] {C : Type*}
    [Category* C] [HasColimitsOfShape (Discrete ι) C] (L : C ⥤ Scheme.{u})
    [PreservesColimitsOfShape (Discrete ι) L] (X : Scheme.{u}) :
    (MorphismProperty.costructuredArrowObj L @IsFinite (X := X)).IsClosedUnderColimitsOfShape
      (Discrete ι) :=
  CostructuredArrow.isClosedUnderColimitsOfShape _ (fun _ ↦ coproductIsCoproduct' _)
    (fun _ _ _ _ h ↦ IsFinite.sigmaDesc (h ⟨·⟩)) _

end TauCeti
