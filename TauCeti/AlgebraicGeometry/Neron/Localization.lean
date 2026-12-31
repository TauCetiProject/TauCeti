/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Neron.GroupLaw
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Fibers.GenericExtension
import TauCeti.AlgebraicGeometry.Limits.SpreadingOut
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Néron models over the local rings of the base

Let `S` be an integral quasi-separated scheme, for instance a locally Noetherian one, with function
field `K`, and let `X` be an `S`-scheme which is separated and locally of finite presentation. The
Néron mapping property of `X` relative to the generic point `Spec K ⟶ S` can be checked over the
local rings of `S`: it holds exactly when, for every point `s`, the base change `X ×_S Spec 𝒪_{S,s}`
has the Néron mapping property relative to `Spec K ⟶ Spec 𝒪_{S,s}`. In particular a Néron model
over `S` localizes to a Néron model over `Spec 𝒪_{S,s}`.

Both directions spread out from `Spec 𝒪_{S,s}` to a neighbourhood of `s`. If `X` has the property
over `S`, a smooth test scheme over `Spec 𝒪_{S,s}` is locally the base change of a smooth
`S`-scheme, to which the property over `S` applies. Conversely, the extension of a generic
morphism to `Y ×_S Spec 𝒪_{S,s}`, for a smooth `S`-scheme `Y`, extends to a neighbourhood in `Y` of
each point over `s`, and these local extensions glue because `X` is separated.

## Main declarations

* `TauCeti.AlgebraicGeometry.Neron.neronMappingProperty_iff_forall_stalk`: the Néron mapping
  property is local for the local rings of the base.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.localize`: the localization of a Néron model at a
  point of the base.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.pullback_map_extendHom_localize`: localization
  commutes with the extension of morphisms to Néron models.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.existsUnique_localize_iso_of_mem`: at a point of an
  open `U` the localization of a Néron model over `S` is the base change of any Néron model over `U`
  of the same generic fibre, by a unique isomorphism compatible with the markings.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Lemma 5, and §1.4, Proposition 1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace Neron

section Stalk

variable {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S] {X : Over S}

/-- Let `s` be a point of `S` such that `X ×_S Spec 𝒪_{S,s}` has the Néron mapping property, let
`f : Y ⟶ S` be smooth and `y` a point of `Y` over `s`. Every morphism `v` over `S` from the generic
fibre of `Y` to `X` extends to an open neighbourhood `V` of `y`. That `e : V ⟶ X` extends `v` means
that the two agree on every scheme mapping compatibly to `V` and to the generic fibre, as in
`TauCeti.AlgebraicGeometry.existsUnique_pullback_fst_comp_eq_of_forall_exists_opens`. -/
theorem NeronMappingProperty.exists_opens_hom_of_stalk [LocallyOfFinitePresentation X.hom] {s : S}
    (H : NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
      ((Over.pullback (S.fromSpecStalk s)).obj X))
    {Y : Scheme.{u}} (f : Y ⟶ S) [Smooth f]
    (v : Limits.pullback f (S.fromSpecStalk (genericPoint S)) ⟶ X.left)
    (hv : v ≫ X.hom = pullback.fst _ _ ≫ f) {y : Y} (hy : f y = s) :
    ∃ (V : Y.Opens) (e : V.toScheme ⟶ X.left), y ∈ V ∧ e ≫ X.hom = V.ι ≫ f ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ V) (c : T ⟶ Limits.pullback f (S.fromSpecStalk (genericPoint S))),
        c ≫ pullback.fst _ _ = b ≫ V.ι → b ≫ e = c ≫ v := by
  obtain ⟨Y₁, hY₁, hyY₁, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have : IsAffine Y₁ := hY₁
  let f₁ : Y₁.toScheme ⟶ S := Y₁.ι ≫ f
  -- Extend `v` to `Y₁ ×_S Spec 𝒪_{S,s}`.
  let p : Limits.pullback f₁ (S.fromSpecStalk s) ⟶ Spec (S.presheaf.stalk s) := pullback.snd _ _
  let r : Limits.pullback (p ≫ S.fromSpecStalk s) (S.fromSpecStalk (genericPoint S)) ⟶
      Limits.pullback f (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _ ≫ Y₁.ι) (pullback.snd _ _) (by
      rw [← pullback.condition, ← pullback.condition, Category.assoc, Category.assoc])
  obtain ⟨h, ⟨hh, hhr⟩, -⟩ := (mappingProperty_pullback_iff_existsUnique_hom
    (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).1 H p inferInstance (r ≫ v) (by
      rw [Category.assoc, hv, pullback.lift_fst_assoc, ← pullback.condition, Category.assoc,
        Category.assoc])
  -- Spread the extension out to a neighbourhood of `s`.
  obtain ⟨U, h', hsU, hh', hext⟩ := f₁.exists_opens_hom_of_pullback_fromSpecStalk X.hom s h
    (hh.trans pullback.condition.symm)
  let i := Y₁.ι.isoImage (f₁ ⁻¹ᵁ U)
  have hi : i.inv ≫ (f₁ ⁻¹ᵁ U).ι ≫ Y₁.ι = (Y₁.ι ''ᵁ f₁ ⁻¹ᵁ U).ι := by simp [i]
  obtain ⟨y₁, hy₁⟩ : y ∈ Set.range Y₁.ι := Y₁.range_ι.ge hyY₁
  refine ⟨Y₁.ι ''ᵁ f₁ ⁻¹ᵁ U, i.inv ≫ h', ⟨y₁, ?_, hy₁⟩, ?_, fun {T} b c hbc ↦ ?_⟩
  · rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply, hy₁, hy]
    exact hsU
  · rw [Category.assoc, hh', ← hi]
    simp only [f₁, Category.assoc]
  · -- The two morphisms factor through `Y₁ ×_S Spec 𝒪_{S,s}`.
    let c' : T ⟶ Limits.pullback f₁ (S.fromSpecStalk s) :=
      pullback.lift (b ≫ i.inv ≫ (f₁ ⁻¹ᵁ U).ι)
        (c ≫ pullback.snd _ _ ≫ S.specFunctionFieldToSpecStalk s) (by
          rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
            S.specFunctionFieldToSpecStalk_fromSpecStalk, ← pullback.condition,
            reassoc_of% hbc, ← hi, Category.assoc, Category.assoc])
    rw [← Category.assoc, hext (b ≫ i.inv) c' (by rw [pullback.lift_fst, Category.assoc])]
    refine pullback.comp_eq_comp_of_comp_fst_eq (Category.comp_id _) ?_ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) hhr ?_
    · rw [Category.comp_id, ← pullback.condition, Category.assoc]
    · rw [pullback.lift_fst_assoc, hbc, ← hi, Category.assoc, Category.assoc]

/-- The Néron mapping property passes to the local rings of the base: if a separated `S`-scheme `X`
has the Néron mapping property relative to the generic point of `S`, then `X ×_S Spec 𝒪_{S,s}` has
it relative to `Spec K(S) ⟶ Spec 𝒪_{S,s}`. The morphism `Spec 𝒪_{S,s} ⟶ S` is in general not
smooth, so this is not an instance of
`TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.pullback`. -/
theorem NeronMappingProperty.stalk [IsSeparated X.hom]
    (H : NeronMappingProperty (S.fromSpecStalk (genericPoint S)) X) (s : S) :
    NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
      ((Over.pullback (S.fromSpecStalk s)).obj X) := by
  refine (mappingProperty_pullback_iff_existsUnique_hom
    (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).2 fun Y f hf v hv ↦ ?_
  have : Smooth f := hf
  refine existsUnique_pullback_fst_comp_eq_of_forall_exists_opens
    (f ≫ S.fromSpecStalk s) X.hom v fun y ↦ ?_
  obtain ⟨Y₁, hY₁, hyY₁, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have : IsAffine Y₁ := hY₁
  -- An affine neighbourhood `Y₁` of `y` is the base change of a smooth `S`-scheme `Y₂`.
  obtain ⟨Y₂, q, a, _, _, _, sq⟩ := (Y₁.ι ≫ f).exists_smooth_isPullback_fromSpecStalk
  -- The generic fibre of `Y₂` maps to `Y₁`, hence to the generic fibre of `Y`.
  let l : Limits.pullback q (S.fromSpecStalk (genericPoint S)) ⟶ Y₁ :=
    sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S.specFunctionFieldToSpecStalk s) (by
      rw [pullback.condition, Category.assoc, S.specFunctionFieldToSpecStalk_fromSpecStalk])
  have hl₁ : l ≫ a = pullback.fst _ _ := sq.lift_fst _ _ _
  have hl₂ : l ≫ Y₁.ι ≫ f = pullback.snd _ _ ≫ S.specFunctionFieldToSpecStalk s := sq.lift_snd _ _ _
  let w : Limits.pullback q (S.fromSpecStalk (genericPoint S)) ⟶
      Limits.pullback (f ≫ S.fromSpecStalk s) (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (l ≫ Y₁.ι) (pullback.snd _ _) (by
      rw [Category.assoc, reassoc_of% hl₂, S.specFunctionFieldToSpecStalk_fromSpecStalk])
  obtain ⟨g, ⟨hg, hgw⟩, -⟩ := mappingProperty_iff_existsUnique_hom.1 H q inferInstance (w ≫ v) (by
    rw [Category.assoc, hv, pullback.lift_fst_assoc, ← hl₁, Category.assoc, Category.assoc,
      sq.w, Category.assoc])
  refine ⟨Y₁, a ≫ g, hyY₁, by rw [Category.assoc, hg, sq.w, Category.assoc],
    fun {T} b c hbc ↦ ?_⟩
  have hc : b ≫ (Y₁.ι ≫ f) ≫ S.fromSpecStalk s =
      c ≫ pullback.snd _ _ ≫ S.fromSpecStalk (genericPoint S) := by
    rw [← pullback.condition, reassoc_of% hbc, Category.assoc]
  let d : T ⟶ Limits.pullback q (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (b ≫ a) (c ≫ pullback.snd _ _) (by
      rw [Category.assoc, sq.w, hc, Category.assoc])
  have hdl : d ≫ l = b := by
    apply sq.hom_ext
    · rw [Category.assoc, hl₁, pullback.lift_fst]
    · rw [← cancel_mono (S.fromSpecStalk s), Category.assoc b, hc, Category.assoc d, hl₂,
        pullback.lift_snd_assoc, Category.assoc, Category.assoc,
        S.specFunctionFieldToSpecStalk_fromSpecStalk]
  have hdw : d ≫ w = c := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% hdl, hbc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [← hdw, Category.assoc, ← hgw, pullback.lift_fst_assoc, Category.assoc]

/-- **The Néron mapping property is local for the local rings of the base.** Let `S` be an integral
quasi-separated scheme and `X` an `S`-scheme which is separated and locally of finite
presentation. Then `X` has the Néron mapping property relative to the generic point of `S` exactly
when, for every point `s`, the base change `X ×_S Spec 𝒪_{S,s}` has it relative to
`Spec K(S) ⟶ Spec 𝒪_{S,s}`. -/
theorem neronMappingProperty_iff_forall_stalk [IsSeparated X.hom]
    [LocallyOfFinitePresentation X.hom] :
    NeronMappingProperty (S.fromSpecStalk (genericPoint S)) X ↔ ∀ s : S,
      NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
        ((Over.pullback (S.fromSpecStalk s)).obj X) := by
  refine ⟨NeronMappingProperty.stalk, fun H ↦
    mappingProperty_iff_existsUnique_hom.2 fun Y f hf v hv ↦ ?_⟩
  have : Smooth f := hf
  exact existsUnique_pullback_fst_comp_eq_of_forall_exists_opens f X.hom v
    fun y ↦ NeronMappingProperty.exists_opens_hom_of_stalk (H (f y)) f v hv rfl

end Stalk

namespace NeronModel

variable {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  {A B : Over (Spec S.functionField)}

/-- The localization of a Néron model `M` over `S` at a point `s`: the base change
`M.model ×_S Spec 𝒪_{S,s}`, as a Néron model of the same generic fibre `A` over `Spec 𝒪_{S,s}`. The
body is exposed so that `(M.localize s).model` is definitionally
`(Over.pullback (S.fromSpecStalk s)).obj M.model`. -/
@[expose]
def localize (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    NeronModel (S.specFunctionFieldToSpecStalk s) A where
  model := (Over.pullback (S.fromSpecStalk s)).obj M.model
  genericIso :=
    (Over.pullbackCompIsoOfEq (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).app M.model ≪≫
      M.genericIso
  smooth := by dsimp; infer_instance
  isSeparated := by dsimp; infer_instance
  quasiCompact := by dsimp; infer_instance
  mappingProperty := NeronMappingProperty.stalk M.mappingProperty s

@[simp]
theorem localize_model (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).model = (Over.pullback (S.fromSpecStalk s)).obj M.model :=
  (rfl)

/-- The marking of the localization of a Néron model is the comparison of the generic fibre
followed by the marking of the model. -/
@[simp]
theorem localize_genericIso_hom (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).genericIso.hom =
      (Over.pullbackCompIsoOfEq
        (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).hom.app M.model ≫
        M.genericIso.hom :=
  (rfl)

/-- The inverse marking of the localization of a Néron model is the inverse marking of the model
followed by the inverse comparison of the generic fibre. -/
@[simp]
theorem localize_genericIso_inv (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).genericIso.inv =
      M.genericIso.inv ≫
        (Over.pullbackCompIsoOfEq
          (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).inv.app M.model :=
  (rfl)

/-- The marked fibre map of the localization, followed by the projection to the total space of `M`,
is the marked fibre map of `M`. -/
@[simp]
theorem localize_genericι_comp_fst (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).genericι ≫ pullback.fst M.model.hom (S.fromSpecStalk s) = M.genericι := by
  rw [← Model.genericIso_inv_left_fst (M.localize s), ← Model.genericIso_inv_left_fst M]
  rw [congrArg Over.Hom.left (localize_genericIso_inv M s)]
  simp only [Over.comp_left]
  -- `rw [Category.assoc]` cannot match before this unfolding: at implicit transparency,
  -- `(M.localize s).model.hom` is not seen as the pullback projection `pullback.snd`.
  change ((Over.Hom.left M.genericIso.inv ≫
        Over.Hom.left ((Over.pullbackCompIsoOfEq
          (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).inv.app M.model)) ≫
      pullback.fst (pullback.snd M.model.hom (S.fromSpecStalk s))
        (S.specFunctionFieldToSpecStalk s)) ≫
      pullback.fst M.model.hom (S.fromSpecStalk s) =
    Over.Hom.left M.genericIso.inv ≫
      pullback.fst M.model.hom (S.fromSpecStalk (genericPoint S))
  rw [Category.assoc, Category.assoc]
  rw [Over.pullbackCompIsoOfEq_inv_app_left_fst_fst]

/-- Localization commutes with extension of morphisms to Néron models: the base change to
`Spec 𝒪_{S,s}` of the extension of `φ : A ⟶ B` is the extension of `φ` to the localizations. -/
theorem pullback_map_extendHom_localize (M : NeronModel (S.fromSpecStalk (genericPoint S)) A)
    (N : NeronModel (S.fromSpecStalk (genericPoint S)) B) (φ : A ⟶ B) (s : S) :
    (Over.pullback (S.fromSpecStalk s)).map (M.extendHom N φ) =
      (M.localize s).extendHom (N.localize s) φ := by
  -- The total spaces of the localizations are the chosen pullbacks by the definition of `localize`,
  -- so the marked fibre maps and the base change are regarded as morphisms of these pullbacks.
  let x : A.left ⟶ pullback M.model.hom (S.fromSpecStalk s) := (M.localize s).genericι
  let y : B.left ⟶ pullback N.model.hom (S.fromSpecStalk s) := (N.localize s).genericι
  let l : pullback M.model.hom (S.fromSpecStalk s) ⟶ pullback N.model.hom (S.fromSpecStalk s) :=
    ((Over.pullback (S.fromSpecStalk s)).map (M.extendHom N φ)).left
  have hx₁ : x ≫ pullback.fst _ _ = M.genericι := M.localize_genericι_comp_fst s
  have hx₂ : x ≫ pullback.snd _ _ = A.hom ≫ S.specFunctionFieldToSpecStalk s :=
    (M.localize s).genericι_comp_hom
  have hy₁ : y ≫ pullback.fst _ _ = N.genericι := N.localize_genericι_comp_fst s
  have hy₂ : y ≫ pullback.snd _ _ = B.hom ≫ S.specFunctionFieldToSpecStalk s :=
    (N.localize s).genericι_comp_hom
  have hl₁ : l ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (M.extendHom N φ).left := by
    simp [l, Over.pullback_map_left]
  have hl₂ : l ≫ pullback.snd _ _ = pullback.snd _ _ := by simp [l, Over.pullback_map_left]
  have h : x ≫ l = φ.left ≫ y := by
    apply pullback.hom_ext
    · rw [Category.assoc, hl₁, reassoc_of% hx₁, genericι_comp_extendHom_left, Category.assoc, hy₁]
    · rw [Category.assoc, hl₂, hx₂, Category.assoc, hy₂, Over.w_assoc]
  exact ((M.localize s).eq_extendHom_iff_genericι (N := N.localize s)).2 h

/-- At a point `s` of an open `U`, the localization of a Néron model over `S` is the base change of
any Néron model `M` over `U` with the same generic fibre, by a unique isomorphism compatible with
the markings. In particular, where `M` is an abelian scheme over `U`, so is the localization at each
point of `U`. -/
theorem existsUnique_localize_iso_of_mem
    (L : NeronModel (S.fromSpecStalk (genericPoint S)) A) {U : S.Opens} {hU : genericPoint S ∈ U}
    (M : NeronModel (U.fromSpecStalkOfMem (genericPoint S) hU) A) {s : S} (hs : s ∈ U) :
    ∃! e : (L.localize s).model ≅ (Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model,
      (L.localize s).genericι ≫ e.hom.left ≫
        pullback.fst M.model.hom (U.fromSpecStalkOfMem s hs) = M.genericι := by
  -- The base change of `M`, marked by `M.genericι`, is a Néron model over `Spec 𝒪_{S,s}`.
  obtain ⟨e₀, -⟩ := existsUnique_iso (L.restrict U.ι _ (U.fromSpecStalkOfMem_ι _ hU)) M
  have hM : NeronMappingProperty (S.specFunctionFieldToSpecStalk s)
      ((Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model) :=
    (L.localize s).mappingProperty.of_iso <|
      (Over.pullbackCompIsoOfEq (U.fromSpecStalkOfMem_ι s hs)).symm.app L.model ≪≫
        (Over.pullback _).mapIso e₀
  have hj : S.specFunctionFieldToSpecStalk s ≫ U.fromSpecStalkOfMem s hs =
      U.fromSpecStalkOfMem (genericPoint S) hU :=
    U.SpecMap_stalkSpecializes_fromSpecStalkOfMem (genericPoint_specializes s) hs
  have sq : IsPullback M.genericι A.hom M.model.hom
      (S.specFunctionFieldToSpecStalk s ≫ U.fromSpecStalkOfMem s hs) := by
    rw [hj]
    exact M.isPullback_genericι
  have sqs := IsPullback.of_hasPullback M.model.hom (U.fromSpecStalkOfMem s hs)
  have sq' := sq.of_right' sqs
  -- A morphism over `Spec 𝒪_{S,s}` to the base change is determined by its projection to `M`.
  have key (e : (L.localize s).model ≅ (Over.pullback (U.fromSpecStalkOfMem s hs)).obj M.model) :
      (L.localize s).genericι ≫ e.hom.left = (Model.ofIsPullback sq' hM).genericι ↔
        (L.localize s).genericι ≫ e.hom.left ≫
          pullback.fst M.model.hom (U.fromSpecStalkOfMem s hs) = M.genericι := by
    -- The structure morphism of `(Over.pullback _).obj M.model` is `pullback.snd` by definition.
    have hsnd : e.hom.left ≫ pullback.snd M.model.hom (U.fromSpecStalkOfMem s hs) =
        (L.localize s).model.hom := Over.w e.hom
    rw [Model.ofIsPullback_genericι]
    refine ⟨fun h ↦ ?_, fun h ↦ sqs.hom_ext ?_ ?_⟩
    · rw [reassoc_of% h, sqs.lift_fst]
    · rw [Category.assoc, h, sqs.lift_fst]
    · rw [Category.assoc, hsnd, (L.localize s).genericι_comp_hom, sqs.lift_snd]
  exact (existsUnique_congr key).1 ((L.localize s).existsUnique_iso_genericι (.ofIsPullback sq' hM))

end NeronModel

open scoped CategoryTheory.Obj MonObj

namespace NeronModel

/-- The group law of the localization of a Néron model is the base change of the group law of
the model. -/
theorem localize_grpObj_toMonObj {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).grpObj.toMonObj =
      Functor.monObjObj (F := Over.pullback (S.fromSpecStalk s)) M.model := by
  let g := S.fromSpecStalk s
  let j := S.fromSpecStalk (genericPoint S)
  let N := M.localize s
  let h : MonObj N.model := Functor.monObjObj (F := Over.pullback g) M.model
  let X := (Over.pullback j).obj M.model
  let hX : MonObj X := Functor.monObjObj (F := Over.pullback j) M.model
  let := hX
  exact (N.eq_toMonObj_of_isMonHom_comp h hX
    ((Over.pullbackCompIsoOfEq
      (S.specFunctionFieldToSpecStalk_fromSpecStalk s)).hom.app M.model)
    M.genericIso.hom
    (Over.isMonHom_pullbackCompIsoOfEq_app_hom
      (S.specFunctionFieldToSpecStalk_fromSpecStalk s) M.model)
    (by infer_instance)
    (NeronModel.localize_genericIso_hom M s)).symm

/-- The unit section of the localization of a Néron model at a point of an integral
quasi-separated base is the base change of its unit section. -/
theorem one_localize_model {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    η[(M.localize s).model] = η[(Over.pullback (S.fromSpecStalk s)).obj M.model] := by
  exact congrArg (fun o : MonObj (M.localize s).model => o.one)
    (localize_grpObj_toMonObj M s)

/-- The unit section of the localization of a Néron model projects to the base change of its unit
section. -/
@[simp]
theorem localize_one_left_fst {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    η[(M.localize s).model].left ≫ pullback.fst M.model.hom (S.fromSpecStalk s) =
      S.fromSpecStalk s ≫ η[M.model].left := by
  rw [one_localize_model M s]
  exact Over.baseChange_section_left_fst (S.fromSpecStalk s) (η[M.model])

/-- The unit section of the localization of a Néron model projects to the base change of its unit
section, followed by any morphism out of the model. -/
@[simp]
theorem localize_one_left_fst_assoc {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
    {A : Over (Spec S.functionField)} [GrpObj A]
    (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) {Z : Scheme.{u}}
    (k : M.model.left ⟶ Z) :
    η[(M.localize s).model].left ≫ pullback.fst M.model.hom (S.fromSpecStalk s) ≫ k =
      S.fromSpecStalk s ≫ η[M.model].left ≫ k :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ k) (localize_one_left_fst M s)).trans (Category.assoc _ _ _)

end NeronModel

end Neron

end TauCeti.AlgebraicGeometry
