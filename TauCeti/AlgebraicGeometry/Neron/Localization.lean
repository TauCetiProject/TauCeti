/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Neron.Model
import TauCeti.AlgebraicGeometry.Fibers.GenericExtension
import TauCeti.AlgebraicGeometry.Limits.SpreadOut.Stalk
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Néron models over the local rings of the base

Let `S` be an integral locally Noetherian scheme with function field `K`, and let `X` be an
`S`-scheme which is separated and locally of finite presentation. The Néron mapping property of `X`
relative to the generic point `Spec K ⟶ S` can be checked over the local rings of `S`: it holds
exactly when, for every point `s`, the base change `X ×_S Spec 𝒪_{S,s}` has the Néron mapping
property relative to `Spec K ⟶ Spec 𝒪_{S,s}`. In particular a Néron model over `S` localizes to a
Néron model over `Spec 𝒪_{S,s}`.

Both directions spread out from `Spec 𝒪_{S,s}` to a neighbourhood of `s`. If `X` has the property
over `S`, a smooth test scheme over `Spec 𝒪_{S,s}` is locally the base change of a smooth
`S`-scheme, to which the property over `S` applies. Conversely, the extension of a generic
morphism to `Y ×_S Spec 𝒪_{S,s}`, for a smooth `S`-scheme `Y`, extends to a neighbourhood in `Y` of
each point over `s`, and these local extensions glue because `X` is separated.

## Main declarations

* `TauCeti.AlgebraicGeometry.genericToStalk`: the morphism `Spec K(S) ⟶ Spec 𝒪_{S,s}`.
* `TauCeti.AlgebraicGeometry.Neron.neronMappingProperty_iff_forall_stalk`: the Néron mapping
  property is local for the local rings of the base.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.localize`: the localization of a Néron model at a
  point of the base.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Lemma 5, and §1.4, Proposition 1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

section GenericToStalk

variable {S : Scheme.{u}} [IrreducibleSpace S]

/-- The morphism `Spec K(S) ⟶ Spec 𝒪_{S,s}` from the generic point of an irreducible scheme `S` to
the local scheme at a point `s`. -/
abbrev genericToStalk (s : S) : Spec S.functionField ⟶ Spec (S.presheaf.stalk s) :=
  Spec.map (S.presheaf.stalkSpecializes (genericPoint_specializes s))

/-- The generic point of `S` factors through the local scheme at `s`. -/
@[reassoc]
theorem genericToStalk_fromSpecStalk (s : S) :
    genericToStalk s ≫ S.fromSpecStalk s = S.fromSpecStalk (genericPoint S) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

end GenericToStalk

namespace Neron

section Stalk

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {X : Over S}

/-- Let `s` be a point of `S` such that `X ×_S Spec 𝒪_{S,s}` has the Néron mapping property, let
`f : Y ⟶ S` be smooth and `y` a point of `Y` over `s`. Every morphism `v` over `S` from the generic
fibre of `Y` to `X` extends to an open neighbourhood `V` of `y`. That `e : V ⟶ X` extends `v` means
that the two agree on every scheme mapping compatibly to `V` and to the generic fibre, as in
`TauCeti.AlgebraicGeometry.exists_pullback_fst_comp_eq_of_forall_exists_opens`. -/
theorem NeronMappingProperty.exists_opens_hom_of_stalk [LocallyOfFinitePresentation X.hom] {s : S}
    (H : NeronMappingProperty (genericToStalk s) ((Over.pullback (S.fromSpecStalk s)).obj X))
    {Y : Scheme.{u}} (f : Y ⟶ S) [Smooth f]
    (v : Limits.pullback f (S.fromSpecStalk (genericPoint S)) ⟶ X.left)
    (hv : v ≫ X.hom = pullback.fst _ _ ≫ f) {y : Y} (hy : f y = s) :
    ∃ (V : Y.Opens) (e : V.toScheme ⟶ X.left), y ∈ V ∧ e ≫ X.hom = V.ι ≫ f ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ V) (c : T ⟶ Limits.pullback f (S.fromSpecStalk (genericPoint S))),
        c ≫ pullback.fst _ _ = b ≫ V.ι → b ≫ e = c ≫ v := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Y₁, hY₁, hyY₁, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have : IsAffine Y₁ := hY₁
  have : IsNoetherian Y₁ := {}
  let f₁ : Y₁.toScheme ⟶ S := Y₁.ι ≫ f
  -- Extend `v` to `Y₁ ×_S Spec 𝒪_{S,s}`.
  let p : Limits.pullback f₁ (S.fromSpecStalk s) ⟶ Spec (S.presheaf.stalk s) := pullback.snd _ _
  let r : Limits.pullback (p ≫ S.fromSpecStalk s) (S.fromSpecStalk (genericPoint S)) ⟶
      Limits.pullback f (S.fromSpecStalk (genericPoint S)) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _ ≫ Y₁.ι) (pullback.snd _ _) (by
      rw [← pullback.condition, ← pullback.condition, Category.assoc, Category.assoc])
  obtain ⟨h, ⟨hh, hhr⟩, -⟩ := (mappingProperty_pullback_iff_existsUnique_hom
    (genericToStalk_fromSpecStalk s)).1 H p inferInstance (r ≫ v) (by
      rw [Category.assoc, hv, pullback.lift_fst_assoc, ← pullback.condition, Category.assoc,
        Category.assoc])
  -- Spread the extension out to a neighbourhood of `s`.
  obtain ⟨U, h', hsU, hh', hext⟩ := f₁.exists_opens_hom_of_pullback_fromSpecStalk X.hom s h
    (hh.trans pullback.condition.symm)
  let i := Y₁.ι.isoImage (f₁ ⁻¹ᵁ U)
  have hi : i.inv ≫ (f₁ ⁻¹ᵁ U).ι ≫ Y₁.ι = (Y₁.ι ''ᵁ f₁ ⁻¹ᵁ U).ι := by simp [i]
  refine ⟨Y₁.ι ''ᵁ f₁ ⁻¹ᵁ U, i.inv ≫ h', ⟨⟨y, hyY₁⟩, ?_, rfl⟩, ?_, fun {T} b c hbc ↦ ?_⟩
  · change f y ∈ U
    exact hy ▸ hsU
  · rw [Category.assoc, hh', ← hi]
    simp only [f₁, Category.assoc]
  · -- The two morphisms factor through `Y₁ ×_S Spec 𝒪_{S,s}` and through its generic fibre.
    have hc : (b ≫ i.inv ≫ (f₁ ⁻¹ᵁ U).ι) ≫ f₁ =
        c ≫ pullback.snd _ _ ≫ S.fromSpecStalk (genericPoint S) := by
      rw [← pullback.condition, reassoc_of% hbc, ← hi]
      simp only [f₁, Category.assoc]
    let c' : T ⟶ Limits.pullback f₁ (S.fromSpecStalk s) :=
      pullback.lift (b ≫ i.inv ≫ (f₁ ⁻¹ᵁ U).ι) (c ≫ pullback.snd _ _ ≫ genericToStalk s) (by
        rw [hc, Category.assoc, Category.assoc, genericToStalk_fromSpecStalk])
    let c'' : T ⟶ Limits.pullback (p ≫ S.fromSpecStalk s) (S.fromSpecStalk (genericPoint S)) :=
      pullback.lift c' (c ≫ pullback.snd _ _) (by
        rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, Category.assoc,
          genericToStalk_fromSpecStalk])
    have hc' : c'' ≫ pullback.fst _ _ = c' := pullback.lift_fst _ _ _
    have hr : c'' ≫ r = c := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hc', pullback.lift_fst_assoc, hbc, ← hi]
        simp only [Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [← Category.assoc, hext (b ≫ i.inv) c' (by
      rw [pullback.lift_fst, Category.assoc]), ← hc', Category.assoc, hhr, reassoc_of% hr]

/-- The Néron mapping property passes to the local rings of the base: if a separated `S`-scheme `X`
has the Néron mapping property relative to the generic point of `S`, then `X ×_S Spec 𝒪_{S,s}` has
it relative to `Spec K(S) ⟶ Spec 𝒪_{S,s}`. The morphism `Spec 𝒪_{S,s} ⟶ S` is in general not
smooth, so this is not an instance of
`TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.pullback`. -/
theorem NeronMappingProperty.stalk [IsSeparated X.hom]
    (H : NeronMappingProperty (S.fromSpecStalk (genericPoint S)) X) (s : S) :
    NeronMappingProperty (genericToStalk s) ((Over.pullback (S.fromSpecStalk s)).obj X) := by
  refine (mappingProperty_pullback_iff_existsUnique_hom (genericToStalk_fromSpecStalk s)).2
    fun Y f hf v hv ↦ ?_
  have : Smooth f := hf
  obtain ⟨g, hg, hgv⟩ := exists_pullback_fst_comp_eq_of_forall_exists_opens
      (f ≫ S.fromSpecStalk s) X.hom v fun y ↦ by
    obtain ⟨Y₁, hY₁, hyY₁, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    have : IsAffine Y₁ := hY₁
    -- An affine neighbourhood `Y₁` of `y` is the base change of a smooth `S`-scheme `Y₂`.
    obtain ⟨Y₂, q, a, _, _, _, sq⟩ := exists_smooth_isPullback_fromSpecStalk s (Y₁.ι ≫ f)
    -- The generic fibre of `Y₂` maps to `Y₁`, hence to the generic fibre of `Y`.
    let l : Limits.pullback q (S.fromSpecStalk (genericPoint S)) ⟶ Y₁ :=
      sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ genericToStalk s) (by
        rw [pullback.condition, Category.assoc, genericToStalk_fromSpecStalk])
    have hl₁ : l ≫ a = pullback.fst _ _ := sq.lift_fst _ _ _
    have hl₂ : l ≫ Y₁.ι ≫ f = pullback.snd _ _ ≫ genericToStalk s := sq.lift_snd _ _ _
    let w : Limits.pullback q (S.fromSpecStalk (genericPoint S)) ⟶
        Limits.pullback (f ≫ S.fromSpecStalk s) (S.fromSpecStalk (genericPoint S)) :=
      pullback.lift (l ≫ Y₁.ι) (pullback.snd _ _) (by
        rw [Category.assoc, reassoc_of% hl₂, genericToStalk_fromSpecStalk])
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
          pullback.lift_snd_assoc, Category.assoc, Category.assoc, genericToStalk_fromSpecStalk]
    have hdw : d ≫ w = c := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hdl, hbc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [← hdw, Category.assoc, ← hgw, pullback.lift_fst_assoc, Category.assoc]
  exact ⟨g, ⟨hg, hgv⟩, fun h ⟨hh, hhv⟩ ↦
    ext_of_pullback_fst_comp_eq (f ≫ S.fromSpecStalk s) X.hom hh hg (hhv.trans hgv.symm)⟩

/-- **The Néron mapping property is local for the local rings of the base.** Let `S` be an integral
locally Noetherian scheme and `X` an `S`-scheme which is separated and locally of finite
presentation. Then `X` has the Néron mapping property relative to the generic point of `S` exactly
when, for every point `s`, the base change `X ×_S Spec 𝒪_{S,s}` has it relative to
`Spec K(S) ⟶ Spec 𝒪_{S,s}`. -/
theorem neronMappingProperty_iff_forall_stalk [IsSeparated X.hom]
    [LocallyOfFinitePresentation X.hom] :
    NeronMappingProperty (S.fromSpecStalk (genericPoint S)) X ↔ ∀ s : S,
      NeronMappingProperty (genericToStalk s) ((Over.pullback (S.fromSpecStalk s)).obj X) := by
  refine ⟨NeronMappingProperty.stalk, fun H ↦
    mappingProperty_iff_existsUnique_hom.2 fun Y f hf v hv ↦ ?_⟩
  have : Smooth f := hf
  obtain ⟨g, hg, hgv⟩ := exists_pullback_fst_comp_eq_of_forall_exists_opens f X.hom v
    fun y ↦ NeronMappingProperty.exists_opens_hom_of_stalk (H (f y)) f v hv rfl
  exact ⟨g, ⟨hg, hgv⟩, fun h ⟨hh, hhv⟩ ↦
    ext_of_pullback_fst_comp_eq f X.hom hh hg (hhv.trans hgv.symm)⟩

end Stalk

namespace NeronModel

variable {S : Scheme.{u}} [IsIntegral S] {A : Over (Spec S.functionField)}

/-- The fibre of the localization of a Néron model at a point `s` over the generic point is the
marked fibre. -/
theorem isPullback_localize (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    IsPullback (pullback.lift M.genericι (A.hom ≫ genericToStalk s) (by
        rw [M.genericι_comp_hom, Category.assoc, genericToStalk_fromSpecStalk])) A.hom
      (pullback.snd M.model.hom (S.fromSpecStalk s)) (genericToStalk s) := by
  refine .of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback M.model.hom (S.fromSpecStalk s))
  rw [pullback.lift_fst, genericToStalk_fromSpecStalk]
  exact M.isPullback_genericι

variable [IsLocallyNoetherian S]

/-- The localization of a Néron model `M` over `S` at a point `s`: the base change
`M.model ×_S Spec 𝒪_{S,s}`, as a Néron model of the same generic fibre `A` over `Spec 𝒪_{S,s}`. The
body is exposed so that `(M.localize s).model` is definitionally
`(Over.pullback (S.fromSpecStalk s)).obj M.model`. -/
@[expose]
def localize (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    NeronModel (genericToStalk s) A :=
  .ofIsPullback (M.isPullback_localize s) (NeronMappingProperty.stalk M.mappingProperty s)

@[simp]
theorem localize_model (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).model = (Over.pullback (S.fromSpecStalk s)).obj M.model :=
  (rfl)

/-- The marked fibre map of the localization, followed by the projection to the total space of `M`,
is the marked fibre map of `M`. -/
@[simp]
theorem localize_genericι_comp_fst (M : NeronModel (S.fromSpecStalk (genericPoint S)) A) (s : S) :
    (M.localize s).genericι ≫ pullback.fst M.model.hom (S.fromSpecStalk s) = M.genericι :=
  (congrArg (· ≫ pullback.fst M.model.hom (S.fromSpecStalk s))
    (Model.ofIsPullback_genericι (M.isPullback_localize s) _)).trans (pullback.lift_fst _ _ _)

end NeronModel

end Neron

end TauCeti.AlgebraicGeometry
