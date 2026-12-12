/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The sheaf of lifts along a first-order thickening

Let `f : X ⟶ S` be a morphism of schemes, `i : T ⟶ T'` a morphism with `T` and `T'` over `S`
through `a : T ⟶ X` and `h : T' ⟶ S`. Over an open `U` of `T'`, the lifts of `a` along `i` are the
morphisms `U ⟶ X` over `S` restricting to `a` on `i⁻¹(U)`
(`TauCeti.AlgebraicGeometry.ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)`). Restricting
lifts to smaller opens makes them a presheaf of sets on `T'`
(`TauCeti.AlgebraicGeometry.liftPresheaf i a f h`), and since morphisms of schemes glue along open
covers it is a sheaf (`TauCeti.AlgebraicGeometry.isSheaf_liftPresheaf`,
`TauCeti.AlgebraicGeometry.liftSheaf`). For `f` smooth and `i` a
first-order thickening, the sheaf of lifts has a section near every point of `T'`
(`TauCeti.AlgebraicGeometry.exists_thickeningLift_restrict`, whose lifts are exactly the
sections `(liftPresheaf i a f h).obj (op U)`), and by
`TauCeti.AlgebraicGeometry.ThickeningLift.instAddTorsor` its nonempty sets of sections are torsors
under derivations. This is the sheaf of lifts of Stacks, Lemma 37.9.5 (04FJ).

## Main definitions

* `TauCeti.AlgebraicGeometry.ThickeningLift.restrictLE`: restricting a lift over `U` to `V ≤ U`.
* `TauCeti.AlgebraicGeometry.liftPresheaf i a f h`: the presheaf of lifts on `T'`.
* `TauCeti.AlgebraicGeometry.liftSheaf i a f h`: the sheaf of lifts on `T'`.
* `TauCeti.AlgebraicGeometry.ThickeningLift.equivLiftPresheafObjTop`: global lifts are the
  sections of the lift presheaf over the top open.

## Main results

* `TauCeti.AlgebraicGeometry.isSheaf_liftPresheaf`: the presheaf of lifts is a sheaf.
* `TauCeti.AlgebraicGeometry.ThickeningLift.nonempty_and_subsingleton_of_locally_nonempty`:
  local existence and uniqueness on opens give a unique global lift.

## References

* [Stacks Project, Lemma 37.9.5](https://stacks.math.columbia.edu/tag/04FJ): the sheaf of lifts
  is a torsor.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {X S T T' : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X} {f : X ⟶ S} {h : T' ⟶ S}

namespace ThickeningLift

/-- Restricting a lift over an open `U` of `T'` to an open `V ≤ U`. -/
noncomputable def restrictLE {U V : T'.Opens} (hVU : V ≤ U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    ThickeningLift (i ∣_ V) ((i ⁻¹ᵁ V).ι ≫ a) f (V.ι ≫ h) where
  hom := T'.homOfLE hVU ≫ b.hom
  comp_hom := by
    rw [morphismRestrict_homOfLE_assoc i V U hVU, b.comp_hom, Scheme.homOfLE_ι_assoc]
  hom_comp := by rw [Category.assoc, b.hom_comp, Scheme.homOfLE_ι_assoc]

/-- The restriction of a lift is its composite with the inclusion of opens. -/
@[simp]
theorem restrictLE_hom {U V : T'.Opens} (hVU : V ≤ U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    (restrictLE hVU b).hom = T'.homOfLE hVU ≫ b.hom := by
  rw [restrictLE]

/-- On sections, the restriction of a lift `b` over `U` to `V ≤ U` is `b` followed by restriction
along the inclusion of `V` into `U`. -/
theorem restrictLE_hom_appLE {U V : T'.Opens} (hVU : V ≤ U)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) {W : X.Opens}
    {U'' : V.toScheme.Opens} (e : U'' ≤ (restrictLE hVU b).hom ⁻¹ᵁ W)
    (e' : T'.homOfLE hVU ''ᵁ U'' ≤ b.hom ⁻¹ᵁ W) (x : Γ(X, W)) :
    (restrictLE hVU b).hom.appLE W U'' e x = (T'.homOfLE hVU).appLE _ U''
      ((T'.homOfLE hVU).preimage_image_eq U'').ge (b.hom.appLE W _ e' x) := by
  rw [Scheme.Hom.congr_appLE _ (restrictLE_hom hVU b) W U'' e (by rw [← restrictLE_hom]; exact e),
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- Restricting a lift to the same open does nothing. -/
@[simp]
theorem restrictLE_rfl {U : T'.Opens}
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    restrictLE le_rfl b = b := by
  ext1
  simp

/-- Restricting a lift twice is restricting it once. -/
@[simp]
theorem restrictLE_restrictLE {U V W : T'.Opens} (hVU : V ≤ U) (hWV : W ≤ V)
    (b : ThickeningLift (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (U.ι ≫ h)) :
    restrictLE hWV (restrictLE hVU b) = restrictLE (hWV.trans hVU) b := by
  ext1
  simp

/-- Restricting a global lift to `U` and then to `V ≤ U` is restricting it to `V`. -/
@[simp]
theorem restrictLE_restrict {U V : T'.Opens} (hVU : V ≤ U) (b : ThickeningLift i a f h) :
    restrictLE hVU (b.restrict U) = b.restrict V := by
  ext1
  simp

end ThickeningLift

variable (i a f h) in
/-- The **presheaf of lifts** on `T'`: over an open `U`, the lifts of `a` restricted to `i⁻¹(U)`
along `i ∣_ U`, over `h` restricted to `U`, with restriction of lifts to smaller opens. -/
noncomputable abbrev liftPresheaf : TopCat.Presheaf (Type u) T'.carrier where
  obj U := ThickeningLift (i ∣_ U.unop) ((i ⁻¹ᵁ U.unop).ι ≫ a) f (Scheme.Opens.ι U.unop ≫ h)
  map g := ↾ThickeningLift.restrictLE g.unop.le
  map_id U := by
    ext b
    exact congrArg ThickeningLift.hom (ThickeningLift.restrictLE_rfl b)
  map_comp g g' := by
    ext b
    exact congrArg ThickeningLift.hom
      (ThickeningLift.restrictLE_restrictLE g.unop.le g'.unop.le b).symm

/-- The restriction maps of the presheaf of lifts precompose with the inclusion of opens. -/
theorem liftPresheaf_map_hom {U V : T'.Opensᵒᵖ} (g : U ⟶ V) (b : (liftPresheaf i a f h).obj U) :
    ((liftPresheaf i a f h).map g b).hom = T'.homOfLE g.unop.le ≫ b.hom :=
  ThickeningLift.restrictLE_hom _ b

variable (i a f h) in
/-- **The presheaf of lifts is a sheaf**: lifts over the members of an open cover that agree on
the overlaps glue uniquely, since morphisms of schemes glue along open covers. -/
theorem isSheaf_liftPresheaf : (liftPresheaf i a f h).IsSheaf := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U sf hsf ↦ ?_
  let 𝒰 := Scheme.Opens.iSupOpenCover U
  have compat : ∀ k l, pullback.fst (𝒰.f k) (𝒰.f l) ≫ (sf k).hom =
      pullback.snd (𝒰.f k) (𝒰.f l) ≫ (sf l).hom := fun (k l : ι) ↦ by
    have hP := isPullback_opens_inf_le (le_iSup U k) (le_iSup U l)
    have e := congrArg ThickeningLift.hom (hsf k l)
    rw [liftPresheaf_map_hom, liftPresheaf_map_hom] at e
    dsimp only [𝒰, Scheme.Opens.iSupOpenCover]
    simp only [← hP.isoPullback_inv_fst, ← hP.isoPullback_inv_snd, Category.assoc, e]
  -- Gluing the lifts on the members of the cover gives a lift on `⨆ U`.
  let g := 𝒰.glueMorphisms (fun k ↦ (sf k).hom) compat
  have hg : ∀ k, T'.homOfLE (le_iSup U k) ≫ g = (sf k).hom := 𝒰.ι_glueMorphisms _ compat
  have comp_hom : i ∣_ (⨆ k, U k) ≫ g = (i ⁻¹ᵁ ⨆ k, U k).ι ≫ a := by
    have H (k : ι) : pullback.fst (i ∣_ ⨆ k, U k) (T'.homOfLE (le_iSup U k)) ≫ i ∣_ (⨆ k, U k) ≫ g =
        pullback.fst (i ∣_ ⨆ k, U k) (T'.homOfLE (le_iSup U k)) ≫ (i ⁻¹ᵁ ⨆ k, U k).ι ≫ a := by
      -- `i⁻¹(U k)` is the pullback of `i ∣_ ⨆ U` along `U k ⟶ ⨆ U`.
      have hP := i.isPullback_morphismRestrict_homOfLE (le_iSup U k)
      simp only [← hP.isoPullback_inv_fst, Category.assoc, reassoc_of% hP.w, hg, (sf k).comp_hom,
        Scheme.homOfLE_ι_assoc]
    -- The cover maps of `𝒰.pullback₁ (i ∣_ ⨆ U)` are the projections `pullback.fst` of `H` by
    -- definition. The `simps` lemmas of `pullback₁` cannot rewrite them, since the index type of
    -- the pulled-back cover is not reducibly `ι`.
    exact Scheme.Cover.hom_ext (𝒰.pullback₁ (i ∣_ (⨆ k, U k))) _ _ H
  have hom_comp : g ≫ f = Scheme.Opens.ι (⨆ k, U k) ≫ h :=
    𝒰.hom_ext _ _ fun (k : ι) ↦ by
      dsimp only [𝒰, Scheme.Opens.iSupOpenCover]
      rw [reassoc_of% hg, (sf k).hom_comp, Scheme.homOfLE_ι_assoc]
  refine ⟨⟨g, comp_hom, hom_comp⟩, fun k ↦ ThickeningLift.ext (hg k), fun s hs ↦ ?_⟩
  refine ThickeningLift.ext (𝒰.hom_ext _ _ fun (k : ι) ↦ ?_)
  dsimp only [𝒰, Scheme.Opens.iSupOpenCover]
  rw [hg]
  exact congrArg ThickeningLift.hom (hs k)

variable (i a f h) in
/-- The **sheaf of lifts** on `T'`: the presheaf of lifts `liftPresheaf i a f h`, which is a sheaf
by `isSheaf_liftPresheaf`. -/
noncomputable abbrev liftSheaf : TopCat.Sheaf (Type u) T'.carrier :=
  ⟨liftPresheaf i a f h, isSheaf_liftPresheaf i a f h⟩

/-- The underlying presheaf of the sheaf of lifts is the presheaf of lifts. -/
@[simp]
theorem liftSheaf_obj : (liftSheaf i a f h).obj = liftPresheaf i a f h := by
  rw [liftSheaf]

private noncomputable def liftOfObjTop
    (b : (liftPresheaf i a f h).obj (Opposite.op ⊤)) : ThickeningLift i a f h := by
  have hi : IsIso (i ⁻¹ᵁ (⊤ : T'.Opens)).ι := by
    rw [Scheme.Hom.preimage_top, ← Scheme.topIso_hom]
    infer_instance
  have e : ((i ⁻¹ᵁ (⊤ : T'.Opens)).ι ≫ i) ≫ T'.topIso.inv = i ∣_ ⊤ := by
    apply (cancel_mono T'.topIso.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.topIso_hom, morphismRestrict_ι]
  refine ⟨T'.topIso.inv ≫ b.hom, ?_, ?_⟩
  · rw [← cancel_epi (i ⁻¹ᵁ (⊤ : T'.Opens)).ι, ← Category.assoc, ← Category.assoc, e]
    exact b.comp_hom
  · rw [Category.assoc, b.hom_comp, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]

/-- Global lifts are equivalent to sections of the lift presheaf over the top open. -/
noncomputable def ThickeningLift.equivLiftPresheafObjTop :
    ThickeningLift i a f h ≃ (liftPresheaf i a f h).obj (Opposite.op ⊤) where
  toFun b := b.restrict ⊤
  invFun := liftOfObjTop
  left_inv b := ThickeningLift.ext (by
    -- The underlying morphism is the restriction precomposed with the inverse top isomorphism.
    dsimp only [liftOfObjTop]
    rw [ThickeningLift.restrict_hom, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc])
  right_inv b := ThickeningLift.ext (by
    rw [ThickeningLift.restrict_hom]
    dsimp only [liftOfObjTop]
    simp only [← Scheme.topIso_hom, Iso.hom_inv_id_assoc])

/-- The forward equivalence restricts the global lift to the top open. -/
@[simp↓]
theorem ThickeningLift.equivLiftPresheafObjTop_apply_hom (b : ThickeningLift i a f h) :
    (equivLiftPresheafObjTop b).hom = (⊤ : T'.Opens).ι ≫ b.hom :=
  b.restrict_hom ⊤

/-- The inverse equivalence identifies the scheme with its top open. -/
@[simp↓]
theorem ThickeningLift.equivLiftPresheafObjTop_symm_apply_hom
    (b : (liftPresheaf i a f h).obj (Opposite.op ⊤)) :
    (equivLiftPresheafObjTop.symm b).hom = T'.topIso.inv ≫ b.hom := by
  -- The inverse is defined by precomposing with `T'.topIso.inv`.
  rfl

/-- If lifts exist near every point and are unique on each open, there is a unique global lift. -/
theorem ThickeningLift.nonempty_and_subsingleton_of_locally_nonempty
    (hloc : ∀ t : T', ∃ U : T'.Opens, t ∈ U ∧ Nonempty ((liftPresheaf i a f h).obj (Opposite.op U)))
    (hsub : ∀ U : T'.Opens, Subsingleton ((liftPresheaf i a f h).obj (Opposite.op U))) :
    Nonempty (ThickeningLift i a f h) ∧ Subsingleton (ThickeningLift i a f h) := by
  classical
  choose U hU b using hloc
  have htop : (⊤ : T'.Opens) ≤ ⨆ t, U t := fun t _ ↦ Opens.mem_iSup.mpr ⟨t, hU t⟩
  have hglue := (liftSheaf i a f h).existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) htop
  rw [liftSheaf_obj] at hglue
  obtain ⟨l, -, -⟩ := hglue (fun t ↦ Classical.choice (b t))
    (fun s t ↦ (hsub (U s ⊓ U t)).elim _ _)
  let e := equivLiftPresheafObjTop (i := i) (a := a) (f := f) (h := h)
  exact ⟨⟨e.symm l⟩, ⟨fun x y ↦ e.injective ((hsub ⊤).elim (e x) (e y))⟩⟩

end TauCeti.AlgebraicGeometry
