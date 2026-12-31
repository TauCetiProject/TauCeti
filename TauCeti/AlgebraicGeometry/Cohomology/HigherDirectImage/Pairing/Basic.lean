/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Desc
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# The pairing of direct images with higher direct images

Let `f : X ⟶ Y` be a morphism of schemes and `φ : M ⊗ N ⟶ K` a pairing of modules on `X`. This file
constructs the pairing

`f_* M ⊗ R^q f_* N ⟶ R^q f_* K`

(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePairing`). A section `s` of `M` over `f⁻¹ V` gives a
morphism `N ⟶ K` over `f⁻¹ V`, and `s ⊗ x` is sent to the image of `x` under the map that this
morphism induces on `R^q f_*` over `V`.

## Main results

* `CommSq.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight`
  computes the pairing on sections, when the source of the square maps into `f⁻¹ V`.
  It determines the pairing by
  `tensor_higherDirectImage_hom_ext_of_restrict_of_isAffineOpen` in `BaseChange.Tensor`.
* `AlgebraicGeometry.Scheme.Hom.higherDirectImagePairing_comp_map`,
  `map_whiskerRight_comp_higherDirectImagePairing` and
  `whiskerLeft_map_comp_higherDirectImagePairing`
  give naturality in the three modules.

## References

* The Stacks Project, Remark 20.28.7, Tag 0B68, for the relative cup product on a morphism of ringed
  spaces.
* The construction and naturality proofs are adapted from Richard Eager's unpublished Lean
  formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite TensorProduct TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.Hom

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y)

section Local

variable {f} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

variable (f) in
/-- The product `s · x` of a section `s` of `M` over `f⁻¹ V` and a section `x` of `R^q f_* N` over
`V`, under a pairing `φ : M ⊗ N ⟶ K`: the image of `x` under multiplication by `s` over `V`. -/
private def pairingSections (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K) (V : Y.Opens)
    (s : Γ(M, f ⁻¹ᵁ V)) :
    Γ((f.higherDirectImage q).obj N, V) →ₗ[Γ(Y, V)] Γ((f.higherDirectImage q).obj K, V) :=
  let β := higherDirectImageBaseChangeTranspose (isPullback_morphismRestrict f V).flip.w q
  let e := LinearEquiv.ofBijective ((β.app K).appₗ V)
    (by
      rw [Scheme.Modules.Hom.coe_appₗ]
      exact bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict f V q K le_rfl)
  e.symm.toLinearMap.comp ((β.app N ≫ (pushforward V.ι).map
    (((f ∣_ V).higherDirectImage q).map ((f ⁻¹ᵁ V).ι.sectionMulLE φ (by simp) s))).appₗ V)

/-- Base change to `V` recovers the action defining the product. -/
private lemma transpose_app_pairingSections_morphismRestrict (q : ℕ) {M N K : X.Modules}
    (φ : M ⊗ N ⟶ K) {V : Y.Opens} (s : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose
        (isPullback_morphismRestrict f V).flip.w q).app K).app V (f.pairingSections q φ V s x) =
      (((f ∣_ V).higherDirectImage q).map ((f ⁻¹ᵁ V).ι.sectionMulLE φ (by simp) s)).app
        (V.ι ⁻¹ᵁ V) (((higherDirectImageBaseChangeTranspose
          (isPullback_morphismRestrict f V).flip.w q).app N).app V x) := by
  unfold pairingSections
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  -- The transpose targets sections of the pushforward, whose underlying group is
  -- the group of sections over the preimage. Use the linear evaluation to cancel its inverse.
  erw [← Scheme.Modules.Hom.appₗ_apply, LinearEquiv.apply_ofBijective_symm_apply]
  rw [Scheme.Modules.Hom.appₗ_apply, Scheme.Modules.Hom.comp_app_apply]
  exact ConcreteCategory.congr_hom (pushforward_map_app V.ι _ V) _

/-- **The product after base change.** If `g : Y' ⟶ Y` factors through `V`, the base change of
`s · x` is the image of the base change of `x` under multiplication by `s`. -/
private lemma transpose_app_pairingSections_of_le (w : CommSq g' f' f g) (q : ℕ) {M N K : X.Modules}
    (φ : M ⊗ N ⟶ K) {V : Y.Opens} (hV : ⊤ ≤ g ⁻¹ᵁ V)
    (s : Γ(M, f ⁻¹ᵁ V)) (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose w.w q).app K).app V (f.pairingSections q φ V s x) =
      ((f'.higherDirectImage q).map (g'.sectionMulLE φ
        ((f'.preimage_top.ge.trans (f'.preimage_mono hV)).trans
          (preimage_preimage_eq_of_comp_eq w.w V).le) s)).app (g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w.w q).app N).app V x) := by
  obtain ⟨k, rfl, -⟩ := g.existsUnique_comp_ι_eq_of_preimage_eq_top (U := V) (top_unique hV)
  have w₀ := (isPullback_morphismRestrict f V).flip
  obtain ⟨k', hk', rfl⟩ : ∃ k', k' ≫ f ∣_ V = f' ≫ k ∧ k' ≫ (f ⁻¹ᵁ V).ι = g' :=
    ⟨w₀.lift g' (f' ≫ k) (by simpa only [Category.assoc] using w.w),
      w₀.lift_snd _ _ _, w₀.lift_fst _ _ _⟩
  let w₂ : CommSq k' f' (f ∣_ V) k := ⟨hk'⟩
  refine (w₀.toCommSq.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply
    w₂ q K V _).trans ?_
  rw [transpose_app_pairingSections_morphismRestrict]
  exact w₀.toCommSq.higherDirectImageBaseChangeTranspose_horiz_comp_sectionMulLE
    w₂ q φ (U := f ⁻¹ᵁ V) (by simp) s x

/-- When `g'` lands in `f⁻¹ V`, the base change of the product is multiplication by the
pulled-back section on `X'`, evaluated over `g⁻¹ V`. -/
private lemma transpose_app_pairingSections (w : CommSq g' f' f g) (q : ℕ) {M N K : X.Modules}
    (φ : M ⊗ N ⟶ K) {V : Y.Opens} (hV : ⊤ ≤ g' ⁻¹ᵁ f ⁻¹ᵁ V)
    (s : Γ(M, f ⁻¹ᵁ V)) (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose w.w q).app K).app V (f.pairingSections q φ V s x) =
      ((f'.higherDirectImage q).map (g'.sectionMulLE φ hV s)).app (g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w.w q).app N).app V x) := by
  -- Restrict to the open on which the transpose is evaluated, then cancel the
  -- restriction comparison and the coefficient isomorphism of the pasted square.
  let U := g ⁻¹ᵁ V
  let w₂ := (isPullback_morphismRestrict f' U).flip.toCommSq
  apply (bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict f' U q
    ((pullback g').obj K) (V := U) le_rfl).1
  apply Scheme.Modules.Hom.app_injective_of_mono
    (((f' ∣_ U).higherDirectImage q).map ((pullbackComp (f' ⁻¹ᵁ U).ι g').hom.app K)) (U.ι ⁻¹ᵁ U)
  refine (w.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply w₂ q K V _).symm.trans ?_
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  exact (transpose_app_pairingSections_of_le (w₂.horiz_comp w) q φ (V := V) hU s x).trans
    (w.higherDirectImageBaseChangeTranspose_horiz_comp_sectionMulLE w₂ q φ hV s x).symm

/-- A section of `R^q f_* K` over `V` is the product `s · x` if their base changes to `V` agree. -/
private lemma eq_pairingSections_of_transpose_app (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K)
    {V : Y.Opens} (s : Γ(M, f ⁻¹ᵁ V)) (x : Γ((f.higherDirectImage q).obj N, V))
    (y : Γ((f.higherDirectImage q).obj K, V))
    (h : ((higherDirectImageBaseChangeTranspose
        (isPullback_morphismRestrict f V).flip.w q).app K).app V y =
      (((f ∣_ V).higherDirectImage q).map ((f ⁻¹ᵁ V).ι.sectionMulLE φ (by simp) s)).app
        (V.ι ⁻¹ᵁ V) (((higherDirectImageBaseChangeTranspose
          (isPullback_morphismRestrict f V).flip.w q).app N).app V x)) :
    y = f.pairingSections q φ V s x := by
  apply (bijective_higherDirectImageBaseChangeTranspose_app_app_morphismRestrict f V q K le_rfl).1
  exact h.trans (transpose_app_pairingSections_morphismRestrict q φ s x).symm

/-- Over `W ≤ V`, the transpose to `W` detects the product of the restriction of `s` with `x`. -/
private lemma eq_pairingSections (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K) {V W : Y.Opens}
    (i : W ⟶ V) (s : Γ(M, f ⁻¹ᵁ V)) (x : Γ((f.higherDirectImage q).obj N, W))
    (y : Γ((f.higherDirectImage q).obj K, W))
    (h : ((higherDirectImageBaseChangeTranspose
        (isPullback_morphismRestrict f W).flip.w q).app K).app W y =
      (((f ∣_ W).higherDirectImage q).map ((f ⁻¹ᵁ W).ι.sectionMulLE
        (U := f ⁻¹ᵁ V) φ (fun z _ ↦ f.preimage_mono i.le z.property) s)).app (W.ι ⁻¹ᵁ W)
        (((higherDirectImageBaseChangeTranspose
          (isPullback_morphismRestrict f W).flip.w q).app N).app W x)) :
    y = f.pairingSections q φ W (((pushforward f).obj M).presheaf.map i.op s) x := by
  apply eq_pairingSections_of_transpose_app
  refine h.trans (congrArg (fun t ↦ (((f ∣_ W).higherDirectImage q).map t).app (W.ι ⁻¹ᵁ W) _) ?_)
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  exact (sectionMulLE_map (f ⁻¹ᵁ W).ι φ ((TopologicalSpace.Opens.map f.base).map i)
    (W := f ⁻¹ᵁ W) (by simp) s).symm

variable (f) (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K) {V : Y.Opens}

private lemma pairingSections_add_left (s t : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) : f.pairingSections q φ V (s + t) x =
      f.pairingSections q φ V s x + f.pairingSections q φ V t x := by
  let := (Scheme.Modules.pushforward (f ∣_ V)).additive_of_preserves_binary_products
  symm
  apply eq_pairingSections_of_transpose_app
  have h (s) := transpose_app_pairingSections_morphismRestrict (f := f) q φ (V := V) s x
  refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (h s) (h t)).trans ?_)
  rw [sectionMulLE_add, Functor.map_add]
  rw [Scheme.Modules.Hom.add_app]
  exact (AddCommGrpCat.hom_add_apply _ _ _).symm

private lemma pairingSections_smul_left (r : Γ(Y, V)) (s : Γ((pushforward f).obj M, V))
    (x : Γ((f.higherDirectImage q).obj N, V)) : f.pairingSections q φ V (r • s) x =
      r • f.pairingSections q φ V s x := by
  rw [pushforward_obj_smul f M r s]
  symm
  apply eq_pairingSections_of_transpose_app
  have h := transpose_app_pairingSections_morphismRestrict (f := f) q φ (V := V) s x
  refine (Modules.Hom.app_smul _ r _).trans ((congrArg (r • ·) h).trans ?_)
  refine (pushforward_obj_smul V.ι _ r _).trans (Eq.symm ?_)
  have hr : (f ⁻¹ᵁ V).ι.appLE (f ⁻¹ᵁ V) ⊤ (by simp) (f.app V r) =
      (f ∣_ V).appTop (V.ι.appLE V ⊤ (by simp) r) := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_appLE_of_comp_eq (a := (f ⁻¹ᵁ V).ι) (b := f) rfl (W := ⊤) le_rfl
      (by simp) (by simp) r).trans
        (Scheme.Hom.appTop_appLE_of_comp_eq (morphismRestrict_ι f V) (by simp) (by simp) r).symm
  have hr' : V.toScheme.presheaf.map (V.ι ⁻¹ᵁ V).leTop.op (V.ι.appLE V ⊤ (by simp) r) =
      V.ι.app V r := by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE]
  rw [sectionMulLE_smul, hr, Functor.map_comp, higherDirectImage_map_globalSectionsSmul]
  refine (Scheme.Modules.Hom.comp_app_apply _ _ _).trans ?_
  rw [globalSectionsSmul_app_apply, hr']

private lemma presheaf_map_pairingSections {W : Y.Opens} (i : W ⟶ V) (s : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((f.higherDirectImage q).obj K).presheaf.map i.op (f.pairingSections q φ V s x) =
      f.pairingSections q φ W (((pushforward f).obj M).presheaf.map i.op s)
        (((f.higherDirectImage q).obj N).presheaf.map i.op x) := by
  let w := (isPullback_morphismRestrict f W).flip.toCommSq
  apply eq_pairingSections
  have h := transpose_app_pairingSections w q φ (V := V)
    (fun z _ ↦ f.preimage_mono i.le z.property) s x
  have hK := Scheme.Modules.Hom.naturality_apply
    ((higherDirectImageBaseChangeTranspose w.w q).app K) i (f.pairingSections q φ V s x)
  have hN := Scheme.Modules.Hom.naturality_apply
    ((higherDirectImageBaseChangeTranspose w.w q).app N) i x
  have hmap (A : X.Modules) := ConcreteCategory.congr_hom
    (Scheme.Modules.pushforward_obj_presheaf_map W.ι (M :=
      ((f ∣_ W).higherDirectImage q).obj ((pullback (f ⁻¹ᵁ W).ι).obj A)) i)
  replace hK := hK.trans (hmap K _)
  replace hN := hN.trans (hmap N _)
  refine hK.trans ((congrArg _ h).trans (Eq.trans ?_ (congrArg _ hN.symm)))
  exact (Scheme.Modules.Hom.naturality_apply (((f ∣_ W).higherDirectImage q).map
    ((f ⁻¹ᵁ W).ι.sectionMulLE (U := f ⁻¹ᵁ V) φ (fun z _ ↦ f.preimage_mono i.le z.property) s))
    ((TopologicalSpace.Opens.map W.ι.base).map i) _).symm

end Local

section Pairing

variable (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K)

/-- The linear map on each sectionwise tensor product. -/
private def pairingSectionsLinear (V : Y.Opensᵒᵖ) :
    MonoidalCategory.tensorObj (C := ModuleCat (Y.sheaf.obj.obj V))
      (((pushforward f).obj M).val.obj V) (((f.higherDirectImage q).obj N).val.obj V) ⟶
      ((f.higherDirectImage q).obj K).val.obj V :=
  ModuleCat.MonoidalCategory.tensorLift (R := Y.sheaf.obj.obj V)
    (M₁ := ((pushforward f).obj M).val.obj V) (M₂ := ((f.higherDirectImage q).obj N).val.obj V)
    (M₃ := ((f.higherDirectImage q).obj K).val.obj V)
    (fun s x ↦ f.pairingSections q φ V.unop s x)
    (f.pairingSections_add_left q φ) (f.pairingSections_smul_left q φ)
    (fun s ↦ map_add (f.pairingSections q φ V.unop s))
    (fun r s ↦ (f.pairingSections q φ V.unop s).map_smul (show Γ(Y, V.unop) from r))

private lemma pairingSectionsLinear_tmul (V : Y.Opensᵒᵖ) (s : Γ(M, f ⁻¹ᵁ V.unop))
    (x : Γ((f.higherDirectImage q).obj N, V.unop)) :
    f.pairingSectionsLinear q φ V (s ⊗ₜ x) =
      f.pairingSections q φ V.unop s x := by
  unfold pairingSectionsLinear
  -- The sections of the pushforward are the sections over the preimage in the tensor lift.
  erw [ModuleCat.MonoidalCategory.tensorLift_tmul (R := Y.sheaf.obj.obj V)]

/-- `(s, x) ↦ s · x`, as a morphism from the sectionwise tensor product. -/
private def higherDirectImagePairingPresheaf :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := Y.sheaf.obj)
      ((pushforward f).obj M).val ((f.higherDirectImage q).obj N).val ⟶
        ((f.higherDirectImage q).obj K).val where
  app := f.pairingSectionsLinear q φ
  naturality {V W} i := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun s x ↦ ?_
    have ht := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (R := Y.sheaf.obj)
      (M₁ := ((pushforward f).obj M).val) (M₂ := ((f.higherDirectImage q).obj N).val) i s x
    -- The component at W enters the composite via restriction of scalars to V.
    -- To match ModuleCat.comp_apply under ModuleCat.Hom.hom, rw would need to identify
    -- Y.Modules with SheafOfModules Y.ringCatSheaf when taking the underlying presheaf.
    erw [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply, ModuleCat.comp_apply]
    refine (congrArg (f.pairingSectionsLinear q φ W).hom ht).trans ?_
    refine (f.pairingSectionsLinear_tmul q φ W _ _).trans ?_
    -- The underlying presheaf records the same restriction maps as additive maps.
    have hn := f.presheaf_map_pairingSections q φ i.unop s x
    erw [PresheafOfModules.presheaf_map_apply_coe, PresheafOfModules.presheaf_map_apply_coe,
      PresheafOfModules.presheaf_map_apply_coe] at hn
    exact hn.symm.trans
      (congrArg (((f.higherDirectImage q).obj K).val.map i).hom
        (f.pairingSectionsLinear_tmul q φ V s x).symm)

/-- **The pairing on direct images.** A pairing `φ : M ⊗ N ⟶ K` of modules on `X` gives
`f_* M ⊗ R^q f_* N ⟶ R^q f_* K` for a morphism `f : X ⟶ Y`. For a section `s` of `M` over `f⁻¹ V`,
it sends `s ⊗ x` to the image of `x` under multiplication by `s`, which is a morphism `N ⟶ K` over
`f⁻¹ V`. -/
def higherDirectImagePairing :
    (pushforward f).obj M ⊗ (f.higherDirectImage q).obj N ⟶ (f.higherDirectImage q).obj K :=
  TauCeti.SheafOfModules.tensorDesc (R := Y.sheaf) (f.higherDirectImagePairingPresheaf q φ)

private lemma higherDirectImagePairing_app_tmulRight_eq (V : Y.Opens) (s : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) :
    (f.higherDirectImagePairing q φ).app V (tmulRight ((pushforward f).obj M) x s) =
      f.pairingSections q φ V s x := by
  have h := TauCeti.SheafOfModules.tensorDesc_val_app_forget_μ_app (R := Y.sheaf)
    (f.higherDirectImagePairingPresheaf q φ) (op V) (s ⊗ₜ x)
  have h₂ : tmulRight ((pushforward f).obj M) x s = (Functor.LaxMonoidal.μ
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) ((pushforward f).obj M)
        ((f.higherDirectImage q).obj N)).app (op V) (s ⊗ₜ x) :=
    tmulRight_apply ((pushforward f).obj M) x s
  have h₃ : (f.higherDirectImagePairingPresheaf q φ).app (op V) (s ⊗ₜ x) =
      f.pairingSections q φ V s x := by
    dsimp only [higherDirectImagePairingPresheaf]
    exact f.pairingSectionsLinear_tmul q φ (op V) s x
  rw [h₂, higherDirectImagePairing]
  refine (Scheme.Modules.Hom.app_apply _ V _).trans ?_
  exact h.trans h₃

end Pairing

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

open AlgebraicGeometry Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **The pairing on sections.** In a square over `g : Y' ⟶ Y`, let `V` be an open of `Y` that
contains the image of `X' ⟶ X ⟶ Y`, and `s` a section of `M` over `f⁻¹ V`. The base change of
`s · x` is the image of the base change of `x` under multiplication by `s`. For the restriction
square, this determines `s · x`. -/
lemma higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
    (w : CommSq g' f' f g) (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K) {V : Y.Opens}
    (hV : ⊤ ≤ g' ⁻¹ᵁ f ⁻¹ᵁ V) (s : Γ(M, f ⁻¹ᵁ V))
    (x : Γ((f.higherDirectImage q).obj N, V)) :
    ((higherDirectImageBaseChangeTranspose w.w q).app K).app V
        ((f.higherDirectImagePairing q φ).app V (tmulRight ((pushforward f).obj M) x s)) =
      ((f'.higherDirectImage q).map (g'.sectionMulLE φ hV s)).app (g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w.w q).app N).app V x) := by
  rw [higherDirectImagePairing_app_tmulRight_eq]
  exact transpose_app_pairingSections w q φ hV s x

end CategoryTheory.CommSq

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) {M N K : X.Modules} (φ : M ⊗ N ⟶ K)

/-- The pairing is natural in its target. -/
@[reassoc]
lemma higherDirectImagePairing_comp_map {K' : X.Modules} (k : K ⟶ K') :
    f.higherDirectImagePairing q φ ≫ (f.higherDirectImage q).map k =
      f.higherDirectImagePairing q (φ ≫ k) := by
  refine f.tensor_higherDirectImage_hom_ext_of_restrict_of_isAffineOpen fun V _ s x ↦ ?_
  let w := (isPullback_morphismRestrict f V).flip.toCommSq
  refine (congrArg _ (Scheme.Modules.Hom.comp_app_apply _ _ _)).trans ?_
  refine (w.higherDirectImageBaseChangeTranspose_app_app_map q k _).trans ?_
  refine (congrArg _
    (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
      q φ (V := V) (by simp) s x)).trans ?_
  refine Eq.trans ?_
    (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
      q (φ ≫ k) (V := V) (by simp) s x).symm
  have e := congrArg ((f ∣_ V).higherDirectImage q).map
    (sectionMulLE_comp (f ⁻¹ᵁ V).ι φ (U := f ⁻¹ᵁ V) (by simp) s k)
  rw [Functor.map_comp] at e
  exact (Scheme.Modules.Hom.comp_app_apply _ _ _).symm.trans
    (congrArg (fun a ↦ Scheme.Modules.Hom.app a (V.ι ⁻¹ᵁ V) _) e)

/-- The pairing is natural in its first factor. -/
@[reassoc]
lemma map_whiskerRight_comp_higherDirectImagePairing {M' : X.Modules} (m : M' ⟶ M) :
    (pushforward f).map m ▷ (f.higherDirectImage q).obj N ≫ f.higherDirectImagePairing q φ =
      f.higherDirectImagePairing q (m ▷ N ≫ φ) := by
  refine f.tensor_higherDirectImage_hom_ext_of_restrict_of_isAffineOpen fun V _ s x ↦ ?_
  let w := (isPullback_morphismRestrict f V).flip.toCommSq
  have hs := ConcreteCategory.congr_hom (pushforward_map_app f m V) s
  have ht := (whiskerRight_app_tmulRight ((pushforward f).obj M')
    ((pushforward f).map m) x s).trans
    (congrArg (tmulRight _ x) hs)
  refine (congrArg _ ((Scheme.Modules.Hom.comp_app_apply _ _ _).trans (congrArg _ ht))).trans ?_
  refine (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
    q φ (V := V) (by simp) (m.app (f ⁻¹ᵁ V) s) x).trans ?_
  refine Eq.trans ?_
    (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
      q (m ▷ N ≫ φ) (V := V) (by simp) s x).symm
  have e := congrArg ((f ∣_ V).higherDirectImage q).map
    (sectionMulLE_hom_app (f ⁻¹ᵁ V).ι φ (U := f ⁻¹ᵁ V) (by simp) m s)
  exact congrArg (fun a ↦ Scheme.Modules.Hom.app a (V.ι ⁻¹ᵁ V) _) e

/-- The pairing is natural in its second factor. -/
@[reassoc]
lemma whiskerLeft_map_comp_higherDirectImagePairing {N' : X.Modules} (n : N' ⟶ N) :
    (pushforward f).obj M ◁ (f.higherDirectImage q).map n ≫ f.higherDirectImagePairing q φ =
      f.higherDirectImagePairing q (M ◁ n ≫ φ) := by
  refine f.tensor_higherDirectImage_hom_ext_of_restrict_of_isAffineOpen fun V _ s x ↦ ?_
  let w := (isPullback_morphismRestrict f V).flip.toCommSq
  refine (congrArg _ ((Scheme.Modules.Hom.comp_app_apply _ _ _).trans (congrArg _
    (whiskerLeft_app_tmulRight ((pushforward f).obj M) ((f.higherDirectImage q).map n)
      x s)))).trans ?_
  refine (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
    q φ (V := V) (by simp) s _).trans ?_
  refine (congrArg _ (w.higherDirectImageBaseChangeTranspose_app_app_map q n x)).trans ?_
  refine Eq.trans ?_
    (w.higherDirectImageBaseChangeTranspose_app_app_higherDirectImagePairing_tmulRight
      q (M ◁ n ≫ φ) (V := V) (by simp) s x).symm
  have e := congrArg ((f ∣_ V).higherDirectImage q).map
    (comp_sectionMulLE (f ⁻¹ᵁ V).ι φ (U := f ⁻¹ᵁ V) (by simp) s n)
  rw [Functor.map_comp] at e
  exact (Scheme.Modules.Hom.comp_app_apply _ _ _).symm.trans
    (congrArg (fun a ↦ Scheme.Modules.Hom.app a (V.ι ⁻¹ᵁ V) _) e)

end AlgebraicGeometry.Scheme.Hom
