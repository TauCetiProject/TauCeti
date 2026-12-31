/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Restrict

/-!
# Composition of base change maps for higher direct images

For squares of schemes placed side by side, the base change map for their composite
is the composite of the two base change maps, through the pullback composition
isomorphisms. When the second comparison is invertible, the composite comparison
is invertible exactly when the pullback of the first comparison is invertible.
A second cartesian square over a flat map gives this invertibility for a
quasi-compact quasi-separated morphism and quasi-coherent coefficients.

The comparisons for open restriction are invertible for arbitrary coefficients.
Thus the comparison for a square is invertible exactly when the comparisons
for the families restricted to an open cover of the new base are invertible.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules Scheme.Hom

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {X Y X' Y' X'' Y'' : Scheme.{u}}
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
  {g : Y' ⟶ Y} {g' : X' ⟶ X} {k : Y'' ⟶ Y'} {k' : X'' ⟶ X'}

private lemma cohomologyOnPullback_horiz_comp
    (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k)
    (q : ℕ) (M : X.Modules) (U : Y.Opens) (c : cohomologyOn M q (f ⁻¹ᵁ U)) :
    cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq (w₂.horiz_comp w₁).w U).le
        ((k' ≫ g').cohomologyOnPullback M q (f ⁻¹ᵁ U) c) =
      cohomologyOnMap ((pullbackComp k' g').hom.app M) q (f'' ⁻¹ᵁ k ⁻¹ᵁ g ⁻¹ᵁ U)
        (cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq w₂.w (g ⁻¹ᵁ U)).le
          (k'.cohomologyOnPullback _ q (f' ⁻¹ᵁ g ⁻¹ᵁ U)
            (cohomologyOnRes _ q (preimage_preimage_eq_of_comp_eq w₁.w U).le
              (g'.cohomologyOnPullback M q (f ⁻¹ᵁ U) c)))) := by
  rw [cohomologyOnPullback_comp]
  -- The inverse image by the composite is the iterated inverse image.
  change cohomologyOnRes _ q
      (show f'' ⁻¹ᵁ k ⁻¹ᵁ g ⁻¹ᵁ U ≤ k' ⁻¹ᵁ g' ⁻¹ᵁ f ⁻¹ᵁ U from
        (preimage_preimage_eq_of_comp_eq (w₂.horiz_comp w₁).w U).le)
      (cohomologyOnMap ((pullbackComp k' g').hom.app M) q _
        (k'.cohomologyOnPullback _ q _
          (g'.cohomologyOnPullback M q (f ⁻¹ᵁ U) c))) = _
  have h := ConcreteCategory.congr_hom
    (k'.cohomologyOnRes_comp_cohomologyOnPullback ((pullback g').obj M) q
      (preimage_preimage_eq_of_comp_eq w₁.w U).le)
    (g'.cohomologyOnPullback M q (f ⁻¹ᵁ U) c)
  simp only [ConcreteCategory.comp_apply] at h
  rw [← cohomologyOnMap_cohomologyOnRes, h]
  exact congrArg _ (cohomologyOnRes_comp_apply ((pullback k').obj ((pullback g').obj M)) q
    (preimage_preimage_eq_of_comp_eq w₂.w (g ⁻¹ᵁ U)).le
    (k'.preimage_mono (preimage_preimage_eq_of_comp_eq w₁.w U).le) _).symm

/-- The transpose of the higher direct image comparison for a composite square
is the succession of the transposed comparisons for its two squares. -/
lemma _root_.CategoryTheory.CommSq.higherDirectImageBaseChangeTranspose_horiz_comp
    (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k) (q : ℕ) (M : X.Modules) :
    (higherDirectImageBaseChangeTranspose (w₂.horiz_comp w₁).w q).app M =
      (higherDirectImageBaseChangeTranspose w₁.w q).app M ≫
        (pushforward g).map ((higherDirectImageBaseChangeTranspose w₂.w q).app
          ((pullback g').obj M) ≫ (pushforward k).map
            ((f''.higherDirectImage q).map ((pullbackComp k' g').hom.app M))) ≫
        (pushforwardComp k g).hom.app _ := by
  apply f.higherDirectImagePresheafToSheaf_hom_ext
  ext V x
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((f.higherDirectImagePresheafToPresheafIso M q).inv.app V)).surjective x
  let U : Y.Opens := V.unop
  let s : Γ((f.higherDirectImage q).obj M, U) :=
    ((f.higherDirectImagePresheafToSheaf q).app M).app (op U)
      ((f.higherDirectImagePresheafToPresheafIso M q).inv.app (op U) c)
  -- Extensionality evaluates the presheaf composite. Its first component is the
  -- sheafification unit applied to the class, and the second is the module morphism on sections.
  change ((higherDirectImageBaseChangeTranspose (w₂.horiz_comp w₁).w q).app M).app U s =
    (((higherDirectImageBaseChangeTranspose w₁.w q).app M ≫
      (pushforward g).map ((higherDirectImageBaseChangeTranspose w₂.w q).app
        ((pullback g').obj M) ≫ (pushforward k).map
          ((f''.higherDirectImage q).map ((pullbackComp k' g').hom.app M))) ≫
      (pushforwardComp k g).hom.app _).app U s)
  simp only [Scheme.Modules.Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app]
  -- The identity has source sections on `(k ≫ g) ⁻¹ᵁ U`, while the preceding
  -- map targets sections on `k ⁻¹ᵁ g ⁻¹ᵁ U`. Expose that identification first.
  change _ = ((_ ≫ _) ≫ 𝟙 Γ((f''.higherDirectImage q).obj
    ((pullback (k' ≫ g')).obj M), k ⁻¹ᵁ g ⁻¹ᵁ U)) s
  rw [Category.comp_id]
  -- Read the remaining composite pointwise, keeping the section groups of the
  -- twice-pushed-forward modules in their iterated-preimage presentation.
  change ((higherDirectImageBaseChangeTranspose (w₂.horiz_comp w₁).w q).app M).app U s =
    ((f''.higherDirectImage q).map ((pullbackComp k' g').hom.app M)).app (k ⁻¹ᵁ g ⁻¹ᵁ U)
      (((higherDirectImageBaseChangeTranspose w₂.w q).app ((pullback g').obj M)).app (g ⁻¹ᵁ U)
        (((higherDirectImageBaseChangeTranspose w₁.w q).app M).app U s))
  dsimp only [s]
  rw [higherDirectImageBaseChangeTranspose_app_app_presheafToSheaf,
    higherDirectImageBaseChangeTranspose_app_app_presheafToSheaf,
    higherDirectImageBaseChangeTranspose_app_app_presheafToSheaf]
  refine (congrArg (fun x ↦ ((f''.higherDirectImagePresheafToSheaf q).app _).app
    (op (k ⁻¹ᵁ g ⁻¹ᵁ U)) ((f''.higherDirectImagePresheafToPresheafIso _ q).inv.app
      (op (k ⁻¹ᵁ g ⁻¹ᵁ U)) x)) (cohomologyOnPullback_horiz_comp w₁ w₂ q M U c)).trans ?_
  rw [higherDirectImagePresheafToPresheafIso_inv_app_cohomologyOnMap]
  exact (f''.higherDirectImage_map_app_presheafToSheaf
    ((pullbackComp k' g').hom.app M) q (k ⁻¹ᵁ g ⁻¹ᵁ U) _).symm

-- Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
/-- On sections, the transposed comparison for a composite square is the succession of the
transposed comparisons for its two squares followed by the map on higher direct images induced
by the coefficient isomorphism `(pullbackComp k' g').hom.app M`. -/
lemma _root_.CategoryTheory.CommSq.higherDirectImageBaseChangeTranspose_horiz_comp_app_app_apply
    (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k) (q : ℕ) (M : X.Modules) (V : Y.Opens)
    (x : Γ((f.higherDirectImage q).obj M, V)) :
    ((higherDirectImageBaseChangeTranspose (w₂.horiz_comp w₁).w q).app M).app V x =
      ((f''.higherDirectImage q).map ((pullbackComp k' g').hom.app M)).app (k ⁻¹ᵁ g ⁻¹ᵁ V)
        (((higherDirectImageBaseChangeTranspose w₂.w q).app ((pullback g').obj M)).app (g ⁻¹ᵁ V)
          (((higherDirectImageBaseChangeTranspose w₁.w q).app M).app V x)) := by
  rw [w₁.higherDirectImageBaseChangeTranspose_horiz_comp w₂ q M, Functor.map_comp]
  simp only [Scheme.Modules.Hom.comp_app_apply, pushforwardComp_hom_app_app,
    pushforward_map_app]
  exact ConcreteCategory.id_apply _

/-- The higher direct image base change map for the composite of two squares
is the composite of their base change maps, through the composition
isomorphisms for pullback. -/
lemma _root_.CategoryTheory.CommSq.higherDirectImageBaseChange_horiz_comp
    (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k) (q : ℕ) (M : X.Modules) :
    (higherDirectImageBaseChange (w₂.horiz_comp w₁).w q).app M =
      (pullbackComp k g).inv.app _ ≫
        (pullback k).map ((higherDirectImageBaseChange w₁.w q).app M) ≫
        (higherDirectImageBaseChange w₂.w q).app ((pullback g').obj M) ≫
        (f''.higherDirectImage q).map ((pullbackComp k' g').hom.app M) := by
  apply ((pullbackPushforwardAdjunction (k ≫ g)).homEquiv _ _).injective
  simp only [Functor.comp_obj]
  rw [homEquiv_higherDirectImageBaseChange_app,
    w₁.higherDirectImageBaseChangeTranspose_horiz_comp w₂ q M,
    pullbackPushforwardAdjunction_homEquiv_comp]
  simp only [Functor.comp_obj, Category.assoc]
  rw [homEquiv_higherDirectImageBaseChange_app w₁.w q M,
    homEquiv_higherDirectImageBaseChange_app w₂.w q ((pullback g').obj M)]

/-- For two commutative squares whose second comparison is invertible, the comparison
for the composite is invertible exactly when the pullback of the first comparison is. -/
lemma _root_.CategoryTheory.CommSq.isIso_higherDirectImageBaseChange_app_horiz_comp_iff
    (w₁ : CommSq g' f' f g) (w₂ : CommSq k' f'' f' k) (q : ℕ) (M : X.Modules)
    [IsIso ((higherDirectImageBaseChange w₂.w q).app ((pullback g').obj M))] :
    IsIso ((higherDirectImageBaseChange (w₂.horiz_comp w₁).w q).app M) ↔
      IsIso ((pullback k).map ((higherDirectImageBaseChange w₁.w q).app M)) := by
  rw [w₁.higherDirectImageBaseChange_horiz_comp w₂]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

/-- The pasting criterion for a second cartesian square over a flat base morphism. -/
lemma _root_.CategoryTheory.CommSq.isIso_higherDirectImageBaseChange_app_horiz_comp_iff_of_flat
    (w : CommSq g' f' f g) (H : IsPullback k' f'' f' k)
    [QuasiCompact f'] [QuasiSeparated f'] [Flat k] (q : ℕ) (M : X.Modules)
    [((pullback g').obj M).IsQuasicoherent] :
    IsIso ((higherDirectImageBaseChange (H.toCommSq.horiz_comp w).w q).app M) ↔
      IsIso ((pullback k).map ((higherDirectImageBaseChange w.w q).app M)) := by
  have := H.isIso_higherDirectImageBaseChange_app q ((pullback g').obj M)
  exact w.isIso_higherDirectImageBaseChange_app_horiz_comp_iff H.toCommSq q M

/-- The higher direct image base change map is an isomorphism if and only if
the comparison for the corresponding restricted family is an isomorphism over
each member of an open cover of the new base. -/
theorem _root_.CategoryTheory.CommSq.isIso_higherDirectImageBaseChange_app_iff_of_isOpenCover
    (w : CommSq g' f' f g) (q : ℕ) (M : X.Modules) {ι : Type*} {U : ι → Y'.Opens}
    (hU : TopologicalSpace.IsOpenCover U) :
    IsIso ((higherDirectImageBaseChange w.w q).app M) ↔
      ∀ i, IsIso ((higherDirectImageBaseChange
        ((isPullback_morphismRestrict f' (U i)).flip.toCommSq.horiz_comp w).w q).app M) := by
  rw [Scheme.Modules.isIso_iff_of_isOpenCover hU]
  refine forall_congr' fun i ↦ ?_
  exact (w.isIso_higherDirectImageBaseChange_app_horiz_comp_iff
    (isPullback_morphismRestrict f' (U i)).flip.toCommSq q M).symm

end TauCeti.AlgebraicGeometry
