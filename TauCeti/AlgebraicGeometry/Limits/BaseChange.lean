/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Base change of a cofiltered diagram of schemes

Let `D : I ⥤ Scheme` be a diagram, `i : I`, and `r : Z ⟶ Dᵢ`. The base change
`D.pullbackOver r : Over i ⥤ Scheme`, `j ↦ Dⱼ ×_{Dᵢ} Z`, has limit `S ×_{Dᵢ} Z` when `D` is
cofiltered with limit `S` (Stacks, Section 32.10 (01ZL)). This file records that affine
transition maps, quasi-compactness and quasi-separation of the members pass to the base change, so
that the descent results for such limits apply to it.

For `t : k ⟶ j` and `f : j ⟶ i`, the transition `D.map t` is affine if `D.map (t ≫ f)` is
affine and `D.map f` has affine diagonal
(`CategoryTheory.Functor.isAffineHom_map_of_map_comp_of_affine_diagonal`).
Thus every transition in the diagram restricted to `Over i` is affine if all transitions
into `Dᵢ` are affine.

Two quasi-compact opens of a scheme `Z` over `Dᵢ` whose inverse images in `Z ×_{Dᵢ} S` agree
already have equal inverse images in `Z ×_{Dᵢ} Dⱼ` for some `Dⱼ` over `Dᵢ`
(`CategoryTheory.Limits.IsLimit.exists_pullbackFst_preimage_eq_pullbackFst_preimage`), by
Mathlib's `AlgebraicGeometry.exists_map_preimage_eq_map_preimage` for the base-changed diagram.

Inheritance of a morphism property may be reduced to the diagram base changed along its target
using `CategoryTheory.MorphismProperty.exists_pullbackMap_of_pullbackOver`. The transport is
available through this module and applies to arbitrary categories with pullbacks, without a
cofilteredness or limit assumption.

For a property local on the target, inheritance by a finite stage reduces to diagrams of affine
schemes (`CategoryTheory.Limits.IsLimit.exists_pullback_snd_of_forall_isAffine`): cover a
quasi-compact member by finitely many affine opens and base change the diagram to each of them.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

/-- If the composite transition is affine and the second transition has affine diagonal,
then the first transition is affine. -/
lemma CategoryTheory.Functor.isAffineHom_map_of_map_comp_of_affine_diagonal
    {I : Type*} [Category* I] (D : I ⥤ Scheme.{u}) {i j k : I} (t : k ⟶ j) (f : j ⟶ i)
    [IsAffineHom (D.map (t ≫ f))] [IsAffineHom (pullback.diagonal (D.map f))] :
    IsAffineHom (D.map t) := by
  have : IsAffineHom (D.map t ≫ D.map f) := by rw [← D.map_comp]; infer_instance
  exact IsAffineHom.of_comp_of_affine_diagonal _ (D.map f)

/-- A transition over `i` is affine if its source is affine over `Dᵢ` and its target has
affine diagonal over `Dᵢ`. -/
instance CategoryTheory.Functor.isAffineHom_over_forget_comp_map {I : Type*} [Category* I]
    (D : I ⥤ Scheme.{u}) {i : I} {j k : Over i} (f : j ⟶ k)
    [IsAffineHom (D.map j.hom)] [IsAffineHom (pullback.diagonal (D.map k.hom))] :
    IsAffineHom ((Over.forget i ⋙ D).map f) := by
  rw [Functor.comp_map, Over.forget_map]
  have : IsAffineHom (D.map (f.left ≫ k.hom)) := by rw [Over.w]; infer_instance
  exact D.isAffineHom_map_of_map_comp_of_affine_diagonal f.left k.hom

namespace TauCeti.AlgebraicGeometry.Scheme

variable {I : Type*} [Category* I] (D : I ⥤ Scheme.{u}) {i : I} {Z : Scheme.{u}}
  (r : Z ⟶ D.obj i)

/-- Base change along `r` preserves affineness of each transition over `i`. -/
instance {j k : Over i} (f : j ⟶ k) [hf : IsAffineHom ((Over.forget i ⋙ D).map f)] :
    IsAffineHom ((D.pullbackOver r).map f) := by
  rw [Functor.comp_map, Over.forget_map] at hf
  -- Instance search finds IsMultiplicative for @IsAffineHom but misses its composition parent.
  have : MorphismProperty.IsStableUnderComposition @IsAffineHom.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  -- The transition in D.pullbackOver r is by definition the pullback map of D.map f.left and 𝟙 Z.
  exact MorphismProperty.pullbackMap (P := @IsAffineHom) hf inferInstance
    (by simp [← D.map_comp]) (by simp)

instance [∀ j, CompactSpace (D.obj j)] [QuasiCompact r] (j : Over i) :
    CompactSpace ((D.pullbackOver r).obj j) := by
  dsimp; infer_instance

instance [∀ j, QuasiSeparatedSpace (D.obj j)] [QuasiSeparated r] (j : Over i) :
    QuasiSeparatedSpace ((D.pullbackOver r).obj j) := by
  dsimp; exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ _)

end TauCeti.AlgebraicGeometry.Scheme

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}

/-- Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps and `Z` a
scheme over a member `Dᵢ`. If two quasi-compact opens of `Z` have the same inverse image in
`Z ×_{Dᵢ} S`, then they have the same inverse image in `Z ×_{Dᵢ} Dⱼ` for some `Dⱼ` over `Dᵢ`.
Stacks, Lemma 32.4.11 (01Z4). -/
theorem exists_pullbackFst_preimage_eq_pullbackFst_preimage (hc : IsLimit c) {i : I}
    {Z : Scheme.{u}} (q : Z ⟶ D.obj i) {U V : Z.Opens} (hU : IsCompact (U : Set Z))
    (hV : IsCompact (V : Set Z))
    (H : pullback.fst q (c.π.app i) ⁻¹ᵁ U = pullback.fst q (c.π.app i) ⁻¹ᵁ V) :
    ∃ (j : I) (t : j ⟶ i), pullback.fst q (D.map t) ⁻¹ᵁ U = pullback.fst q (D.map t) ⁻¹ᵁ V := by
  -- Pull `U` and `V` back to the member `Dᵢ ×_{Dᵢ} Z` of the base change of `D` along `q`.
  let r := pullback.snd (D.map (𝟙 i)) q
  have hr {W : Z.Opens} (hW : IsCompact (W : Set Z)) :
      IsCompact ((r ⁻¹ᵁ W : Scheme.Opens _) : Set ↑(pullback (D.map (𝟙 i)) q)) :=
    r.isCompact_preimage hW
  have hπ : (c.pullbackOver q).π.app (Over.mk (𝟙 i)) ≫ r =
      (pullbackSymmetry _ _).hom ≫ pullback.fst q (c.π.app i) := by
    simp [r]
  obtain ⟨j, t, e⟩ := exists_map_preimage_eq_map_preimage _ _ (hc.pullbackOver q)
    (i := Over.mk (𝟙 i)) (hr hU) (hr hV) (by
      simp only [← Scheme.Hom.comp_preimage, hπ]
      simp only [Scheme.Hom.comp_preimage, H])
  have ht : pullback.fst q (D.map j.hom) =
      (pullbackSymmetry _ _).hom ≫ (D.pullbackOver q).map t ≫ r := by
    simp [r]
  refine ⟨j.left, j.hom, ?_⟩
  simp only [ht, Scheme.Hom.comp_preimage, e]

/-- **Reduction to affine diagrams.** Let `P` be a property of morphisms of schemes, local on the
target and stable under base change, and `R` a property stable under base change. Suppose that for
every cofiltered limit of affine schemes with affine transition maps, `P` passes from the base
change to the limit to the base change to a stage, for morphisms to a member satisfying `R`. Then
the same holds for every cofiltered limit with affine transition maps and every morphism `p`
satisfying `R` to a quasi-compact member. -/
theorem exists_pullback_snd_of_forall_isAffine (P R : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange] [R.IsStableUnderBaseChange]
    (H : ∀ {J : Type u} [SmallCategory J] [IsCofiltered J] (E : J ⥤ Scheme.{u})
      [∀ {i j : J} (a : i ⟶ j), IsAffineHom (E.map a)] [∀ j, IsAffine (E.obj j)]
      (d : Cone E), IsLimit d → ∀ (j₀ : J) {X : Scheme.{u}} (p : X ⟶ E.obj j₀), R p →
        P (pullback.snd p (d.π.app j₀)) → ∃ (j : J) (a : j ⟶ j₀), P (pullback.snd p (E.map a)))
    (hc : IsLimit c) {i₀ : I} [CompactSpace (D.obj i₀)] {X : Scheme.{u}} (p : X ⟶ D.obj i₀)
    (hR : R p) (hP : P (pullback.snd p (c.π.app i₀))) :
    ∃ (j : I) (a : j ⟶ i₀), P (pullback.snd p (D.map a)) := by
  let 𝒰 := (D.obj i₀).affineCover.finiteSubcover
  -- Over each affine open `Uᵦ` of `D_{i₀}`, base change the diagram to `Dⱼ ×_{D_{i₀}} Uᵦ`.
  have hl (b : 𝒰.I₀) : ∃ (j : I) (a : j ⟶ i₀),
      P (pullback.snd (pullback.snd p (D.map a)) (pullback.fst (D.map a) (𝒰.f b))) := by
    let g := 𝒰.f b
    have : IsAffine (𝒰.X b) := inferInstanceAs (IsAffine (Spec _))
    let E := D.pullbackOver g
    let e₀ : Over i₀ := Over.mk (𝟙 i₀)
    let c' := c.pullbackOver g
    let p' := pullback.snd p (pullback.fst (D.map e₀.hom) g)
    have {a b : Over i₀} (t : a ⟶ b) : IsAffineHom (E.map t) := inferInstance
    have (a : Over i₀) : IsAffine (E.obj a) :=
      isAffine_of_isAffineHom (pullback.snd (D.map a.hom) g)
    have hπ : c'.π.app e₀ ≫ pullback.fst (D.map e₀.hom) g =
        pullback.fst (c.π.app i₀) g ≫ c.π.app i₀ :=
      Cone.pullbackOver_π_app_fst g c e₀
    have hp' : P (pullback.snd p' (c'.π.app e₀)) :=
      MorphismProperty.pullback_snd_pullback_snd p (pullback.fst (D.map e₀.hom) g) _ _ _ hπ hP
    obtain ⟨j, t, hp⟩ := H E c' (hc.pullbackOver g) e₀ p' (R.pullback_snd _ _ hR) hp'
    have ht : pullback.fst (D.map j.hom) g ≫ D.map j.hom =
        E.map t ≫ pullback.fst (D.map e₀.hom) g := by
      rw [Functor.pullbackOver_map_fst]
      have hw : t.left = j.hom := by simpa [e₀] using Over.w t
      rw [hw]
    have hbase : P (pullback.snd p (E.map t ≫ pullback.fst (D.map e₀.hom) g)) :=
      MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ hp
    exact ⟨j.left, j.hom, MorphismProperty.pullback_snd_pullback_snd
      p (D.map j.hom) _ _ (𝟙 _) (by simpa only [Category.id_comp] using ht) hbase⟩
  choose j a hp using hl
  -- A common later stage works over every `Uᵦ`, hence everywhere, as `P` is local on the target.
  obtain ⟨k, t, g, hg⟩ := IsCofiltered.wideCospan a
  refine ⟨k, t, IsZariskiLocalAtTarget.of_openCover (𝒰.pullback₁ (D.map t)) fun b ↦ ?_⟩
  dsimp only [Scheme.Cover.pullbackHom, Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f]
  let e := pullback.fst (D.map t) (𝒰.f b)
  let e' := pullback.fst (D.map (a b)) (𝒰.f b)
  let l := pullback.map (D.map t) (𝒰.f b) (D.map (a b)) (𝒰.f b)
    (D.map (g b)) (𝟙 _) (𝟙 _)
    (by rw [← D.map_comp, hg b, Category.comp_id]) (by simp)
  have hfac : e ≫ D.map t = l ≫ (e' ≫ D.map (a b)) := by
    rw [← Category.assoc]
    simp [l, e, e', ← D.map_comp, hg b]
  have hbase : P (pullback.snd p (e' ≫ D.map (a b))) :=
    MorphismProperty.pullback_snd_comp_of_iterated_pullback _ _ _ (hp b)
  exact MorphismProperty.pullback_snd_pullback_snd p (D.map t) e _ l hfac hbase

end CategoryTheory.Limits.IsLimit
