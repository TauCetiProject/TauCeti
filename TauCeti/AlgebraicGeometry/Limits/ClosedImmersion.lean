/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Closed immersions at a finite stage

A finite type morphism of quasi-compact quasi-separated schemes that becomes a closed
immersion over an affine-transition inverse limit is a closed immersion at a finite stage.
The proof combines `IsLimit.exists_isFinite_baseChange` and
`IsLimit.exists_mono_pullbackMap`. This is the closed-immersion clause of the Stacks Project,
Tag 01ZP. For a single morphism `q : Y ⟶ Dᵢ`, it says that if `Y ×_{Dᵢ} S ⟶ S` is a closed
immersion, then so is `Y ×_{Dᵢ} Dⱼ ⟶ Dⱼ` for some `j ⟶ i`
(`IsLimit.exists_isClosedImmersion_pullback_snd`).

Inclusions and equalities of closed subschemes spread out in the same way. Let `X` be locally of
finite type over a member `Dᵢ`, and `K`, `L` ideal sheaves on `X`. Inclusion `V(L) ⊆ V(K)` of the
closed subschemes says that the inclusion of `V(L)` into `X` factors through that of `V(K)`. If
`V(K)` is locally of finite presentation and `V(L)` is quasi-compact and quasi-separated over `Dᵢ`,
such a factorization over the limit is the base change of one over some `Dⱼ`
(`IsLimit.exists_comp_overPullback_map_eq`). Hence an inclusion, or an equality, of the inverse
images of `K` and `L` in the base change of `X` to the limit already holds in the base change of
`X` to some `Dⱼ` (`IsLimit.exists_comap_le_comap`, `IsLimit.exists_comap_eq_comap`). These are the
statements through which scheme-theoretic conditions, such as level structures, spread out.

Closed subschemes of finite presentation themselves spread out. Let `J` be an ideal sheaf on the
limit `S` whose closed subscheme `V(J) ⟶ S` is locally of finite presentation, and let some member
`Dᵢ` be quasi-compact and quasi-separated. Then `V(J)` is the base change of a scheme `Y` of finite
presentation over some `Dₖ` (`IsLimit.exists_isPullback_of_finitePresentation`, Stacks 01ZM), the
morphism `Y ⟶ Dₖ` becomes a closed immersion over some later `Dₗ`, and `J` is the inverse image of
the ideal sheaf of `Y ×_{Dₖ} Dₗ ⟶ Dₗ` (`IsLimit.exists_comap_π_app_eq`). Applied to the diagram
`j ↦ Dⱼ ×_{Dᵢ} X`, this gives the same statement for ideal sheaves on `X ×_{Dᵢ} S`, for `X` a
quasi-compact quasi-separated scheme over `Dᵢ` (`IsLimit.exists_comap_mapSnd_eq`).

## Main results

* `CategoryTheory.Limits.IsLimit.exists_isClosedImmersion_baseChange`: closed immersions over the
  limit are closed immersions at a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_isClosedImmersion_pullback_snd`: the same for the base
  change `Y ×_{Dᵢ} Dⱼ ⟶ Dⱼ` of a single morphism `Y ⟶ Dᵢ`.
* `CategoryTheory.Limits.IsLimit.exists_comap_le_comap`: inclusions of finitely presented closed
  subschemes spread out.
* `CategoryTheory.Limits.IsLimit.exists_comap_eq_comap`: equalities of finitely presented closed
  subschemes spread out.
* `CategoryTheory.Limits.IsLimit.exists_comap_π_app_eq`: a closed subscheme of finite presentation
  of the limit is the inverse image of one of finite presentation of some member.
* `CategoryTheory.Limits.IsLimit.exists_comap_mapSnd_eq`: the same for closed subschemes of
  `X ×_{Dᵢ} S`.

## References

* The Stacks Project, [Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM) and
  [Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP).
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

/-- A locally finite type stage morphism between quasi-compact quasi-separated schemes that
becomes a closed immersion over a cofiltered limit with affine transition maps is a closed
immersion at some stage over the starting stage. -/
theorem exists_isClosedImmersion_baseChange
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i₀ : I}
    {X₀ Y₀ : Over (D.obj i₀)} (f₀ : X₀ ⟶ Y₀)
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    (hf : IsClosedImmersion ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (a : i ⟶ i₀), IsClosedImmersion ((Over.pullback (D.map a)).map f₀).left := by
  obtain ⟨hfin, hmono⟩ := (IsClosedImmersion.iff_isFinite_and_mono _).mp hf
  obtain ⟨i, a, hfinite⟩ := hc.exists_isFinite_baseChange f₀ hfin
  let P := MorphismProperty.monomorphisms Scheme.{u}
  have h := (P.pullbackMap_iff_overPullbackMap (c.π.app i₀) f₀).mpr hmono
  let := (MorphismProperty.monomorphisms.iff _).mp h
  obtain ⟨j, b, hstage⟩ := hc.exists_mono_pullbackMap f₀.left (Over.w f₀)
  have hj : Mono ((Over.pullback (D.map b)).map f₀).left :=
    (P.pullbackMap_iff_overPullbackMap (D.map b) f₀).mp hstage
  obtain ⟨k, ka, kb, he⟩ := IsCofiltered.cospan a b
  refine ⟨k, ka ≫ a, (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨?_, ?_⟩⟩
  · rw [D.map_comp]
    exact MorphismProperty.overPullbackMap_comp (@IsFinite) (D.map ka) (D.map a) f₀ hfinite
  · rw [he, D.map_comp]
    exact MorphismProperty.overPullbackMap_comp P (D.map kb) (D.map b) f₀ hj

/-- A locally finite type morphism `q : Y ⟶ Dᵢ` of quasi-compact quasi-separated schemes whose base
change `Y ×_{Dᵢ} S ⟶ S` to a cofiltered limit with affine transition maps is a closed immersion
has base change `Y ×_{Dᵢ} Dⱼ ⟶ Dⱼ` a closed immersion for some `j ⟶ i`. -/
theorem exists_isClosedImmersion_pullback_snd
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    {c : Cone D} (hc : IsLimit c) {i : I} [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] {Y : Scheme.{u}} (q : Y ⟶ D.obj i) [CompactSpace Y]
    [QuasiSeparatedSpace Y] [LocallyOfFiniteType q]
    (hq : IsClosedImmersion (pullback.snd q (c.π.app i))) :
    ∃ (j : I) (a : j ⟶ i), IsClosedImmersion (pullback.snd q (D.map a)) := by
  let q₀ : Over.mk q ⟶ Over.mk (𝟙 (D.obj i)) := Over.homMk q
  have : CompactSpace (Over.mk q).left := ‹CompactSpace Y›
  have : QuasiSeparatedSpace (Over.mk q).left := ‹QuasiSeparatedSpace Y›
  have : CompactSpace (Over.mk (𝟙 (D.obj i))).left := ‹CompactSpace (D.obj i)›
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj i))).left := ‹QuasiSeparatedSpace (D.obj i)›
  have : LocallyOfFiniteType q₀.left := ‹LocallyOfFiniteType q›
  obtain ⟨j, a, h⟩ := hc.exists_isClosedImmersion_baseChange q₀
    ((MorphismProperty.overPullbackMap_homMk_iff @IsClosedImmersion q _).2 hq)
  exact ⟨j, a, (MorphismProperty.overPullbackMap_homMk_iff @IsClosedImmersion q _).1 h⟩

/-- If there is a closed immersion between the pullbacks of two schemes to a cofiltered
limit, there is a later stage at which the base changes of the schemes admit a closed
immersion. Over the original stage, both schemes are quasi-compact and quasi-separated,
the source is locally of finite type, and the target is locally of finite presentation. -/
theorem exists_isClosedImmersion_at_stage
    {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [hDaff : ∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    [hDcompact : ∀ i, CompactSpace (D.obj i)] [hDqs : ∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {i : I} {A B : Over (D.obj i)}
    [hAqc : QuasiCompact A.hom] [hAqs : QuasiSeparated A.hom] [hAft : LocallyOfFiniteType A.hom]
    [hBqc : QuasiCompact B.hom] [hBqs : QuasiSeparated B.hom]
    [hBfp : LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : IsClosedImmersion u.left) :
    ∃ (j : I) (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
        IsClosedImmersion v.left := by
  obtain ⟨j, f, h⟩ := hc.exists_overPullback_map_comp_eq u
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff u f).mp h
  have hbase : IsClosedImmersion ((Over.pullback (c.π.app j)).map v).left := by
    rw [(Iso.eq_comp_inv ((Over.pullbackCompIsoOfEq (c.w f)).app B)).mpr hv]
    exact (MorphismProperty.overPullback_comp_hom_iff (@IsClosedImmersion) (c.w f) u).2 hu
  have hft : LocallyOfFiniteType v.left := by
    have : LocallyOfFiniteType (v.left ≫ ((Over.pullback (D.map f)).obj B).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp v.left ((Over.pullback (D.map f)).obj B).hom
  obtain ⟨k, g, hg⟩ := hc.exists_isClosedImmersion_baseChange v hbase
  exact ⟨k, g ≫ f, (MorphismProperty.exists_overPullback_comp_iff
    (@IsClosedImmersion) (D.map_comp g f).symm).2 ⟨_, hg⟩⟩

section IdealSheaf

open Scheme.IdealSheafData

variable {X : Scheme.{u}}

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c) {i : I}
  (p : X ⟶ D.obj i)

include hc in
/-- **Inclusions of closed subschemes spread out.** Let `S = lim Dⱼ` be a cofiltered limit of
quasi-compact quasi-separated schemes with affine transition maps, `X` a scheme locally of finite
type over a member `Dᵢ`, and `K`, `L` ideal sheaves on `X` whose closed subschemes are, over `Dᵢ`,
locally of finite presentation, respectively quasi-compact and quasi-separated. If the inverse
image of `K` in `X ×_{Dᵢ} S` is contained in that of `L`, then the same holds in `X ×_{Dᵢ} Dⱼ` for
some `j ⟶ i`. -/
theorem exists_comap_le_comap [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] [LocallyOfFiniteType p]
    {K L : X.IdealSheafData} [LocallyOfFinitePresentation (K.subschemeι ≫ p)]
    [QuasiCompact (L.subschemeι ≫ p)] [QuasiSeparated (L.subschemeι ≫ p)]
    (h : K.comap (pullback.fst p (c.π.app i)) ≤ L.comap (pullback.fst p (c.π.app i))) :
    ∃ (j : I) (g : j ⟶ i),
      K.comap (pullback.fst p (D.map g)) ≤ L.comap (pullback.fst p (D.map g)) := by
  let ιK : Over.mk (K.subschemeι ≫ p) ⟶ Over.mk p := Over.homMk K.subschemeι rfl
  let ιL : Over.mk (L.subschemeι ≫ p) ⟶ Over.mk p := Over.homMk L.subschemeι rfl
  have : LocallyOfFiniteType (Over.mk p).hom := ‹LocallyOfFiniteType p›
  have : LocallyOfFinitePresentation (Over.mk (K.subschemeι ≫ p)).hom :=
    ‹LocallyOfFinitePresentation (K.subschemeι ≫ p)›
  have : QuasiCompact (Over.mk (L.subschemeι ≫ p)).hom := ‹QuasiCompact (L.subschemeι ≫ p)›
  have : QuasiSeparated (Over.mk (L.subschemeι ≫ p)).hom := ‹QuasiSeparated (L.subschemeι ≫ p)›
  have : IsClosedImmersion ((Over.pullback (c.π.app i)).map ιK).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (Over.isPullback_pullback_map_left _ ιK).flip
      (inferInstanceAs (IsClosedImmersion K.subschemeι))
  -- Over the limit, the inclusion of `V(L)` factors through that of `V(K)`.
  have hle : ((Over.pullback (c.π.app i)).map ιK).left.ker ≤
      ((Over.pullback (c.π.app i)).map ιL).left.ker := by
    rwa [ker_overPullback_map_subschemeι, ker_overPullback_map_subschemeι]
  let u : (Over.pullback (c.π.app i)).obj (Over.mk (L.subschemeι ≫ p)) ⟶
      (Over.pullback (c.π.app i)).obj (Over.mk (K.subschemeι ≫ p)) :=
    Over.homMk (IsClosedImmersion.lift _ _ hle) (by
      rw [← Over.w ((Over.pullback (c.π.app i)).map ιK), IsClosedImmersion.lift_fac_assoc,
        Over.w])
  obtain ⟨j, g, v, hv⟩ := hc.exists_comp_overPullback_map_eq ιL ιK u
    (by ext1; exact IsClosedImmersion.lift_fac _ _ hle)
  refine ⟨j, g, ?_⟩
  rw [← ker_overPullback_map_subschemeι K p, ← ker_overPullback_map_subschemeι L p, ← hv,
    Over.comp_left]
  exact Scheme.Hom.le_ker_comp _ _

/-- An inclusion of inverse images of ideal sheaves in the base change of `X` to `Dⱼ` persists in
the base change of `X` to every later `Dₖ`. -/
private theorem comap_le_comap_comp {K L : X.IdealSheafData} {j k : I} (g : j ⟶ i) (h : k ⟶ j)
    (hKL : K.comap (pullback.fst p (D.map g)) ≤ L.comap (pullback.fst p (D.map g))) :
    K.comap (pullback.fst p (D.map (h ≫ g))) ≤ L.comap (pullback.fst p (D.map (h ≫ g))) := by
  have e : pullback.fst p (D.map (h ≫ g)) =
      pullback.map p (D.map (h ≫ g)) p (D.map g) (𝟙 X) (D.map h) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst p (D.map g) := by
    simp
  rw [e, comap_comp, comap_comp]
  exact comap_mono _ hKL

include hc in
/-- **Equalities of closed subschemes spread out.** Let `S = lim Dⱼ` be a cofiltered limit of
quasi-compact quasi-separated schemes with affine transition maps, `X` a scheme locally of finite
type over a member `Dᵢ`, and `K`, `L` ideal sheaves on `X` whose closed subschemes are
quasi-compact, quasi-separated and locally of finite presentation over `Dᵢ`. If the inverse
images of `K` and `L` in `X ×_{Dᵢ} S` agree, then so do their inverse images in `X ×_{Dᵢ} Dⱼ` for
some `j ⟶ i`. -/
theorem exists_comap_eq_comap [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] [LocallyOfFiniteType p]
    {K L : X.IdealSheafData} [LocallyOfFinitePresentation (K.subschemeι ≫ p)]
    [QuasiCompact (K.subschemeι ≫ p)] [QuasiSeparated (K.subschemeι ≫ p)]
    [LocallyOfFinitePresentation (L.subschemeι ≫ p)]
    [QuasiCompact (L.subschemeι ≫ p)] [QuasiSeparated (L.subschemeι ≫ p)]
    (h : K.comap (pullback.fst p (c.π.app i)) = L.comap (pullback.fst p (c.π.app i))) :
    ∃ (j : I) (g : j ⟶ i),
      K.comap (pullback.fst p (D.map g)) = L.comap (pullback.fst p (D.map g)) := by
  obtain ⟨j₁, g₁, h₁⟩ := hc.exists_comap_le_comap p h.le
  obtain ⟨j₂, g₂, h₂⟩ := hc.exists_comap_le_comap p h.ge
  obtain ⟨k, a, b, hab⟩ := IsCofiltered.cospan g₁ g₂
  refine ⟨k, a ≫ g₁, le_antisymm (comap_le_comap_comp p g₁ a h₁) ?_⟩
  rw [hab]
  exact comap_le_comap_comp p g₂ b h₂

include hc in
/-- **Closed subschemes of finite presentation spread out.** Let `S = lim Dⱼ` be a cofiltered limit
of schemes with affine transition maps and a quasi-compact quasi-separated member `Dᵢ`, and let `J`
be an ideal sheaf on `S` whose closed subscheme `V(J) ⟶ S` is locally of finite presentation. Then
`J` is the inverse image of an ideal sheaf `K` on some `Dⱼ`, `j ⟶ i`, whose closed subscheme
`V(K) ⟶ Dⱼ` is locally of finite presentation. -/
theorem exists_comap_π_app_eq [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] (J : c.pt.IdealSheafData)
    [LocallyOfFinitePresentation J.subschemeι] :
    ∃ (j : I) (_ : j ⟶ i) (K : (D.obj j).IdealSheafData),
      LocallyOfFinitePresentation K.subschemeι ∧ K.comap (c.π.app j) = J := by
  -- `V(J)` is the base change of a scheme `Y` of finite presentation over some `Dₖ` (Stacks 01ZM).
  obtain ⟨k, a, Y, q, _, _, _, b, hsq⟩ :=
    hc.exists_isPullback_of_finitePresentation i J.subschemeι
  have : CompactSpace (D.obj k) := QuasiCompact.compactSpace_of_compactSpace (D.map a)
  have : QuasiSeparatedSpace (D.obj k) := quasiSeparatedSpace_of_quasiSeparated (D.map a)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q
  -- Over the limit, the projection `Y ×_{Dₖ} S ⟶ S` is the closed immersion `V(J) ⟶ S`, so over
  -- some `Dₗ` the model `Y ×_{Dₖ} Dₗ ⟶ Dₗ` is a closed immersion (Stacks 01ZP).
  have : IsClosedImmersion (pullback.snd q (c.π.app k)) := by
    rw [← hsq.isoPullback_inv_snd]
    infer_instance
  obtain ⟨l, t, _⟩ := hc.exists_isClosedImmersion_pullback_snd q ‹_›
  refine ⟨l, t ≫ a, (pullback.snd q (D.map t)).ker, ?_, ?_⟩
  · -- `V(K)` is isomorphic to `Y ×_{Dₖ} Dₗ`, a base change of `q`.
    rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      (pullback.snd q (D.map t)).toImage, Scheme.Hom.toImage_imageι]
    infer_instance
  · -- `V(J) ⟶ S` is the base change of `Y ×_{Dₖ} Dₗ ⟶ Dₗ` along `S ⟶ Dₗ`.
    have h₁ : IsPullback b J.subschemeι q (c.π.app l ≫ D.map t) := by rwa [c.w t]
    rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
      (h₁.of_right' (IsPullback.of_hasPullback q (D.map t))).flip,
      Scheme.IdealSheafData.ker_subschemeι]

include hc in
/-- **Closed subschemes of finite presentation spread out**, relative to a member. Let `S = lim Dⱼ`
be a cofiltered limit of schemes with affine transition maps, `Dᵢ` a member, and `X` a
quasi-compact quasi-separated scheme over `Dᵢ`. Every ideal sheaf `J` on `X ×_{Dᵢ} S` whose closed
subscheme `V(J) ⟶ X ×_{Dᵢ} S` is locally of finite presentation is the inverse image, along
`X ×_{Dᵢ} S ⟶ X ×_{Dᵢ} Dⱼ`, of an ideal sheaf `K` on `X ×_{Dᵢ} Dⱼ` for some `j ⟶ i`, whose closed
subscheme `V(K) ⟶ X ×_{Dᵢ} Dⱼ` is locally of finite presentation. -/
theorem exists_comap_mapSnd_eq [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [CompactSpace X] [QuasiSeparatedSpace X] (J : (pullback p (c.π.app i)).IdealSheafData)
    [LocallyOfFinitePresentation J.subschemeι] :
    ∃ (j : I) (g : j ⟶ i) (K : (pullback p (D.map g)).IdealSheafData),
      LocallyOfFinitePresentation K.subschemeι ∧
        K.comap (pullback.mapSnd p (D.map g) (c.π.app i) (c.π.app j) (c.w g)) = J := by
  -- Apply the absolute statement to the diagram `j ↦ Dⱼ ×_{Dᵢ} X` over `i`, with limit
  -- `S ×_{Dᵢ} X`.
  let e₀ : Over i := Over.mk (𝟙 i)
  have : CompactSpace ((D.pullbackOver p).obj e₀) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map e₀.hom) p)
  have : QuasiSeparatedSpace ((D.pullbackOver p).obj e₀) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map e₀.hom) p)
  obtain ⟨k, -, K, hK, hKJ⟩ := (hc.pullbackOver p).exists_comap_π_app_eq (i := e₀)
    (J.comap (pullbackSymmetry p (c.π.app i)).inv)
  refine ⟨k.left, k.hom, K.comap (pullbackSymmetry p (D.map k.hom)).hom, inferInstance, ?_⟩
  have e : pullback.mapSnd p (D.map k.hom) (c.π.app i) (c.π.app k.left) (c.w k.hom) ≫
      (pullbackSymmetry p (D.map k.hom)).hom =
        (pullbackSymmetry p (c.π.app i)).hom ≫ (c.pullbackOver p).π.app k := by
    apply pullback.hom_ext <;> simp
  rw [← Scheme.IdealSheafData.comap_comp, e, Scheme.IdealSheafData.comap_comp, hKJ,
    ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]

end IdealSheaf

end CategoryTheory.Limits.IsLimit
