/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation

import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Closed immersions at a finite stage

Let `f₀` be a quasi-compact morphism locally of finite type with quasi-compact target.
Suppose the transitions into its starting stage are affine. If `f₀` becomes a closed immersion
over the cofiltered limit, then it becomes a closed immersion at a finite stage
(Stacks Project, Tag 01ZP). Once the morphism becomes a monomorphism, it is quasi-separated
and finiteness descends by `IsLimit.exists_isFinite_baseChange`. A finite monomorphism is a
closed immersion by `IsClosedImmersion.iff_isFinite_and_mono`.

`IsLimit.exists_isClosedImmersion_overPullback_map_comp_eq` descends a prescribed closed
immersion between pullbacks of two stage models. Its comparison equation recovers that immersion.
Both models must be quasi-compact and quasi-separated, with the source locally of finite type
and the target locally of finite presentation over `Dᵢ`. The starting member `Dᵢ` need be neither
quasi-compact nor quasi-separated, and only transitions into it need to be affine.

For inclusions and equalities of ideal sheaves, assume that all stages are quasi-compact and
quasi-separated and all transition maps are affine. Let `X` be locally of finite type over a
member `Dᵢ`, and `K`, `L` ideal sheaves on `X`. Inclusion `V(L) ⊆ V(K)` of the
closed subschemes says that the inclusion of `V(L)` into `X` factors through that of `V(K)`. If
`V(K)` is locally of finite presentation and `V(L)` is quasi-compact and quasi-separated over `Dᵢ`,
the existence of such a factorization over the limit implies its existence over some `Dⱼ`
(`IsLimit.exists_comp_overPullback_map_eq`). Hence an inclusion, or an equality, of the inverse
images of `K` and `L` in the base change of `X` to the limit already holds in the base change of
`X` to some `Dⱼ` (`IsLimit.exists_comap_le_comap`, `IsLimit.exists_comap_eq_comap`). These are the
statements through which scheme-theoretic conditions, such as level structures, spread out.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_isClosedImmersion_baseChange`: closed immersions over the
  limit are closed immersions at a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_isClosedImmersion_overPullback_map_comp_eq` descends
  a prescribed closed immersion between the limit pullbacks of two models to a finite stage.
  The comparison equation recovers the given immersion over the limit.
* `CategoryTheory.Limits.IsLimit.exists_comap_le_comap`: inclusions of finitely presented closed
  subschemes spread out.
* `CategoryTheory.Limits.IsLimit.exists_comap_eq_comap`: equalities of finitely presented closed
  subschemes spread out.

## References

* The Stacks Project, [Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM) and
  [Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP).
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

/-- Let `f₀` be a quasi-compact morphism locally of finite type with quasi-compact target.
If the transitions into `Dᵢ₀` are affine and `f₀` becomes a closed immersion over the cofiltered
limit, then it becomes a closed immersion at some later stage. -/
theorem exists_isClosedImmersion_baseChange
    {I : Type u} [SmallCategory I] [IsCofilteredOrEmpty I]
    {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c) {i₀ : I}
    [∀ {j : I} (a : j ⟶ i₀), IsAffineHom (D.map a)]
    {X₀ Y₀ : Over (D.obj i₀)} (f₀ : X₀ ⟶ Y₀)
    [CompactSpace Y₀.left] [QuasiCompact f₀.left] [LocallyOfFiniteType f₀.left]
    (hf : IsClosedImmersion ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (a : i ⟶ i₀), IsClosedImmersion ((Over.pullback (D.map a)).map f₀).left := by
  -- Descend monicity first so that g is quasi-separated.
  have := QuasiCompact.compactSpace_of_compactSpace f₀.left
  let M := MorphismProperty.monomorphisms Scheme.{u}
  have := (MorphismProperty.monomorphisms.iff _).mp
    ((M.pullbackMap_iff_overPullbackMap (c.π.app i₀) f₀).mpr inferInstance)
  obtain ⟨j, a, ha⟩ := hc.exists_mono_pullbackMap f₀.left (Over.w f₀)
  let g := (Over.pullback (D.map a)).map f₀
  have : Mono g.left := (M.pullbackMap_iff_overPullbackMap (D.map a) f₀).mp ha
  have : QuasiCompact g.left := MorphismProperty.overPullbackMap (P := @QuasiCompact) _ f₀ ‹_›
  have : LocallyOfFiniteType g.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFiniteType) _ f₀ ‹_›
  have {k : I} (t : k ⟶ j) := D.isAffineHom_map_of_map_comp_of_affine_diagonal t a
  let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
  have hg : IsClosedImmersion ((Over.pullback (c.π.app j)).map g).left :=
    (P.overPullbackMap_comp_eq_iff f₀ (c.w a)).mpr hf
  obtain ⟨k, t, ht⟩ := hc.exists_isFinite_baseChange g inferInstance
  refine ⟨k, t ≫ a, (P.overPullbackMap_comp_eq_iff f₀ (D.map_comp t a).symm).mp ?_⟩
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr
    ⟨ht, M.overPullbackMap _ g inferInstance⟩

/-- Let `D` be a cofiltered diagram of schemes with affine transition maps into `Dᵢ`.
Let `A` and `B` be quasi-compact quasi-separated schemes over `Dᵢ`, with `A` locally of finite
type and `B` locally of finite presentation over `Dᵢ`. A closed immersion `u` between their
pullbacks to the limit descends to a closed immersion at a later stage whose pullback
recovers `u` under the canonical isomorphisms. -/
theorem exists_isClosedImmersion_overPullback_map_comp_eq
    {I : Type u} [SmallCategory I] [IsCofilteredOrEmpty I]
    {D : I ⥤ Scheme.{u}} {c : Cone D} (hc : IsLimit c) {i : I}
    [hDaff : ∀ {j : I} (f : j ⟶ i), IsAffineHom (D.map f)]
    {A B : Over (D.obj i)}
    [CompactSpace A.left] [QuasiSeparatedSpace A.left] [hAft : LocallyOfFiniteType A.hom]
    [CompactSpace B.left] [QuasiSeparatedSpace B.left] [hBfp : LocallyOfFinitePresentation B.hom]
    (u : (Over.pullback (c.π.app i)).obj A ⟶ (Over.pullback (c.π.app i)).obj B)
    (hu : IsClosedImmersion u.left) :
    ∃ (j : I) (f : j ⟶ i)
      (v : (Over.pullback (D.map f)).obj A ⟶ (Over.pullback (D.map f)).obj B),
        IsClosedImmersion v.left ∧
          (Over.pullback (c.π.app j)).map v ≫ (Over.pullbackCompIsoOfEq (c.w f)).hom.app B =
            (Over.pullbackCompIsoOfEq (c.w f)).hom.app A ≫ u := by
  refine hc.exists_overPullback_map_comp_eq_with_property (@IsClosedImmersion) ?_ u hu
  intro j f v hbase
  have : LocallyOfFiniteType (v.left ≫ ((Over.pullback (D.map f)).obj B).hom) := by
    rw [Over.w]
    infer_instance
  have := locallyOfFiniteType_of_comp v.left ((Over.pullback (D.map f)).obj B).hom
  have {k : I} (g : k ⟶ j) := D.isAffineHom_map_of_map_comp_of_affine_diagonal g f
  exact hc.exists_isClosedImmersion_baseChange v hbase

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

end IdealSheaf

end CategoryTheory.Limits.IsLimit
