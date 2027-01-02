/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.UniversalSubgroup.Section

import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# The Hopf-ideal locus represents finite locally free subgroup schemes of rank `k`

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, let `k` be
a natural number, let `L` be the closed subscheme of Hopf ideals of the relative Grassmannian
`G(k, π_* 𝒪_G)` (`CategoryTheory.Over.grassmannianHopfIdealLocus`), and let `Z ⊆ G ×_X L` be the
universal family over it, the underlying closed subscheme of the universal subgroup
(`CategoryTheory.Over.grassmannianHopfIdealLocusFamilyToGrp`,
`CategoryTheory.Over.grassmannianUniversalSubgroup`). For a scheme `g : T ⟶ X` over `X`, a
morphism `f : T ⟶ L` over `X` induces `G ×_X T ⟶ G ×_X L`, and the inverse image of `Z` along it
is a closed subscheme of the base change `G ×_X T`. This file proves that this gives a bijection
between the morphisms `T ⟶ L` over `X` and the closed subgroup schemes of `G ×_X T` which are finite
locally free of constant rank `k` over `T`
(`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`). So `L`, with the universal subgroup
over it, is the parameter scheme of the finite locally free subgroup schemes of rank `k` of the base
changes of `G` (Katz–Mazur, §6.5). Over an affine base, for affine `T`, this is
`Module.Grassmannian.hopfIdealLocusEquivClosedSubgroupScheme`. Here a closed subscheme of `G ×_X T`
is finite locally free of constant rank `k` over `T` when it is finite and flat over `T` with all
fibres of rank `k`; it is then of finite presentation over `T`
(`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_of_finrank_eq`).

The inverse image of `Z` along `f` is a subgroup scheme because `G ×_X T ⟶ G ×_X L` is a
homomorphism of group schemes over `f`, and it is finite locally free of rank `k` over `T` because
it is the base change along `f` of `Z`, which is finite locally free of rank `k` over `L`. The map
is injective by `CategoryTheory.Over.grassmannianHopfIdealLocus_hom_ext`. For surjectivity, a
closed subgroup scheme of `G ×_X T`, finite locally free of rank `k` over `T`, is the inverse image
of the universal family over the Hopf-ideal locus `L_T` of `G ×_X T` along a section `s` of
`L_T ⟶ T`
(`CategoryTheory.Over.existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq`). The
locus `L_T` is the base change of `L` along `g`, and the universal quotient closed subscheme of
`G(k, π_* 𝒪_{G ×_X T}) ×_T (G ×_X T)` is the inverse image of that of `G(k, π_* 𝒪_G) ×_X G`
(`CategoryTheory.Over.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal`), so the
subgroup scheme is the inverse image of `Z` along the composite of `s` with `L_T ⟶ L`.

## Main results

* `CategoryTheory.Over.exists_grpObj_isMonHom_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left`
  and `CategoryTheory.Over.finiteLocallyFree_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left`:
  the inverse image of `Z` in `G ×_X T` along a morphism `T ⟶ L` over `X` is a closed subgroup
  scheme, finite locally free of constant rank `k` over `T`.
* `CategoryTheory.Over.existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_map_eq`:
  every closed subgroup scheme of `G ×_X T`, finite locally free of constant rank `k` over `T`, is
  the inverse image of `Z` along exactly one morphism `T ⟶ L` over `X`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`: **the Hopf-ideal locus classifies
  finite locally free subgroup schemes of rank `k`**; the morphisms `T ⟶ L` over `X` correspond to
  the closed subgroup schemes of `G ×_X T` which are finite locally free of constant rank `k` over
  `T`.
* `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv_comp_coe`: this bijection is natural in
  `T`, so that `L` with its universal subgroup represents the functor of such subgroup schemes; and
  `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv_symm_apply_eq_iff` describes its inverse.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its universal quotient.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData
open scoped CategoryTheory.Obj MonObj

namespace CategoryTheory.Over

variable {X : Scheme.{u}} {G : Over X} [GrpObj G] [IsAffineHom G.hom] {k : ℕ}

section Forward

variable {T : Scheme.{u}} {g : T ⟶ X} (f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme)
  (hf : f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
    Scheme.Modules.grassmannianToBase _ k = g)

include hf

/-- The morphism `G ×_X T ⟶ G ×_X L` induced by `f : T ⟶ L` lies over `f`. -/
private theorem pullbackMap_w :
    pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]) ≫
        (G.grassmannianHopfIdealLocusGrp k).X.hom =
      pullback.snd G.hom g ≫ f :=
  pullback.lift_snd _ _ _

/-- The morphism `G ×_X T ⟶ G ×_X L` induced by `f : T ⟶ L` exhibits `G ×_X T` as the base change
of `G ×_X L` along `f`. -/
private theorem isPullback_pullbackMap :
    IsPullback (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))
      (pullback.snd G.hom g) (G.grassmannianHopfIdealLocusGrp k).X.hom f := by
  have h := isPullback_mapSnd_snd f _ hf G.hom
  rwa [pullback.mapSnd_def] at h

/-- The morphism `G ×_X T ⟶ G ×_X L` induced by `f : T ⟶ L` is compatible with the
multiplications, both being base changes of that of `G`. -/
private theorem pullbackMap_mul :
    μ[(Over.pullback g).obj G].left ≫
        pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]) =
      pullback.map _ _ _ _ (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf])) f
        (pullbackMap_w f hf).symm (pullbackMap_w f hf).symm ≫
        μ[(G.grassmannianHopfIdealLocusGrp k).X].left :=
  -- `G.grassmannianHopfIdealLocusGrp k` is the bundled `(Over.pullback _).mapGrp.obj (Grp.mk G)`,
  -- and the first `mul_left_pullback_fst` is about the plain `(Over.pullback _).obj G`. The two
  -- agree by definition (`Functor.mapGrp_obj_X`, `Functor.mapGrp_obj_grp_mul`).
  mul_left_comp_of_mul_left_comp_comp (M := G) pullback.condition
    (Over.mul_left_pullback_fst (G := G) _) (fun h₁ h₂ ↦ pullback.hom_ext h₁ h₂)
    (pullbackMap_w f hf) ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) pullback.condition
    (Over.mul_left_pullback_fst (G := G) g)

/-- **The subgroup scheme classified by a morphism to the Hopf-ideal locus.** For a morphism
`f : T ⟶ L` over `X` to the Hopf-ideal locus `L`, the inverse image of the universal family over
`L` along the induced morphism `G ×_X T ⟶ G ×_X L` is a closed subgroup scheme of the base change
`G ×_X T`. -/
theorem exists_grpObj_isMonHom_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left :
    ∃ _ : GrpObj (Over.mk (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
          pullback.snd G.hom g)),
      IsMonHom (Over.homMk ((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι :
        Over.mk (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
            pullback.snd G.hom g) ⟶ (Over.pullback g).obj G) := by
  have hD := (TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_ker_subschemeι
    (G.grassmannianHopfIdealLocusFamilyToGrp k)).mp ⟨inferInstance, inferInstance⟩
  exact TauCeti.GroupScheme.exists_grpObj_isMonHom_comap (G' := (Over.pullback g).obj G)
    (G := (G.grassmannianHopfIdealLocusGrp k).X) (pullbackMap_w f hf) (pullbackMap_mul f hf) _ hD

/-- The inverse image in `G ×_X T` of the universal family over `L` along the morphism induced by
`f : T ⟶ L`, as a scheme over `T`, is the base change of the universal family along `f`. -/
private theorem isPullback_comap_ker :
    IsPullback (subschemeMap ((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf])))
        (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))
        (le_map_comap _ _) ≫ inv (G.grassmannianHopfIdealLocusFamilyToGrp k).left.toImage)
      (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
          (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
        pullback.snd G.hom g)
      (G.grassmannianHopfIdealLocusFamilyHom k) f := by
  have h₁ := (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.isPullback_subschemeMap_comap
    (G.grassmannianHopfIdealLocusGrp k).X.hom (isPullback_pullbackMap f hf)
  have h₂ : IsPullback (inv (G.grassmannianHopfIdealLocusFamilyToGrp k).left.toImage)
      ((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.subschemeι ≫
        (G.grassmannianHopfIdealLocusGrp k).X.hom)
      (G.grassmannianHopfIdealLocusFamilyHom k) (𝟙 _) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [Category.comp_id, IsIso.inv_comp_eq, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact (Over.w (G.grassmannianHopfIdealLocusFamilyToGrp k)).symm
  simpa only [Category.comp_id, Category.assoc] using h₁.paste_horiz h₂

/-- The subgroup scheme of `G ×_X T` classified by a morphism `f : T ⟶ L` over `X` to the
Hopf-ideal locus, the inverse image of the universal family along `G ×_X T ⟶ G ×_X L`, is finite
and flat over `T` of constant rank `k`, hence finite locally free
(`AlgebraicGeometry.Scheme.Hom.locallyOfFinitePresentation_of_finrank_eq`): it is the base change
along `f` of the universal family. -/
theorem finiteLocallyFree_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left :
    IsFinite (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
          pullback.snd G.hom g) ∧
      AlgebraicGeometry.Flat (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
          pullback.snd G.hom g) ∧
      ∀ x, (((G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf]))).subschemeι ≫
          pullback.snd G.hom g).finrank x = k :=
  ⟨MorphismProperty.of_isPullback (isPullback_comap_ker f hf) inferInstance,
    MorphismProperty.of_isPullback (isPullback_comap_ker f hf) inferInstance,
    fun x ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_comap_ker f hf) x).trans
      (G.finrank_grassmannianHopfIdealLocusFamilyHom k _)⟩

end Forward

/-- **Closed subgroup schemes of base changes of `G` are classified by the Hopf-ideal locus.** Let
`L` be the closed subscheme of Hopf ideals of `G(k, π_* 𝒪_G)`, `Z ⊆ G ×_X L` the universal family
over it and `g : T ⟶ X`. A closed subgroup scheme `V(J)` of the base change `G ×_X T`, finite
locally free of constant rank `k` over `T`, is the inverse image of `Z` along
`G ×_X T ⟶ G ×_X L` for exactly one morphism `f : T ⟶ L` over `X`. -/
theorem existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_map_eq
    {T : Scheme.{u}} (g : T ⟶ X) (J : (Limits.pullback G.hom g).IdealSheafData)
    [IsFinite (J.subschemeι ≫ pullback.snd G.hom g)]
    [AlgebraicGeometry.Flat (J.subschemeι ≫ pullback.snd G.hom g)]
    (hJ : ∃ _ : GrpObj (Over.mk (J.subschemeι ≫ pullback.snd G.hom g)),
      IsMonHom (Over.homMk J.subschemeι :
        Over.mk (J.subschemeι ≫ pullback.snd G.hom g) ⟶ (Over.pullback g).obj G))
    (hk : ∀ x, (J.subschemeι ≫ pullback.snd G.hom g).finrank x = k) :
    ∃! f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme,
      ∃ hf : f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k = g,
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f (𝟙 _) (by simp) (by simp [hf])) = J := by
  -- `V(J)` is classified by a section `s` of the Hopf-ideal locus `L_T` of `G ×_X T`; the
  -- instances are restated for the structure morphism of `G ×_X T` as an object over `T`, and
  -- finite presentation follows from the constant rank
  have : IsFinite (J.subschemeι ≫ ((Over.pullback g).obj G).hom) := ‹_›
  have : AlgebraicGeometry.Flat (J.subschemeι ≫ ((Over.pullback g).obj G).hom) := ‹_›
  have : LocallyOfFinitePresentation (J.subschemeι ≫ ((Over.pullback g).obj G).hom) :=
    Scheme.Hom.locallyOfFinitePresentation_of_finrank_eq _ hk
  obtain ⟨s, ⟨hs, hsJ⟩, -⟩ :=
    existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_eq
      ((Over.pullback g).obj G) J hJ hk
  have hw := (G.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus g k).w
  have hf : (s ≫ G.pullbackGrassmannianHopfIdealLocusHom g k) ≫
      (G.grassmannianHopfIdealLocus k).subschemeι ≫ Scheme.Modules.grassmannianToBase _ k = g := by
    rw [Category.assoc, hw, ← Category.assoc, hs, Category.id_comp]
  -- both inverse images are those of universal quotient closed subschemes, and the one of
  -- `G ×_X T` is the inverse image of the one of `G`
  have hJ' : (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
      (pullback.map G.hom g G.hom _ (𝟙 _) (s ≫ G.pullbackGrassmannianHopfIdealLocusHom g k) (𝟙 _)
        (by simp) (by simp [hf])) = J := by
    rw [← hsJ, comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left,
      comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left,
      ← G.comap_pullbackGrassmannianPullbackHom_grassmannianUniversalIdeal g k, ← comap_comp]
    congr 1
    exact pullback.hom_ext (by simp) (by simp)
  refine ⟨s ≫ G.pullbackGrassmannianHopfIdealLocusHom g k, ⟨hf, hJ'⟩, fun f' ⟨hf', h'⟩ ↦ ?_⟩
  exact grassmannianHopfIdealLocus_hom_ext hf' hf (h'.trans hJ'.symm)

variable (G k) in
/-- **The Hopf-ideal locus classifies finite locally free subgroup schemes of rank `k`.** Let `L`
be the closed subscheme of Hopf ideals of `G(k, π_* 𝒪_G)` and `g : T ⟶ X`. The morphisms
`f : T ⟶ L` over `X` correspond to the closed subgroup schemes `V(J)` of the base change `G ×_X T`
which are finite locally free of constant rank `k` over `T`: `f` goes to the inverse image of the
universal family over `L` along `G ×_X T ⟶ G ×_X L`
(`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv_apply_coe`). -/
noncomputable def grassmannianHopfIdealLocusHomEquiv {T : Scheme.{u}} (g : T ⟶ X) :
    {f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme //
        f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = g} ≃
      {J : (Limits.pullback G.hom g).IdealSheafData //
        (∃ _ : GrpObj (Over.mk (J.subschemeι ≫ pullback.snd G.hom g)),
          IsMonHom (Over.homMk J.subschemeι :
            Over.mk (J.subschemeι ≫ pullback.snd G.hom g) ⟶ (Over.pullback g).obj G)) ∧
        IsFinite (J.subschemeι ≫ pullback.snd G.hom g) ∧
        AlgebraicGeometry.Flat (J.subschemeι ≫ pullback.snd G.hom g) ∧
        ∀ x, (J.subschemeι ≫ pullback.snd G.hom g).finrank x = k} :=
  Equiv.ofBijective
    (fun f ↦ ⟨(G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f.val (𝟙 _) (by simp) (by simp [f.property])),
      exists_grpObj_isMonHom_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left f.val f.property,
      finiteLocallyFree_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left f.val f.property⟩)
    ⟨fun f₁ f₂ h ↦ Subtype.ext (grassmannianHopfIdealLocus_hom_ext f₁.property f₂.property
        (congrArg Subtype.val h)),
      fun J ↦ by
        obtain ⟨hJ, _, _, hk⟩ := J.property
        obtain ⟨f, ⟨hf, hfJ⟩, -⟩ :=
          existsUnique_comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_map_eq g J.val
            hJ hk
        exact ⟨⟨f, hf⟩, Subtype.ext hfJ⟩⟩

/-- `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv` sends a morphism `f : T ⟶ L` to the
inverse image of the universal family over `L` along `G ×_X T ⟶ G ×_X L`. -/
@[simp]
theorem grassmannianHopfIdealLocusHomEquiv_apply_coe {T : Scheme.{u}} (g : T ⟶ X)
    (f : {f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme //
        f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = g}) :
    (G.grassmannianHopfIdealLocusHomEquiv k g f).val =
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f.val (𝟙 _) (by simp) (by simp [f.property])) :=
  (rfl)

/-- `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv` is natural in `T`: for `h : T' ⟶ T`,
the subgroup scheme of `G ×_X T'` classified by `h ≫ f` is the inverse image, along
`G ×_X T' ⟶ G ×_X T`, of the subgroup scheme of `G ×_X T` classified by `f`. -/
theorem grassmannianHopfIdealLocusHomEquiv_comp_coe {T T' : Scheme.{u}} (g : T ⟶ X) (h : T' ⟶ T)
    (f : {f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme //
        f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = g}) :
    (G.grassmannianHopfIdealLocusHomEquiv k (h ≫ g) ⟨h ≫ f.val, by simp [f.property]⟩).val =
      (G.grassmannianHopfIdealLocusHomEquiv k g f).val.comap
        (pullback.map G.hom (h ≫ g) G.hom g (𝟙 _) h (𝟙 _) (by simp) (by simp)) := by
  rw [grassmannianHopfIdealLocusHomEquiv_apply_coe, grassmannianHopfIdealLocusHomEquiv_apply_coe,
    comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left,
    comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left, ← comap_comp]
  congr 1
  exact pullback.hom_ext (by simp) (by simp)

/-- The inverse of `CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv` sends a closed subgroup
scheme `V(J)` of `G ×_X T` to the unique morphism `f : T ⟶ L` over `X` along which the inverse
image of the universal family over `L` is `V(J)`. -/
theorem grassmannianHopfIdealLocusHomEquiv_symm_apply_eq_iff {T : Scheme.{u}} (g : T ⟶ X)
    (J : {J : (Limits.pullback G.hom g).IdealSheafData //
        (∃ _ : GrpObj (Over.mk (J.subschemeι ≫ pullback.snd G.hom g)),
          IsMonHom (Over.homMk J.subschemeι :
            Over.mk (J.subschemeι ≫ pullback.snd G.hom g) ⟶ (Over.pullback g).obj G)) ∧
        IsFinite (J.subschemeι ≫ pullback.snd G.hom g) ∧
        AlgebraicGeometry.Flat (J.subschemeι ≫ pullback.snd G.hom g) ∧
        ∀ x, (J.subschemeι ≫ pullback.snd G.hom g).finrank x = k})
    (f : {f : T ⟶ (G.grassmannianHopfIdealLocus k).subscheme //
        f ≫ (G.grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k = g}) :
    (G.grassmannianHopfIdealLocusHomEquiv k g).symm J = f ↔
      (G.grassmannianHopfIdealLocusFamilyToGrp k).left.ker.comap
        (pullback.map G.hom g G.hom _ (𝟙 _) f.val (𝟙 _) (by simp) (by simp [f.property])) =
          J.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, grassmannianHopfIdealLocusHomEquiv_apply_coe, eq_comm]

end CategoryTheory.Over
