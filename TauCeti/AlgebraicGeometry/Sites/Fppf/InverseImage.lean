/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.FpqcSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fppf.GeometricPoint

/-!
# Sections of the inverse image of `a_X`

Let `X` be a scheme and `a_X : (Sch/X)_fppf → X_ét` the comparison morphism of topoi of
`TauCeti/AlgebraicGeometry/Sites/Fppf/EtaleComparison.lean`. For a sheaf `F` on the small étale
site of `X` and an `X`-scheme `f : T ⟶ X`, this file proves Stacks, Lemma 59.100.1:
`a_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)` (`AlgebraicGeometry.Scheme.aXPullbackObjIso`).

The inverse image `a_X⁻¹ F` is the fppf sheafification of the inverse image `π_X⁻¹ F` of `F` to
the big étale site (`AlgebraicGeometry.Scheme.aXPullbackIsoComp`), whose sections over `T` are
`Γ(T_ét, f⁻¹ F)` (`AlgebraicGeometry.Scheme.piXPullbackObjIso`). Since `π_X⁻¹ F` is already an
fppf sheaf (`CategoryTheory.Sheaf.isSheaf_piXPullback_of_le`, Stacks, Lemma 59.39.2), the
comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` (`AlgebraicGeometry.Scheme.piXPullbackToAXPullback`), which is
the unit of fppf sheafification at `π_X⁻¹ F`, is an isomorphism
(`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`).

In terms of the two classes of sheaves through which Stacks, Lemma 59.100.5 compares étale and
fppf cohomology, `A'_X`, the essential image of `π_X⁻¹`, and `A_X`, the essential image of
`a_X⁻¹`: the sheaves in `A'_X` are fppf sheaves
(`AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`, Cohomology on Sites,
Situation 21.30.1 (3)), and a big fppf sheaf lies in `A_X` exactly when its underlying big étale
sheaf lies in `A'_X` (`AlgebraicGeometry.Scheme.essImage_aXPullback_iff`, Lemma 21.30.2 (1)).

As `π_X⁻¹` is fully faithful, so is `a_X⁻¹`: the unit `F ⟶ a_{X,*} a_X⁻¹ F` of the adjunction
`a_X⁻¹ ⊣ a_{X,*}` is an isomorphism (`AlgebraicGeometry.Scheme.isIso_aXAdjunction_unit`), that is,
restricting `a_X⁻¹ F` back to the small étale site recovers `F` (Stacks, Lemma 59.100.2).

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`: `π_X⁻¹ F ≅ ε_* a_X⁻¹ F`.
* `AlgebraicGeometry.Scheme.isSheaf_of_essImage_piXPullback`: sheaves in `A'_X` are fppf sheaves.
* `AlgebraicGeometry.Scheme.essImage_aXPullback_iff`: `G ∈ A_X ↔ ε_* G ∈ A'_X`.
* `AlgebraicGeometry.Scheme.aXPullbackObjIso`: `a_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)`, natural in `F`
  (`AlgebraicGeometry.Scheme.aXPullbackObjIso_hom_naturality`) and compatible with restriction to
  étale `T`-schemes (`AlgebraicGeometry.Scheme.aXPullbackObjIso_inv_comp_map`).
* `AlgebraicGeometry.Scheme.isIso_aXAdjunction_unit`,
  `AlgebraicGeometry.Scheme.fullyFaithfulAXPullback`: `a_X⁻¹` is fully faithful.

## References

* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H).
* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*, Situation 21.30.1 and Lemma 21.30.2.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
  [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
  [∀ T : Scheme.{u}, (piXPushforward T A).IsRightAdjoint]
  [∀ {T : Scheme.{u}} (f : T ⟶ X), (f.smallEtalePushforward A).IsRightAdjoint]
  [∀ (T : Scheme.{u}) (G : T.Etaleᵒᵖ ⥤ A), (Etale.forget T).op.HasPointwiseRightKanExtension G]
  [∀ T : Scheme.{u}, (smallEtaleTopology T).HasSheafCompose (CategoryTheory.forget A)]
  [(etaleTopology.over X).HasSheafCompose (CategoryTheory.forget A)]
  [ReflectsLimitsOfSize.{u, u + 1} (CategoryTheory.forget A)]
  [(aXPushforward X A).IsRightAdjoint] [HasWeakSheafify (fppfTopology.over X) A]

variable (A) in
/-- **`a_X⁻¹ F` is `π_X⁻¹ F`** (Stacks, Lemma 59.100.1). For a sheaf `F` on the small étale site
of `X`, the comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` from the inverse image of `F` to the big étale site
to its inverse image to the big fppf site is an isomorphism, since `π_X⁻¹ F` is already an fppf
sheaf. -/
instance isIso_piXPullbackToAXPullback (F : Sheaf (smallEtaleTopology X) A) :
    IsIso (piXPullbackToAXPullback A F) := by
  let P := (piXPullback X A).obj F
  -- `P` is the underlying étale sheaf of the fppf sheaf with the same presheaf.
  let P' : Sheaf (fppfTopology.over X) A :=
    ⟨P.obj, F.isSheaf_piXPullback_of_le fppfTopology_le_fpqcTopology⟩
  have : IsIso ((epsilonFppfEtaleAdjunction X A).unit.app P) :=
    (epsilonFppfEtaleAdjunction X A).isIso_unit_app_of_iso
      (Y := P) (X := P') (Iso.refl _)
  rw [piXPullbackToAXPullback_eq]
  infer_instance

instance isIso_piXPullbackToAXPullback_hom_app (F : Sheaf (smallEtaleTopology X) A)
    (T : (Over X)ᵒᵖ) : IsIso ((piXPullbackToAXPullback A F).hom.app T) :=
  inferInstanceAs (IsIso (((sheafToPresheaf _ A).map (piXPullbackToAXPullback A F)).app T))

include FA CA in
omit [(aXPushforward X A).IsRightAdjoint] [HasWeakSheafify (fppfTopology.over X) A] in
/-- **Sheaves in `A'_X` are fppf sheaves** (Cohomology on Sites, Situation 21.30.1 (3), by Stacks,
Lemma 59.100.1): a big étale sheaf isomorphic to `π_X⁻¹ F` is a sheaf for the big fppf topology. -/
theorem isSheaf_of_essImage_piXPullback {G : Sheaf (etaleTopology.over X) A}
    (hG : (piXPullback X A).essImage G) : Presheaf.IsSheaf (fppfTopology.over X) G.obj := by
  obtain ⟨F, ⟨e⟩⟩ := hG
  exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf _ A).mapIso e)).1
    (F.isSheaf_piXPullback_of_le fppfTopology_le_fpqcTopology)

include FA CA in
/-- **The class `A_X` of sheaves `a_X⁻¹ F` through `ε_*`** (Cohomology on Sites, Lemma 21.30.2 (1)).
A big fppf sheaf is isomorphic to `a_X⁻¹ F` for an étale sheaf `F` on `X` exactly when its
underlying big étale sheaf is isomorphic to `π_X⁻¹ F'` for an étale sheaf `F'` on `X`. -/
theorem essImage_aXPullback_iff (G : Sheaf (fppfTopology.over X) A) :
    (aXPullback X A).essImage G ↔
      (piXPullback X A).essImage ((epsilonFppfEtalePushforward X A).obj G) := by
  -- `ε_* a_X⁻¹ F ≅ π_X⁻¹ F` (Stacks, Lemma 59.100.1); conversely a big fppf sheaf is the fppf
  -- sheafification of its underlying étale sheaf, while `a_X⁻¹ = ε⁻¹ ∘ π_X⁻¹`.
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F, ⟨asIso (piXPullbackToAXPullback A F) ≪≫
      (epsilonFppfEtalePushforward X A).mapIso e⟩⟩
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F, ⟨(aXPullbackIsoComp X A).app F ≪≫ (epsilonFppfEtalePullback X A).mapIso e ≪≫
      asIso ((epsilonFppfEtaleAdjunction X A).counit.app G)⟩⟩

/-- **Sections of `a_X⁻¹ F`** (Stacks, Lemma 59.100.1). For a sheaf `F` on the small étale site of
`X` and an `X`-scheme `f : T ⟶ X`, the sections of the big fppf sheaf `a_X⁻¹ F` over `T` are the
global sections of the small étale inverse image `f⁻¹ F` on `T`:
`a_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)`. -/
noncomputable def aXPullbackObjIso {T : Scheme.{u}} (f : T ⟶ X)
    (F : Sheaf (smallEtaleTopology X) A) :
    ((aXPullback X A).obj F).obj.obj (op (Over.mk f)) ≅
      ((f.smallEtalePullback A).obj F).obj.obj (op (Etale.mk (𝟙 T))) :=
  (asIso ((piXPullbackToAXPullback A F).hom.app (op (Over.mk f)))).symm ≪≫ piXPullbackObjIso A f F

/-- `aXPullbackObjIso` is compatible with the identification `piXPullbackObjIso` of the sections
of `π_X⁻¹ F` over `T` with `Γ(T_ét, f⁻¹ F)`, through the comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F`. -/
@[reassoc]
theorem piXPullbackToAXPullback_app_aXPullbackObjIso_hom {T : Scheme.{u}} (f : T ⟶ X)
    (F : Sheaf (smallEtaleTopology X) A) :
    (piXPullbackToAXPullback A F).hom.app (op (Over.mk f)) ≫ (aXPullbackObjIso f F).hom =
      (piXPullbackObjIso A f F).hom :=
  -- The source of `aXPullbackObjIso` is that of the component only up to unfolding `ε_*`, so
  -- `simp` does not see the composite; its `hom` is `inv` of the component by definition.
  IsIso.hom_inv_id_assoc _ _

/-- The inverse of `aXPullbackObjIso` is the inverse of `piXPullbackObjIso` followed by the
comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F`. -/
theorem aXPullbackObjIso_inv {T : Scheme.{u}} (f : T ⟶ X) (F : Sheaf (smallEtaleTopology X) A) :
    (aXPullbackObjIso f F).inv =
      (piXPullbackObjIso A f F).inv ≫ (piXPullbackToAXPullback A F).hom.app (op (Over.mk f)) := by
  -- Definitional, by `Iso.trans_inv`, `Iso.symm_inv` and `asIso_hom`. The source of the comparison
  -- is that of `aXPullbackObjIso` only up to unfolding `ε_*`, so `rw` cannot apply these lemmas.
  rw [aXPullbackObjIso]; rfl

/-- `aXPullbackObjIso` is natural in the étale sheaf `F`. -/
@[reassoc]
theorem aXPullbackObjIso_hom_naturality {T : Scheme.{u}} (f : T ⟶ X)
    {F G : Sheaf (smallEtaleTopology X) A} (φ : F ⟶ G) :
    ((aXPullback X A).map φ).hom.app (op (Over.mk f)) ≫ (aXPullbackObjIso f G).hom =
      (aXPullbackObjIso f F).hom ≫
        ((f.smallEtalePullback A).map φ).hom.app (op (Etale.mk (𝟙 T))) := by
  -- The components of `ε_*` of a morphism of fppf sheaves are those of the morphism, but only up
  -- to unfolding `sheafPushforwardContinuous`, so `rw` and `simp` reject the composites below as
  -- ill-typed at reducible transparency: the naturality square of the comparison is stated by
  -- hand and the equations are chained as terms.
  have h : (piXPullbackToAXPullback A F).hom.app (op (Over.mk f)) ≫
      ((aXPullback X A).map φ).hom.app (op (Over.mk f)) =
        ((piXPullback X A).map φ).hom.app (op (Over.mk f)) ≫
          (piXPullbackToAXPullback A G).hom.app (op (Over.mk f)) :=
    (NatTrans.congr_app (congrArg (fun ψ ↦ ψ.hom) (piXPullbackToAXPullback_naturality A φ))
      (op (Over.mk f))).symm
  refine (cancel_epi ((piXPullbackToAXPullback A F).hom.app (op (Over.mk f)))).1 ?_
  exact (Category.assoc _ _ _).symm.trans ((h =≫ _).trans ((Category.assoc _ _ _).trans
    ((_ ≫= piXPullbackToAXPullback_app_aXPullbackObjIso_hom f G).trans
      ((piXPullbackObjIso_hom_naturality A f φ).trans
        (((piXPullbackToAXPullback_app_aXPullbackObjIso_hom f F).symm =≫ _).trans
          (Category.assoc _ _ _))))))

/-- **`aXPullbackObjIso` is compatible with restriction to étale `T`-schemes.** For an étale
`T`-scheme `V`, sending a section of `f⁻¹ F` over `T` to `a_X⁻¹ F (T)` and restricting it to the
`X`-scheme `V → T → X` is restricting it to `V` and sending it to `a_X⁻¹ F (V)` through
`π_X⁻¹ F (V)`. -/
@[reassoc]
theorem aXPullbackObjIso_inv_comp_map {T : Scheme.{u}} (f : T ⟶ X)
    (F : Sheaf (smallEtaleTopology X) A) (V : T.Etale) (φ : V ⟶ Etale.mk (𝟙 T)) :
    (aXPullbackObjIso f F).inv ≫ ((aXPullback X A).obj F).obj.map
        (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op =
      ((f.smallEtalePullback A).obj F).obj.map φ.op ≫
        ((piXPullbackRestrictIso A f).inv.app F).hom.app (op V) ≫
          (piXPullbackToAXPullback A F).hom.app (op (Over.mk (V.hom ≫ f))) := by
  -- As in `aXPullbackObjIso_hom_naturality`, the naturality square of the comparison is stated
  -- by hand and the equations are chained as terms.
  have h : (piXPullbackToAXPullback A F).hom.app (op (Over.mk f)) ≫
      ((aXPullback X A).obj F).obj.map (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op =
        ((piXPullback X A).obj F).obj.map
            (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op ≫
          (piXPullbackToAXPullback A F).hom.app (op (Over.mk (V.hom ≫ f))) :=
    ((piXPullbackToAXPullback A F).hom.naturality _).symm
  -- The restriction of `π_X⁻¹ F` along `V → T`, transported to `f⁻¹ F`.
  let e := ((sheafToPresheaf _ _).mapIso ((piXPullbackRestrictIso A f).app F)).app (op V)
  have hπ : (piXPullbackObjIso A f F).inv ≫ ((piXPullback X A).obj F).obj.map
        (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op =
      ((f.smallEtalePullback A).obj F).obj.map φ.op ≫ e.inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv e).2 (piXPullbackObjIso_hom_comp_map A f F V φ).symm
      |>.trans (Category.assoc _ _ _))
  rw [aXPullbackObjIso_inv]
  exact (Category.assoc _ _ _).trans ((_ ≫= h).trans ((Category.assoc _ _ _).symm.trans
    ((hπ =≫ _).trans (Category.assoc _ _ _))))

variable (X A) in
/-- **`a_X⁻¹` is fully faithful** (Stacks, Lemma 59.100.2). The unit `F ⟶ a_{X,*} a_X⁻¹ F` of
the adjunction `a_X⁻¹ ⊣ a_{X,*}` is an isomorphism: restricting `a_X⁻¹ F` to the small étale site
of `X` recovers `F`. It is the unit of `π_X⁻¹ ⊣ π_{X,*}`, an isomorphism, followed by the direct
image of the isomorphism `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F`. -/
instance isIso_aXAdjunction_unit : IsIso (aXAdjunction X A).unit := by
  have (F : Sheaf (smallEtaleTopology X) A) : IsIso ((aXAdjunction X A).unit.app F) := by
    have : IsIso ((aXAdjunction X A).unit.app F ≫ (aXPushforwardIsoComp X A).hom.app _) := by
      rw [← unit_map_piXPullbackToAXPullback A F]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((aXPushforwardIsoComp X A).hom.app _)
  exact NatIso.isIso_of_isIso_app _

variable (X A) in
/-- The inverse image `a_X⁻¹` of sheaves on the small étale site of `X` to the big fppf site is
fully faithful. -/
noncomputable def fullyFaithfulAXPullback : (aXPullback X A).FullyFaithful :=
  (aXAdjunction X A).fullyFaithfulLOfIsIsoUnit

/- The results apply to abelian sheaves with coefficients in `AddCommGrpCat.{u + 1}`, the
coefficients of big fppf cohomology: the inverse image `a_X⁻¹` and fppf sheafification exist, and
the forgetful functor preserves filtered colimits of size `u` and reflects limits. -/
example (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    IsIso (piXPullbackToAXPullback AddCommGrpCat.{u + 1} F) ∧
      IsIso (aXAdjunction X AddCommGrpCat.{u + 1}).unit :=
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  letI : ReflectsLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    reflectsLimits_of_reflectsIsomorphisms
  ⟨isIso_piXPullbackToAXPullback AddCommGrpCat.{u + 1} F,
    isIso_aXAdjunction_unit X AddCommGrpCat.{u + 1}⟩

end AlgebraicGeometry.Scheme
