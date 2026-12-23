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
fppf sheaf (`CategoryTheory.Sheaf.isSheaf_obj_piXPullback_of_le`, Stacks, Lemma 59.39.2), the
comparison `π_X⁻¹ F ⟶ ε_* a_X⁻¹ F` (`AlgebraicGeometry.Scheme.piXPullbackToAXPullback`), which is
the unit of fppf sheafification at `π_X⁻¹ F`, is an isomorphism
(`AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`).

As `π_X⁻¹` is fully faithful, so is `a_X⁻¹`: the unit `F ⟶ a_{X,*} a_X⁻¹ F` of the adjunction
`a_X⁻¹ ⊣ a_{X,*}` is an isomorphism (`AlgebraicGeometry.Scheme.isIso_aXAdjunction_unit`), that is,
restricting `a_X⁻¹ F` back to the small étale site recovers `F` (Stacks, Lemma 59.100.2).

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_piXPullbackToAXPullback`: `π_X⁻¹ F ≅ ε_* a_X⁻¹ F`.
* `AlgebraicGeometry.Scheme.aXPullbackObjIso`: `a_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)`.
* `AlgebraicGeometry.Scheme.isIso_aXAdjunction_unit`,
  `AlgebraicGeometry.Scheme.aXPullbackFullyFaithful`: `a_X⁻¹` is fully faithful.

## References

* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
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
    ⟨P.obj, F.isSheaf_obj_piXPullback_of_le fppfTopology_le_fpqcTopology⟩
  have : IsIso ((epsilonFppfEtaleAdjunction X A).unit.app P) :=
    (epsilonFppfEtaleAdjunction X A).isIso_unit_app_of_iso
      (Y := P) (X := P') (Iso.refl _)
  rw [piXPullbackToAXPullback_eq]
  infer_instance

instance isIso_piXPullbackToAXPullback_hom_app (F : Sheaf (smallEtaleTopology X) A)
    (T : (Over X)ᵒᵖ) : IsIso ((piXPullbackToAXPullback A F).hom.app T) :=
  inferInstanceAs (IsIso (((sheafToPresheaf _ A).map (piXPullbackToAXPullback A F)).app T))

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
noncomputable def aXPullbackFullyFaithful : (aXPullback X A).FullyFaithful :=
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
