/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Pushforward
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import TauCeti.CategoryTheory.Adjunction.WeakSerre
public import TauCeti.CategoryTheory.Sites.CoverLifting
public import TauCeti.CategoryTheory.Sites.Pullback.RepresentablyFlat
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.Sites.Point.Corepresentable

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# The comparison morphism from the big étale site of a scheme to its small étale site

Let `X` be a scheme. The inclusion `Etale.forget X : X.Etale ⥤ Over X` of étale `X`-schemes among
all `X`-schemes is continuous and cocontinuous from the small étale topology to the big étale
topology, and fully faithful. It induces the morphism of topoi `π_X : (Sch/X)_ét → X_ét`, described
through its direct image `AlgebraicGeometry.Scheme.piXPushforward X A`, the restriction of a big
étale sheaf to the étale `X`-schemes, and its inverse image
`AlgebraicGeometry.Scheme.piXPullback X A`, Mathlib's `CategoryTheory.Functor.sheafPullback`
along the inclusion (`AlgebraicGeometry.Scheme.piXAdjunction`).

Since the inclusion is fully faithful, continuous and cocontinuous, the unit `F ⟶ π_{X,*} π_X⁻¹ F`
is an isomorphism (`CategoryTheory.Functor.isIso_sheafAdjunctionContinuous_unit`), so the inverse
image is fully faithful (`AlgebraicGeometry.Scheme.fullyFaithfulPiXPullback`): on an étale
`X`-scheme `V`, `π_X⁻¹ F (V) = F (V)`.

Both functors of `π_X` are exact, as used in the proof of Stacks, Lemma 59.99.4. The inclusion
preserves finite limits, so the left Kan extension along it, and with it the inverse image, is left
exact (`AlgebraicGeometry.Scheme.preservesFiniteLimits_piXPullback`, by
`CategoryTheory.Functor.preservesFiniteLimits_sheafPullback_of_representablyFlat`). Restriction
along the cocontinuous inclusion has a right adjoint, the right Kan extension, so the direct image
is right exact (`AlgebraicGeometry.Scheme.preservesFiniteColimits_piXPushforward`). As `π_X⁻¹` is
moreover fully faithful, its essential image `A'_X`, the big étale sheaves of the form `π_X⁻¹ F`,
is a weak Serre subcategory of the abelian big étale sheaves (Stacks, Lemma 59.100.5): it is closed
under kernels and cokernels (`CategoryTheory.Functor.isClosedUnderKernels_essImage`,
`CategoryTheory.Functor.isClosedUnderCokernels_essImage`) and under extensions
(`AlgebraicGeometry.Scheme.isClosedUnderExtensions_essImage_piXPullback`).

For a morphism `f : T ⟶ X`, the morphism `π` is compatible with base change: the direct images
commute with the small étale direct image along `f` and the big direct image along `f`
(`AlgebraicGeometry.Scheme.piXPushforwardBaseChangeIso`), hence so do the inverse images
(`AlgebraicGeometry.Scheme.piXPullbackBaseChangeIso`). So `A'_X` is stable under base change
(`AlgebraicGeometry.Scheme.essImage_piXPullback_overMapPullback`, Cohomology on Sites,
Situation 21.30.1 (2)). Combining the two, restricting `π_X⁻¹ F`
along `i_f : T.Etale ⥤ Over X`, `(V → T) ↦ (V → T → X)`, is the small étale inverse image
`f⁻¹ F` (`AlgebraicGeometry.Scheme.piXPullbackRestrictIso`), and in particular
`π_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)` (`AlgebraicGeometry.Scheme.piXPullbackObjIso`), the formula of
Stacks, Lemma 59.39.2 for the étale topology.

For a geometric point `t : Spec Ω ⟶ X` with `Ω` separably closed, the only covering sieve of the
`X`-scheme `t` in the big étale site of `X` is the maximal one
(`AlgebraicGeometry.Scheme.eq_top_of_mem_etaleTopology_over_of_isSepClosed`), so
`T ↦ Hom_X(Spec Ω, T)` is a point of the big étale site of `X`
(`CategoryTheory.GrothendieckTopology.Point.ofEqTop`) restricting to Mathlib's point
`AlgebraicGeometry.Scheme.pointSmallEtale t` of the small étale site. Hence the sections of
`π_X⁻¹ F` over `t` are the stalk `F_t` (`AlgebraicGeometry.Scheme.piXPullbackCompEvaluationIso`).

The big fppf comparison `a_X : (Sch/X)_fppf → X_ét` of
`TauCeti/AlgebraicGeometry/Sites/Fppf/EtaleComparison.lean` factors as `π_X ∘ ε`. Since `π_X⁻¹ F`
is an fpqc sheaf (`CategoryTheory.Sheaf.isSheaf_piXPullback_comp_forget_fpqcTopology`, in
`TauCeti/AlgebraicGeometry/Sites/Etale/FpqcSheaf.lean`), Stacks, Lemma 59.100.1 identifies
`a_X⁻¹ F` with `π_X⁻¹ F` (`AlgebraicGeometry.Scheme.aXPullbackObjIso`, in
`TauCeti/AlgebraicGeometry/Sites/Fppf/InverseImage.lean`).

## Main declarations

* `AlgebraicGeometry.Scheme.piXPushforward`, `AlgebraicGeometry.Scheme.piXPullback`,
  `AlgebraicGeometry.Scheme.piXAdjunction`: the morphism `π_X`.
* `AlgebraicGeometry.Scheme.fullyFaithfulPiXPullback`: its inverse image is fully faithful.
* `AlgebraicGeometry.Scheme.preservesFiniteLimits_piXPullback`,
  `AlgebraicGeometry.Scheme.preservesFiniteColimits_piXPushforward`: both functors of `π_X` are
  exact.
* `AlgebraicGeometry.Scheme.isClosedUnderExtensions_essImage_piXPullback`: `A'_X` is closed under
  extensions, hence a weak Serre subcategory.
* `AlgebraicGeometry.Scheme.piXPushforwardBaseChangeIso`,
  `AlgebraicGeometry.Scheme.piXPullbackBaseChangeIso`: compatibility with base change.
* `AlgebraicGeometry.Scheme.essImage_piXPullback_overMapPullback`: `A'_X` is stable under base
  change.
* `AlgebraicGeometry.Scheme.piXPullbackRestrictIso`, `AlgebraicGeometry.Scheme.piXPullbackObjIso`:
  the sections of `π_X⁻¹ F` over an `X`-scheme `f : T ⟶ X` are the sections of `f⁻¹ F` over `T`.
  `AlgebraicGeometry.Scheme.unit_piXPullbackRestrictIso_inv` characterizes the former through the
  adjunction units, `AlgebraicGeometry.Scheme.piXPullbackObjIso_hom` relates the two, and the
  identification is natural in `F` (`AlgebraicGeometry.Scheme.piXPullbackObjIso_hom_naturality`)
  and compatible with restriction to étale `T`-schemes
  (`AlgebraicGeometry.Scheme.piXPullbackObjIso_hom_comp_map`).
* `AlgebraicGeometry.Scheme.piXPullbackCompEvaluationIso`: the sections of `π_X⁻¹ F` over a
  geometric point `t` with separably closed residue field are the stalk `F_t`, with its action
  on germs given by `AlgebraicGeometry.Scheme.unit_map_piXPullbackCompEvaluationIso_hom`, so
  every such section is the restriction of a section of `F` over an étale `X`-scheme
  (`AlgebraicGeometry.Scheme.exists_piXPullback_map_unit_eq`).

## References

* [Stacks Project, Lemma 59.39.2](https://stacks.math.columbia.edu/tag/09XN).
* [Stacks Project, Lemma 59.99.4](https://stacks.math.columbia.edu/tag/0DDI).
* [Stacks Project, Lemma 59.100.5](https://stacks.math.columbia.edu/tag/0F0H).
* [Stacks Project, Section 21.30](https://stacks.math.columbia.edu/tag/0EZ1), *Comparing two
  topologies*, Situation 21.30.1.
* [Stacks Project, Section 59.100](https://stacks.math.columbia.edu/tag/0DDK), *Comparing
  fppf and étale topologies*.
-/

public section

universe v' u u'

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (A : Type u') [Category.{v'} A]

/-- The direct image of the morphism of topoi `π_X : (Sch/X)_ét → X_ét`: the restriction of a big
étale sheaf on `X`-schemes to the étale `X`-schemes. -/
abbrev piXPushforward : Sheaf (etaleTopology.over X) A ⥤ Sheaf (smallEtaleTopology X) A :=
  (Etale.forget X).sheafPushforwardContinuous A (smallEtaleTopology X) (etaleTopology.over X)

section Pullback

variable [(piXPushforward X A).IsRightAdjoint]

/-- The inverse image of the morphism of topoi `π_X : (Sch/X)_ét → X_ét`, Mathlib's pullback of
sheaves along the inclusion of étale `X`-schemes among all `X`-schemes. -/
noncomputable abbrev piXPullback :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (etaleTopology.over X) A :=
  (Etale.forget X).sheafPullback A (smallEtaleTopology X) (etaleTopology.over X)

/-- The inverse image of `π_X` is left adjoint to its direct image. -/
noncomputable abbrev piXAdjunction : piXPullback X A ⊣ piXPushforward X A :=
  (Etale.forget X).sheafAdjunctionContinuous A (smallEtaleTopology X) (etaleTopology.over X)

variable [∀ F : X.Etaleᵒᵖ ⥤ A, (Etale.forget X).op.HasPointwiseRightKanExtension F]

/- The unit `F ⟶ π_{X,*} π_X⁻¹ F` is an isomorphism, as the inclusion of étale `X`-schemes is
fully faithful, continuous and cocontinuous. -/
example : IsIso (piXAdjunction X A).unit := inferInstance

/-- **The inverse image of `π_X` is fully faithful.** -/
noncomputable def fullyFaithfulPiXPullback : (piXPullback X A).FullyFaithful :=
  (piXAdjunction X A).fullyFaithfulLOfIsIsoUnit

/-- The inverse image of `π_X` is full. -/
instance full_piXPullback : (piXPullback X A).Full := (fullyFaithfulPiXPullback X A).full

/-- The inverse image of `π_X` is faithful. -/
instance faithful_piXPullback : (piXPullback X A).Faithful :=
  (fullyFaithfulPiXPullback X A).faithful

end Pullback

/-! ### Exactness of `π_X` -/

section Exactness

/-- **The inverse image of `π_X` is left exact**, for coefficients with finite limits, colimits of
size `(u, u + 1)` and exact filtered colimits of that size, provided big étale sheafification is
left exact. In particular this applies to `AddCommGrpCat.{u + 1}`. -/
instance preservesFiniteLimits_piXPullback [(piXPushforward X A).IsRightAdjoint]
    [HasFiniteLimits A] [HasColimitsOfSize.{u, u + 1} A] [AB5OfSize.{u, u + 1} A]
    [HasSheafify (etaleTopology.over X) A] :
    PreservesFiniteLimits (piXPullback X A) :=
  (Etale.forget X).preservesFiniteLimits_sheafPullback_of_representablyFlat _ _

/-- **The direct image of `π_X` is right exact**, when the right Kan extensions along the
inclusion of étale `X`-schemes among all `X`-schemes exist. -/
instance preservesFiniteColimits_piXPushforward
    [∀ F : X.Etaleᵒᵖ ⥤ A, (Etale.forget X).op.HasPointwiseRightKanExtension F] :
    PreservesFiniteColimits (piXPushforward X A) := by
  -- As the inclusion is cocontinuous, restriction is left adjoint to the right Kan extension.
  have := ((Etale.forget X).sheafAdjunctionCocontinuous A (smallEtaleTopology X)
    (etaleTopology.over X)).leftAdjoint_preservesColimits
  infer_instance

/-! ### The class `A'_X` of sheaves `π_X⁻¹ F` -/

section WeakSerre

variable [Abelian A] [HasSheafify (etaleTopology.over X) A]
  [HasColimitsOfSize.{u, u + 1} A] [AB5OfSize.{u, u + 1} A]
  [∀ F : X.Etaleᵒᵖ ⥤ A, (Etale.forget X).op.HasPointwiseRightKanExtension F]
  [(piXPushforward X A).IsRightAdjoint]

/- The inverse image `π_X⁻¹` is fully faithful (`fullyFaithfulPiXPullback`) and exact, so its
essential image `A'_X` is closed under kernels and cokernels, by
`CategoryTheory.Functor.isClosedUnderKernels_essImage` and
`CategoryTheory.Functor.isClosedUnderCokernels_essImage`. -/
example [HasSheafify (smallEtaleTopology X) A] :
    (piXPullback X A).essImage.IsClosedUnderKernels ∧
    (piXPullback X A).essImage.IsClosedUnderCokernels :=
  ⟨inferInstance, inferInstance⟩

/-- **The sheaves `π_X⁻¹ F` are closed under extensions** (Stacks, Lemma 59.100.5): an extension of
`π_X⁻¹ F'` by `π_X⁻¹ F` on the big étale site of `X` is isomorphic to `π_X⁻¹ F''` for an étale
sheaf `F''` on `X`. Together with the closure under kernels and cokernels, the essential image
`A'_X` of `π_X⁻¹` is a weak Serre subcategory of the abelian big étale sheaves. -/
instance isClosedUnderExtensions_essImage_piXPullback :
    (piXPullback X A).essImage.IsClosedUnderExtensions :=
  (piXAdjunction X A).isClosedUnderExtensions_essImage

end WeakSerre

/- The exactness of `π_X` and the weak Serre property of `A'_X` apply to abelian sheaves with
coefficients in `AddCommGrpCat.{u + 1}`, the coefficients of big fppf cohomology. -/
example : PreservesFiniteLimits (piXPullback X AddCommGrpCat.{u + 1}) ∧
    PreservesFiniteColimits (piXPushforward X AddCommGrpCat.{u + 1}) ∧
    (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderKernels ∧
    (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderCokernels ∧
    (piXPullback X AddCommGrpCat.{u + 1}).essImage.IsClosedUnderExtensions :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Exactness

/-! ### Compatibility of `π` with base change -/

section BaseChange

variable {X} {T : Scheme.{u}} (f : T ⟶ X)

/-- **`π` commutes with base change, direct images.** For `f : T ⟶ X`, restricting the big direct
image of an étale sheaf on `T`-schemes to étale `X`-schemes is the small étale direct image of its
restriction to étale `T`-schemes: both are restriction along `V ↦ V ×_X T` from `X.Etale` to
`Over T` (`Hom.smallEtaleBaseChangeCompForgetIso`). -/
noncomputable def piXPushforwardBaseChangeIso :
    f.bigPushforward etaleTopology A ⋙ piXPushforward X A ≅
      piXPushforward T A ⋙ f.smallEtalePushforward A :=
  letI := Functor.isContinuous_comp f.smallEtaleBaseChange (Etale.forget T) (smallEtaleTopology X)
    (smallEtaleTopology T) (etaleTopology.over T)
  Functor.sheafPushforwardContinuousComp' f.smallEtaleBaseChangeCompForgetIso.symm A
      (smallEtaleTopology X) (etaleTopology.over X) (etaleTopology.over T) ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- On sections over an étale `X`-scheme `V`, `piXPushforwardBaseChangeIso` is the restriction
along `Hom.smallEtaleBaseChangeCompForgetIso`, whose underlying morphism of schemes is the
identity of `V ×_X T`. -/
@[simp]
theorem piXPushforwardBaseChangeIso_hom_app_hom_app (F : Sheaf (etaleTopology.over T) A)
    (V : X.Etaleᵒᵖ) :
    ((piXPushforwardBaseChangeIso A f).hom.app F).hom.app V =
      F.obj.map (f.smallEtaleBaseChangeCompForgetIso.hom.app V.unop).op := by
  -- `simp` reaches `F.obj.map _ ≫ 𝟙 _`, but cannot rewrite the object inside the identity, which
  -- agrees with the expected one only up to unfolding, so `Category.comp_id` closes the goal.
  simp only [Functor.comp_obj, piXPushforwardBaseChangeIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app, Iso.symm_inv,
    Functor.sheafPushforwardContinuousComp_inv_app_hom_app]
  exact Category.comp_id _

/-- On sections over an étale `X`-scheme `V`, the inverse of `piXPushforwardBaseChangeIso` is the
restriction along the inverse of `Hom.smallEtaleBaseChangeCompForgetIso`. -/
@[simp]
theorem piXPushforwardBaseChangeIso_inv_app_hom_app (F : Sheaf (etaleTopology.over T) A)
    (V : X.Etaleᵒᵖ) :
    ((piXPushforwardBaseChangeIso A f).inv.app F).hom.app V =
      F.obj.map (f.smallEtaleBaseChangeCompForgetIso.inv.app V.unop).op := by
  -- As in `piXPushforwardBaseChangeIso_hom_app_hom_app`, with the identity on the left.
  simp only [Functor.comp_obj, piXPushforwardBaseChangeIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    Functor.sheafPushforwardContinuousComp_hom_app_hom_app,
    Functor.sheafPushforwardContinuousComp'_inv_app_hom_app, Iso.symm_hom]
  exact Category.id_comp _

section Pullback

variable [(piXPushforward X A).IsRightAdjoint] [(piXPushforward T A).IsRightAdjoint]
  [(f.smallEtalePushforward A).IsRightAdjoint]

/-- **`π` commutes with base change, inverse images.** For `f : T ⟶ X`, pulling an étale sheaf
on `X` back to the small étale site of `T` and then to the big étale site of `T` is the same as
pulling it back to the big étale site of `X` and then along `f`: the left adjoints of the two
composites in `piXPushforwardBaseChangeIso` agree. -/
noncomputable def piXPullbackBaseChangeIso :
    f.smallEtalePullback A ⋙ piXPullback T A ≅
      piXPullback X A ⋙ etaleTopology.overMapPullback A f :=
  ((f.smallEtaleAdjunction A).comp (piXAdjunction T A)).leftAdjointUniq
    (((piXAdjunction X A).comp (f.bigAdjunction etaleTopology A)).ofNatIsoRight
      (piXPushforwardBaseChangeIso A f))

/-- `piXPullbackBaseChangeIso` is characterized by the units of the two composite adjunctions: it
carries the unit through the small étale site of `T` to the unit through the big étale site of
`X`, followed by `piXPushforwardBaseChangeIso`. -/
@[reassoc]
theorem unit_piXPullbackBaseChangeIso_hom :
    ((f.smallEtaleAdjunction A).comp (piXAdjunction T A)).unit ≫
        Functor.whiskerRight (piXPullbackBaseChangeIso A f).hom
          (piXPushforward T A ⋙ f.smallEtalePushforward A) =
      ((piXAdjunction X A).comp (f.bigAdjunction etaleTopology A)).unit ≫
        Functor.whiskerLeft (piXPullback X A ⋙ etaleTopology.overMapPullback A f)
          (piXPushforwardBaseChangeIso A f).hom := by
  rw [piXPullbackBaseChangeIso, Adjunction.unit_leftAdjointUniq_hom]
  simp [Adjunction.ofNatIsoRight]

/-- **`A'_X` is stable under base change** (Cohomology on Sites, Situation 21.30.1 (2)). For
`f : T ⟶ X`, the restriction along `f` of a big étale sheaf `π_X⁻¹ F` on `X`-schemes is
`π_T⁻¹ (f⁻¹ F)` on `T`-schemes. -/
theorem essImage_piXPullback_overMapPullback {G : Sheaf (etaleTopology.over X) A}
    (hG : (piXPullback X A).essImage G) :
    (piXPullback T A).essImage ((etaleTopology.overMapPullback A f).obj G) := by
  obtain ⟨F, ⟨e⟩⟩ := hG
  exact ⟨(f.smallEtalePullback A).obj F, ⟨(piXPullbackBaseChangeIso A f).app F ≪≫
    (etaleTopology.overMapPullback A f).mapIso e⟩⟩

/-! ### Sections of the inverse image of `π` -/

variable [∀ F : T.Etaleᵒᵖ ⥤ A, (Etale.forget T).op.HasPointwiseRightKanExtension F]

/-- **The restriction of `π_X⁻¹ F` to the small étale site of an `X`-scheme.** For `f : T ⟶ X`,
restricting the inverse image `π_X⁻¹ F` of an étale sheaf on `X` along
`i_f : T.Etale ⥤ Over X`, `(V → T) ↦ (V → T → X)`, gives the small étale inverse image `f⁻¹ F`:
`π_X⁻¹ F (V → T → X) = (f⁻¹ F)(V)` (Stacks, Lemma 59.39.2). -/
noncomputable def piXPullbackRestrictIso :
    piXPullback X A ⋙ etaleTopology.overMapPullback A f ⋙ piXPushforward T A ≅
      f.smallEtalePullback A :=
  Functor.isoWhiskerRight (piXPullbackBaseChangeIso A f).symm (piXPushforward T A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (f.smallEtalePullback A) (asIso (piXAdjunction T A).unit).symm ≪≫
    Functor.rightUnitor _

/-- `piXPullbackRestrictIso` is characterized by the units of the adjunctions: pushed forward
along `f`, its inverse carries the unit `F ⟶ f_* f⁻¹ F` to the unit `F ⟶ π_{X,*} π_X⁻¹ F` followed
by the unit of the big étale adjunction along `f` and `piXPushforwardBaseChangeIso`. -/
@[reassoc]
theorem unit_piXPullbackRestrictIso_inv (F : Sheaf (smallEtaleTopology X) A) :
    (f.smallEtaleAdjunction A).unit.app F ≫
        (f.smallEtalePushforward A).map ((piXPullbackRestrictIso A f).inv.app F) =
      (piXAdjunction X A).unit.app F ≫
        (piXPushforward X A).map
          ((f.bigAdjunction etaleTopology A).unit.app ((piXPullback X A).obj F)) ≫
        (piXPushforwardBaseChangeIso A f).hom.app _ := by
  simpa [piXPullbackRestrictIso] using NatTrans.congr_app (unit_piXPullbackBaseChangeIso_hom A f) F

/-- **Sections of `π_X⁻¹ F`.** For an étale sheaf `F` on `X` and an `X`-scheme `f : T ⟶ X`, the
sections of the big étale sheaf `π_X⁻¹ F` over `T` are the global sections of the small étale
inverse image `f⁻¹ F` on `T`: `π_X⁻¹ F (T) = Γ(T_ét, f⁻¹ F)` (Stacks, Lemma 59.39.2). -/
noncomputable def piXPullbackObjIso (F : Sheaf (smallEtaleTopology X) A) :
    ((piXPullback X A).obj F).obj.obj (op (Over.mk f)) ≅
      ((f.smallEtalePullback A).obj F).obj.obj (op (Etale.mk (𝟙 T))) :=
  ((piXPullback X A).obj F).obj.mapIso (Over.isoMk (Iso.refl T) (by simp)).op ≪≫
    ((sheafToPresheaf _ _).mapIso ((piXPullbackRestrictIso A f).app F)).app
      (op (Etale.mk (𝟙 T)))

/-- `piXPullbackObjIso` is the component of `piXPullbackRestrictIso` at the final étale `T`-scheme
`𝟙 T`, after identifying `Over.mk f` with its image `Over.mk (𝟙 T ≫ f)` under `i_f`. -/
theorem piXPullbackObjIso_hom (F : Sheaf (smallEtaleTopology X) A) :
    (piXPullbackObjIso A f F).hom =
      ((piXPullback X A).obj F).obj.map
          (Over.homMk (𝟙 T) : Over.mk (𝟙 T ≫ f) ⟶ Over.mk f).op ≫
        ((piXPullbackRestrictIso A f).hom.app F).hom.app (op (Etale.mk (𝟙 T))) := by
  -- Definitional: `(Over.isoMk (Iso.refl T) _).op.hom` is `(Over.homMk (𝟙 T)).op`, the `hom` of
  -- `(sheafToPresheaf _ _).mapIso _` evaluated at `𝟙 T` is the component of the `hom`, and
  -- `(Over.map f).obj ((Etale.forget T).obj (Etale.mk (𝟙 T)))` is `Over.mk (𝟙 T ≫ f)` by structure
  -- eta. Mathlib has no lemma equating these `Over` objects, so `simp` cannot cross the last step.
  rw [piXPullbackObjIso]; rfl

/-- The inverse of `piXPullbackObjIso` is the inverse of the component of
`piXPullbackRestrictIso` at the final étale `T`-scheme `𝟙 T`, followed by the identification of
`Over.mk (𝟙 T ≫ f)` with `Over.mk f`. -/
theorem piXPullbackObjIso_inv (F : Sheaf (smallEtaleTopology X) A) :
    (piXPullbackObjIso A f F).inv =
      ((piXPullbackRestrictIso A f).inv.app F).hom.app (op (Etale.mk (𝟙 T))) ≫
        ((piXPullback X A).obj F).obj.map
          (Over.homMk (𝟙 T) : Over.mk f ⟶ Over.mk (𝟙 T ≫ f)).op := by
  -- Definitional, by the same unfoldings as in `piXPullbackObjIso_hom`.
  rw [piXPullbackObjIso]; rfl

/-- `piXPullbackObjIso` is natural in the étale sheaf `F`. -/
@[reassoc]
theorem piXPullbackObjIso_hom_naturality {F G : Sheaf (smallEtaleTopology X) A} (φ : F ⟶ G) :
    ((piXPullback X A).map φ).hom.app (op (Over.mk f)) ≫ (piXPullbackObjIso A f G).hom =
      (piXPullbackObjIso A f F).hom ≫
        ((f.smallEtalePullback A).map φ).hom.app (op (Etale.mk (𝟙 T))) := by
  rw [piXPullbackObjIso_hom, piXPullbackObjIso_hom]
  have h₁ := ((piXPullback X A).map φ).hom.naturality
    (Over.homMk (𝟙 T) : Over.mk (𝟙 T ≫ f) ⟶ Over.mk f).op
  have h₂ := congr_arg (fun ψ => ψ.hom.app (op (Etale.mk (𝟙 T))))
    ((piXPullbackRestrictIso A f).hom.naturality φ)
  -- The objects of `i_f` agree with `Over.mk (𝟙 T ≫ f)` only up to unfolding, so `rw` and `simp`
  -- reject the composites as ill-typed at reducible transparency; chain the equations by hand.
  exact (Category.assoc _ _ _).symm.trans ((h₁.symm =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= h₂).trans (Category.assoc _ _ _).symm)))

/-- **`piXPullbackObjIso` is compatible with restriction to étale `T`-schemes.** For an étale
`T`-scheme `V`, restricting a section of `π_X⁻¹ F` over `T` to the `X`-scheme `V → T → X` and
applying `piXPullbackRestrictIso` is restricting its image in `Γ(T_ét, f⁻¹ F)` to `V`. -/
@[reassoc]
theorem piXPullbackObjIso_hom_comp_map (F : Sheaf (smallEtaleTopology X) A) (V : T.Etale)
    (φ : V ⟶ Etale.mk (𝟙 T)) :
    (piXPullbackObjIso A f F).hom ≫ ((f.smallEtalePullback A).obj F).obj.map φ.op =
      ((piXPullback X A).obj F).obj.map
          (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op ≫
        ((piXPullbackRestrictIso A f).hom.app F).hom.app (op V) := by
  rw [piXPullbackObjIso_hom]
  have h₁ := ((piXPullbackRestrictIso A f).hom.app F).hom.naturality φ.op
  have h₂ : (Over.map f).map ((Etale.forget T).map φ) ≫
      (Over.homMk (𝟙 T) : Over.mk (𝟙 T ≫ f) ⟶ Over.mk f) = Over.homMk V.hom := by
    ext
    exact Over.w ((Etale.forget T).map φ)
  have h₃ : ((piXPullback X A).obj F).obj.map
        (Over.homMk (𝟙 T) : Over.mk (𝟙 T ≫ f) ⟶ Over.mk f).op ≫
      ((piXPullback X A).obj F).obj.map ((Over.map f).map ((Etale.forget T).map φ)).op =
      ((piXPullback X A).obj F).obj.map (Over.homMk V.hom : Over.mk (V.hom ≫ f) ⟶ Over.mk f).op :=
    (Functor.map_comp _ _ _).symm.trans
      (congr_arg (fun ψ => ((piXPullback X A).obj F).obj.map ψ.op) h₂)
  -- As in `piXPullbackObjIso_hom_naturality`, chain the equations by hand rather than by `rw`.
  exact (Category.assoc _ _ _).trans ((_ ≫= h₁.symm).trans
    ((Category.assoc _ _ _).symm.trans (h₃ =≫ _)))

end Pullback

end BaseChange

/-! ### Sections of `π_X⁻¹ F` over a geometric point -/

section GeometricPoint

variable {X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [HasProducts.{u} A]
  [HasColimitsOfSize.{u, u} A] (t : Spec (.of Ω) ⟶ X) [(piXPushforward X A).IsRightAdjoint]

/-- **Sections of `π_X⁻¹ F` over a geometric point.** For a geometric point `t : Spec Ω ⟶ X` with
`Ω` separably closed, the sections of the big étale sheaf `π_X⁻¹ F` over the `X`-scheme `t` are
the stalk `F_t`, naturally in the étale sheaf `F`. -/
noncomputable def piXPullbackCompEvaluationIso :
    piXPullback X A ⋙ sheafToPresheaf _ A ⋙
        (CategoryTheory.evaluation (Over X)ᵒᵖ A).obj (op (Over.mk t)) ≅
      (pointSmallEtale t).sheafFiber :=
  GrothendieckTopology.Point.sheafPullbackCompEvaluationIso _ (Over.mk t)
    (eq_top_of_mem_etaleTopology_over_of_isSepClosed Ω t) A (Etale.forget X)
    (Ψ := pointSmallEtale t) (Iso.refl _)

/-- `piXPullbackCompEvaluationIso` sends the restriction to `t` of the section of `π_X⁻¹ F`
defined by `s ∈ F(U)` to the germ of `s` at a lift `y` of `t` to the étale `X`-scheme `U`. -/
@[reassoc]
theorem unit_map_piXPullbackCompEvaluationIso_hom (F : Sheaf (smallEtaleTopology X) A) (U : X.Etale)
    (y : Over.mk t ⟶ (Etale.forget X).obj U) :
    ((piXAdjunction X A).unit.app F).hom.app (op U) ≫
        ((piXPullback X A).obj F).obj.map y.op ≫ (piXPullbackCompEvaluationIso A t).hom.app F =
      (pointSmallEtale t).toPresheafFiber U y F.obj :=
  GrothendieckTopology.Point.unit_map_sheafPullbackCompEvaluationIso_hom _ _ _ A _ _ F U y

/-- Every section of `π_X⁻¹ F` over a geometric point `t` of `X` is the restriction along a lift
`y` of `t` of the section of `π_X⁻¹ F` defined by a section `a` of `F` over an étale `X`-scheme:
the sections over `t` are the stalk of `F` at `t`, whose elements are germs. -/
theorem exists_piXPullback_map_unit_eq {FA : A → A → Type*} {CA : A → Type*}
    [∀ M N, FunLike (FA M N) (CA M) (CA N)] [ConcreteCategory A FA]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    (F : Sheaf (smallEtaleTopology X) A)
    (c : ToType (((piXPullback X A).obj F).obj.obj (op (Over.mk t)))) :
    ∃ (U : X.Etale) (y : Over.mk t ⟶ (Etale.forget X).obj U) (a : ToType (F.obj.obj (op U))),
      ((piXPullback X A).obj F).obj.map y.op
        (((piXAdjunction X A).unit.app F).hom.app (op U) a) = c := by
  let e := (piXPullbackCompEvaluationIso A t).hom.app F
  obtain ⟨U, y, a, ha⟩ := (pointSmallEtale t).toPresheafFiber_jointly_surjective (e c)
  refine ⟨U, y, a, (ConcreteCategory.bijective_of_isIso e).1 ?_⟩
  have h := ConcreteCategory.congr_hom (unit_map_piXPullbackCompEvaluationIso_hom A t F U y) a
  rw [ConcreteCategory.comp_apply] at h
  -- The middle object is the sections of `π_X⁻¹ F` over `U` on one side and of its direct image
  -- on the other, equal only after unfolding the direct image, so `rw` cannot split it.
  erw [ConcreteCategory.comp_apply] at h
  exact h.trans ha

end GeometricPoint

end AlgebraicGeometry.Scheme
