/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.RestrictScalars
public import TauCeti.AlgebraicGeometry.Modules.Derived.PushforwardRightAdjoint

/-!
# The right adjoint of total direct image along a morphism of affine schemes

Let `φ : R ⟶ S` be a ring map and `f = Spec φ : Spec S ⟶ Spec R`. Under the equivalences
`DQCoh.affineEquiv` of `D(R)` and `D(S)` with the derived categories of complexes with
quasi-coherent cohomology, the total direct image `Rf_*` on `D_QCoh` is derived restriction of
scalars (`TauCeti.AlgebraicGeometry.Coherent.totalDirectImageDQCohSpecMapIso`). Restriction of
scalars is exact and left adjoint to coextension of scalars `M ↦ Hom_R(S, M)`, so on derived
categories it is left adjoint to `RHom_R(S, -) : D(R) ⥤ D(S)`, the right derived functor of
coextension of scalars. Hence the right adjoint `a_f` of `Rf_*`
(`AlgebraicGeometry.Scheme.Hom.pushforwardRightAdjoint`) is `RHom_R(S, -)`:

* `TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapIso`: `a_f(K~) ≅ RHom_R(S, K)~`
  for every complex `K` of `R`-modules, naturally in `K ∈ D(R)`, with components
  `TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapIso_hom_app`;
* `TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapIso_hom_app_fac`: under this
  identification and `TauCeti.AlgebraicGeometry.Coherent.totalDirectImageDQCohSpecMapIso`, the trace
  `Rf_* a_f(K~) ⟶ K~` is induced by the counit `RHom_R(S, K)_R ⟶ K` of the derived adjunction
  between restriction and coextension of scalars;
* `TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapΓIso`: equivalently,
  `RΓ(Spec S, a_f K) ≅ RHom_R(S, RΓ(Spec R, K))` for `K ∈ D_QCoh(𝒪_{Spec R})`;
* `TauCeti.AlgebraicGeometry.Coherent.pushforwardRightAdjointSpecMapΓIso_hom_app_fac`: under this
  identification the trace `Rf_* a_f K ⟶ K` is the counit `RHom_R(S, M)_R ⟶ M` of the derived
  adjunction at `M = RΓ(Spec R, K)`, induced by evaluation of homomorphisms `S ⟶ M` at `1`.

The Γ-form isomorphism is the conjugate of `totalDirectImageDQCohSpecMapIso` for the two
adjunctions (`conjugateIsoEquiv`), and `pushforwardRightAdjointSpecMapIso` is obtained from it
along the affine equivalences (`CategoryTheory.Iso.inverseCompIso`,
`CategoryTheory.Iso.isoCompInverse`). No finiteness of `φ` is assumed: on unbounded derived
categories, `a_f` is `RHom_R(S, -)` for every ring map. For instance, for a field `k` and
`k ⟶ k[x]` it sends `k` to `RHom_k(k[x], k)`, the full linear dual of `k[x]` in degree `0`, and not
to the shifted structure sheaf given by the upper shriek functor of the affine line
([Stacks, Example 48.3.2](https://stacks.math.columbia.edu/tag/0A9D)).

## References

* [Stacks Project, Section 48.3](https://stacks.math.columbia.edu/tag/0A9D), Lemma 48.3.1 and
  Example 48.3.2.
* [Stacks Project, Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0), the affine equivalence.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Functor

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

universe w₁ w₂ u

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)
  [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (ModuleCat.{u} S)]
  [HasDerivedCategory.{u} (Spec R).Modules] [HasDerivedCategory.{u} (Spec S).Modules]

/-- **The right adjoint of total direct image along `Spec φ`, on derived global sections.** For a
ring map `φ : R ⟶ S` and `K ∈ D_QCoh(𝒪_{Spec R})`, `RΓ(Spec S, a_f K) ≅ RHom_R(S, RΓ(Spec R, K))`,
where `a_f` is the right adjoint of total direct image along `f = Spec φ` and `RHom_R(S, -)` is the
right derived functor of coextension of scalars. It is the conjugate, for the derived adjunction
between restriction and coextension of scalars and the adjunction `Rf_* ⊣ a_f`, of the
identification `totalDirectImageDQCohSpecMapIso` of `Rf_*` with derived restriction of scalars. -/
def pushforwardRightAdjointSpecMapΓIso :
    (DQCoh.affineEquiv R).inverse ⋙ (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor ≅
      (Spec.map φ).pushforwardRightAdjoint ⋙ (DQCoh.affineEquiv S).inverse :=
  conjugateIsoEquiv
    ((ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction.comp
      (DQCoh.affineEquiv R).toAdjunction)
    ((DQCoh.affineEquiv S).toAdjunction.comp (Spec.map φ).pushforwardRightAdjointAdjunction)
    (totalDirectImageDQCohSpecMapIso φ)

/-- **The trace along `Spec φ` is evaluation.** Under `pushforwardRightAdjointSpecMapΓIso`, the
trace `Rf_* a_f K ⟶ K` for `f = Spec φ` is the counit `RHom_R(S, M)_R ⟶ M` of the derived adjunction
between restriction and coextension of scalars, at `M = RΓ(Spec R, K)`, followed by the counit
`RΓ(Spec R, K)~ ≅ K` of the affine equivalence. -/
@[reassoc]
theorem pushforwardRightAdjointSpecMapΓIso_hom_app_fac (K : (DQCoh (Spec R)).FullSubcategory) :
    (Spec.map φ).totalDirectImageDQCoh.map ((DQCoh.affineEquiv S).functor.map
        ((pushforwardRightAdjointSpecMapΓIso φ).hom.app K) ≫
        (DQCoh.affineEquiv S).counit.app ((Spec.map φ).pushforwardRightAdjoint.obj K)) ≫
        (Spec.map φ).pushforwardTrace.app K =
      (totalDirectImageDQCohSpecMapIso φ).hom.app
          ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj
            ((DQCoh.affineEquiv R).inverse.obj K)) ≫
        (DQCoh.affineEquiv R).functor.map
          ((ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction.counit.app
            ((DQCoh.affineEquiv R).inverse.obj K)) ≫
        (DQCoh.affineEquiv R).counit.app K := by
  have h := conjugateEquiv_counit
    ((ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction.comp
      (DQCoh.affineEquiv R).toAdjunction)
    ((DQCoh.affineEquiv S).toAdjunction.comp (Spec.map φ).pushforwardRightAdjointAdjunction)
    (totalDirectImageDQCohSpecMapIso φ).hom K
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at h
  rw [pushforwardRightAdjointSpecMapΓIso, conjugateIsoEquiv_apply_hom]
  simpa only [Functor.comp_map, Functor.map_comp, Category.assoc, Equivalence.toAdjunction_counit,
    Scheme.Hom.pushforwardRightAdjointAdjunction_counit, Functor.comp_obj] using h

/-- **The right adjoint of total direct image along a morphism of affine schemes**
([Stacks, Section 48.3](https://stacks.math.columbia.edu/tag/0A9D)). For a ring map `φ : R ⟶ S`
and a complex `K` of `R`-modules, `a_f(K~) ≅ RHom_R(S, K)~` naturally in `K ∈ D(R)`, where `a_f`
is the right adjoint of total direct image along `f = Spec φ` and `RHom_R(S, -) : D(R) ⥤ D(S)` is
the right derived functor of coextension of scalars `M ↦ Hom_R(S, M)`. It is
`pushforwardRightAdjointSpecMapΓIso` transported along the affine equivalences. -/
def pushforwardRightAdjointSpecMapIso :
    (DQCoh.affineEquiv R).functor ⋙ (Spec.map φ).pushforwardRightAdjoint ≅
      (ModuleCat.coextendScalars φ.hom).rightDerivedFunctor ⋙ (DQCoh.affineEquiv S).functor :=
  Iso.inverseCompIso (G := (DQCoh.affineEquiv R).symm)
    (Iso.isoCompInverse (H := (DQCoh.affineEquiv S).symm)
      (pushforwardRightAdjointSpecMapΓIso φ).symm ≪≫ associator _ _ _)

/-- The component of `pushforwardRightAdjointSpecMapIso` at `M ∈ D(R)` is the inverse of
`pushforwardRightAdjointSpecMapΓIso` at `M~`, between the counit `RΓ(Spec S, a_f(M~))~ ≅ a_f(M~)`
of the affine equivalence and the unit `M ≅ RΓ(Spec R, M~)`. -/
lemma pushforwardRightAdjointSpecMapIso_hom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (pushforwardRightAdjointSpecMapIso φ).hom.app M =
      (DQCoh.affineEquiv S).counitIso.inv.app
          ((Spec.map φ).pushforwardRightAdjoint.obj ((DQCoh.affineEquiv R).functor.obj M)) ≫
        (DQCoh.affineEquiv S).functor.map
          ((pushforwardRightAdjointSpecMapΓIso φ).inv.app ((DQCoh.affineEquiv R).functor.obj M)) ≫
        (DQCoh.affineEquiv S).functor.map ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.map
          ((DQCoh.affineEquiv R).unitIso.inv.app M)) := by
  simp [pushforwardRightAdjointSpecMapIso]

/-- **The trace along `Spec φ` is evaluation.** Under `pushforwardRightAdjointSpecMapIso` and
`totalDirectImageDQCohSpecMapIso`, the trace `Rf_* a_f(M~) ⟶ M~` for `f = Spec φ` is induced by the
counit `RHom_R(S, M)_R ⟶ M` of the derived adjunction between restriction and coextension of
scalars. -/
@[reassoc]
theorem pushforwardRightAdjointSpecMapIso_hom_app_fac (M : DerivedCategory (ModuleCat.{u} R)) :
    (Spec.map φ).totalDirectImageDQCoh.map ((pushforwardRightAdjointSpecMapIso φ).hom.app M) ≫
        (totalDirectImageDQCohSpecMapIso φ).hom.app
          ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.obj M) ≫
        (DQCoh.affineEquiv R).functor.map
          ((ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction.counit.app M) =
      (Spec.map φ).pushforwardTrace.app ((DQCoh.affineEquiv R).functor.obj M) := by
  have h₁ := (totalDirectImageDQCohSpecMapIso φ).hom.naturality
    ((ModuleCat.coextendScalars φ.hom).rightDerivedFunctor.map
      ((DQCoh.affineEquiv R).unitIso.inv.app M))
  have h₂ :=
    (ModuleCat.restrictCoextendScalarsAdj φ.hom).mapDerivedCategoryAdjunction.counit.naturality
      ((DQCoh.affineEquiv R).unitIso.inv.app M)
  have h₃ := pushforwardRightAdjointSpecMapΓIso_hom_app_fac φ ((DQCoh.affineEquiv R).functor.obj M)
  have h₄ : ((DQCoh.affineEquiv S).counitIso.inv.app
        ((Spec.map φ).pushforwardRightAdjoint.obj ((DQCoh.affineEquiv R).functor.obj M)) ≫
      (DQCoh.affineEquiv S).functor.map
        ((pushforwardRightAdjointSpecMapΓIso φ).inv.app ((DQCoh.affineEquiv R).functor.obj M))) ≫
      (DQCoh.affineEquiv S).functor.map
        ((pushforwardRightAdjointSpecMapΓIso φ).hom.app ((DQCoh.affineEquiv R).functor.obj M)) ≫
      (DQCoh.affineEquiv S).counit.app
        ((Spec.map φ).pushforwardRightAdjoint.obj ((DQCoh.affineEquiv R).functor.obj M)) = 𝟙 _ := by
    simp
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [pushforwardRightAdjointSpecMapIso_hom_app, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, reassoc_of% h₁, ← Functor.map_comp, h₂, Functor.map_comp,
    ← Equivalence.counit_app_functor, ← h₃, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₄]
  -- `rw [Functor.map_id]` does not match the identity morphism produced by `h₄` up to reducible
  -- unfolding of the category instances, so the identity is cancelled by unification.
  exact (Spec.map φ).totalDirectImageDQCoh.map_id _ ▸ Category.id_comp _

end TauCeti.AlgebraicGeometry.Coherent
