/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClassifyingStack
import TauCeti.CategoryTheory.Comma.Over.Post
import TauCeti.CategoryTheory.Sites.Descent.Precomposition

/-!
# The stack of `𝒢`-bundles on a scheme over a base

Let `X` be a scheme over `B` and let `𝒢` be a group scheme affine over `X`, for instance a smooth
affine model over a curve `X` of a reductive group over its function field; in the code it is
written `G`. The pseudofunctor `TauCeti.AlgebraicGeometry.principalBundleStack X G` sends a scheme
`T` over `B` to the groupoid of fppf torsors under the base change of `𝒢` to `T ×_B X`, that is the
`𝒢`-bundles on `T ×_B X`, and their isomorphisms; base change along `T' ⟶ T` is pullback of
torsors along `T' ×_B X ⟶ T ×_B X`. It is usually denoted `Bun_𝒢(X/B)`, or `Bun_𝒢` if `X` is a
fixed curve over a field `B`. It is a stack in groupoids for the fppf topology on schemes over
`B`, and nothing is assumed about `X`. Algebraicity, which needs further hypotheses such as `X`
proper and flat over `B` and `𝒢` smooth, is not treated here.

The stack is the restriction of the stack of torsors under `𝒢` on the big fppf site of `X`
(`TauCeti.GroupScheme.torsorPseudofunctor`) along the base change functor `T ↦ T ×_B X` from
schemes over `B` to schemes over `X`. This functor preserves fppf covers and pullbacks, so the
restriction is again a stack (`CategoryTheory.Pseudofunctor.isStack_comp`).

Over every `T` there is the trivial `𝒢`-bundle
(`TauCeti.AlgebraicGeometry.principalBundleStack.trivial`), whose automorphism group is the group
of sections of `𝒢` over `T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv`). Base change takes the trivial
bundle to the trivial bundle (`TauCeti.AlgebraicGeometry.principalBundleStack.mapTrivialIso`), and
on automorphisms it restricts the sections along `T' ×_B X ⟶ T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv_autMulEquivOfIso_mapAut`).
Up to isomorphism, the `𝒢`-bundles on `T ×_B X` are classified by the first cohomology
`H¹(T ×_B X, 𝒢)` of the sheaf of points of `𝒢` on the big fppf site of `T ×_B X`
(`TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass`), with the trivial bundle as base
point.

## Main declarations

* `TauCeti.AlgebraicGeometry.principalBundleStack X G`: the stack of `𝒢`-bundles on `X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.isStack`: it is a stack for the fppf topology.
* `TauCeti.AlgebraicGeometry.principalBundleStack_obj`: its fibre over `T` is the groupoid of
  torsors under the base change of `𝒢` to `T ×_B X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.autTrivialMulEquiv`: the automorphism group of the
  trivial `𝒢`-bundle over `T` is the group of sections of `𝒢` over `T ×_B X`.
* `TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass`: the class of a `𝒢`-bundle in
  `H¹(T ×_B X, 𝒢)`, which classifies `𝒢`-bundles up to isomorphism
  (`TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass_eq_bundleClass_iff` and
  `TauCeti.AlgebraicGeometry.principalBundleStack.bundleClass_surjective`).

## References

* Jochen Heinloth, *Uniformization of 𝒢-bundles*, Math. Ann. 347 (2010), 499–528, for `Bun_𝒢` of a
  smooth affine group scheme over a curve.
* [Stacks Project, Lemma 78.24.1 (044X)](https://stacks.math.columbia.edu/tag/044X), for the stack
  of torsors under a group scheme.
-/

public section

open CategoryTheory Limits Opposite
open scoped Bicategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {B : Scheme.{u}} (X : Over B) (G : Grp (Over X.left)) [IsAffineHom G.X.hom]

/-- **The stack `Bun_𝒢(X/B)` of `𝒢`-bundles** on a scheme `X` over `B`, for a group scheme `𝒢`
affine over `X`. Its fibre over a scheme `T` over `B` is the groupoid of torsors under the base
change of `𝒢` to `T ×_B X` for the fppf topology, and base change along `T' ⟶ T` is pullback of
torsors along `T' ×_B X ⟶ T ×_B X`. It is the restriction of the stack of torsors under `𝒢` on the
big fppf site of `X` along the base change functor `T ↦ T ×_B X`. -/
-- The body is exposed so that the fibre over `T` is, by definition, the groupoid of torsors under
-- the base change of `𝒢`, as `principalBundleStack_obj` states.
@[expose]
noncomputable def principalBundleStack : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Over.pullback X.hom).op.toPseudofunctor.comp (GroupScheme.torsorPseudofunctor G)

/-- The fibre of `Bun_𝒢(X/B)` over `T` is the groupoid of fppf torsors under the base change of
`𝒢` along the projection `T ×_B X ⟶ X`. -/
@[simp]
lemma principalBundleStack_obj (T : Over B) :
    (principalBundleStack X G).obj (.mk (op T)) =
      Cat.of ((Scheme.fppfTopology.over (pullback T.hom X.hom)).torsorProperty
        ((Over.pullback (pullback.snd T.hom X.hom)).mapGrp.obj G)).FullSubcategory :=
  (rfl)

/-- Base change in `Bun_𝒢(X/B)` along `g : T' ⟶ T` is the pullback of the stack of torsors under
`𝒢` along the induced morphism `T' ×_B X ⟶ T ×_B X` of schemes over `X`. -/
lemma principalBundleStack_map_toFunctor {T T' : Over B} (g : T' ⟶ T) :
    ((principalBundleStack X G).map g.op.toLoc).toFunctor =
      ((GroupScheme.torsorPseudofunctor G).map ((Over.pullback X.hom).map g).op.toLoc).toFunctor :=
  (rfl)

namespace principalBundleStack

/-- **`Bun_𝒢(X/B)` is an fppf stack over `B`.** The base change functor `T ↦ T ×_B X` preserves
fppf covers and pullbacks, so the restriction along it of the stack of torsors under `𝒢` is a
stack. -/
instance isStack : (principalBundleStack X G).IsStack (Scheme.fppfTopology.over B) :=
  Pseudofunctor.isStack_comp _ (Scheme.fppfTopology.coverPreserving_overPullback X.hom)

/-- The fibres of `Bun_𝒢(X/B)` are groupoids. -/
instance isGroupoid_obj (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((principalBundleStack X G).obj T) :=
  inferInstanceAs (IsGroupoid ((GroupScheme.torsorPseudofunctor G).obj _))

/-- **The trivial `𝒢`-bundle** on `T ×_B X`, as an object of the fibre of `Bun_𝒢(X/B)` over `T`:
the torsor attached by `GroupScheme.torsorOverEquivalence` to the trivial torsor under the sheaf of
points of `𝒢` on the slice over `T ×_B X`. -/
-- The body is exposed so that statements about the automorphisms of the trivial bundle, such as
-- `autTrivialMulEquiv_symm_apply_asIso_hom`, can name them as images of endomorphisms of the
-- trivial torsor of points.
@[expose]
noncomputable def trivial (T : Over B) : (principalBundleStack X G).obj (.mk (op T)) :=
  (GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T)).functor.obj
    (Sheaf.Torsor.trivial (((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).over
      ((Over.pullback X.hom).obj T)))

/-- The trivial `𝒢`-bundle is the image of the trivial torsor of points under the fibre
equivalence. -/
lemma trivial_def (T : Over B) :
    trivial X G T =
      (GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T)).functor.obj
        (Sheaf.Torsor.trivial (((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).over
          ((Over.pullback X.hom).obj T))) :=
  (rfl)

/-- **The automorphisms of the trivial `𝒢`-bundle** on `T ×_B X` are the sections of `𝒢` over
`T ×_B X`, that is, the morphisms `T ×_B X ⟶ 𝒢` of schemes over `X`. A section `s` acts by right
multiplication with `s⁻¹` (`autTrivialMulEquiv_symm_apply_asIso_hom`). -/
noncomputable def autTrivialMulEquiv (T : Over B) :
    Aut (trivial X G T) ≃* ((Over.pullback X.hom).obj T ⟶ G.X) :=
  (((GroupScheme.torsorOverEquivalence.{u + 1} G
      ((Over.pullback X.hom).obj T)).fullyFaithfulFunctor.autMulEquivOfFullyFaithful _).symm.trans
    (Aut.unitsEndEquivAut _).symm).trans <|
  (Units.mapEquiv (Sheaf.Torsor.trivialOverEndEquiv _ _)).trans <|
  toUnits.symm.trans (GrothendieckTopology.uliftYonedaGrpObjEquiv G _)

/-- The automorphism of the trivial `𝒢`-bundle given by a section `s` of `𝒢` is the image under the
fibre equivalence of the endomorphism of the trivial torsor of points given by `s`, which is right
multiplication with `s⁻¹` (`Sheaf.Torsor.trivialOverEndEquiv_symm_apply_asHom_hom_hom_app`). -/
lemma autTrivialMulEquiv_symm_apply_asIso_hom (T : Over B)
    (s : (Over.pullback X.hom).obj T ⟶ G.X) :
    ((autTrivialMulEquiv X G T).symm s).asIso.hom =
      (GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T)).functor.map
        ((Sheaf.Torsor.trivialOverEndEquiv _ _).symm
          ((GrothendieckTopology.uliftYonedaGrpObjEquiv G _).symm s)).asHom :=
  (rfl)

/-- Conjugating the image of `ψ : a ⟶ a` under `E.inverse ⋙ R ⋙ E'.functor` by the isomorphism
`(E.inverse ⋙ R ⋙ E'.functor).obj (E.functor.obj a) ≅ E'.functor.obj a'` built from the unit of
`E` and an isomorphism `ρ : R.obj a ≅ a'` gives the image under `E'.functor` of the conjugate of
`R.map ψ` by `ρ`. This is the shape of base change on the trivial bundle in `mapTrivialIso`. -/
private lemma conj_map_functor_map {C₁ D₁ C₂ D₂ : Type*} [Category* C₁] [Category* D₁]
    [Category* C₂] [Category* D₂] (E : C₁ ≌ D₁) (E' : C₂ ≌ D₂) (R : C₁ ⥤ C₂) {a : C₁} {a' : C₂}
    (ρ : R.obj a ≅ a') (ψ : a ⟶ a) :
    (E'.functor.mapIso (R.mapIso (E.unitIso.app a).symm ≪≫ ρ)).inv ≫
        (E.inverse ⋙ R ⋙ E'.functor).map (E.functor.map ψ) ≫
        (E'.functor.mapIso (R.mapIso (E.unitIso.app a).symm ≪≫ ρ)).hom =
      E'.functor.map (ρ.inv ≫ R.map ψ ≫ ρ.hom) := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.comp_map, Equivalence.inv_fun_map, ← Functor.map_comp,
    Category.assoc, Iso.app_hom, Iso.app_inv]
  simp [Equivalence.unit, Equivalence.unitInv]

/-- **Base change of the trivial `𝒢`-bundle.** The base change along `g : T' ⟶ T` of the trivial
`𝒢`-bundle on `T ×_B X` is the trivial `𝒢`-bundle on `T' ×_B X`: the restriction of the trivial
torsor of points is the trivial torsor of points (`Sheaf.Torsor.restrictTrivialIso`). -/
noncomputable def mapTrivialIso {T T' : Over B} (g : T' ⟶ T) :
    ((principalBundleStack X G).map g.op.toLoc).toFunctor.obj (trivial X G T) ≅ trivial X G T' :=
  (GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T')).functor.mapIso
    ((Sheaf.Torsor.overMapPullback ((Over.pullback X.hom).map g)).mapIso
        ((GroupScheme.torsorOverEquivalence.{u + 1} G
          ((Over.pullback X.hom).obj T)).unitIso.app _).symm ≪≫
      Sheaf.Torsor.restrictTrivialIso ((Scheme.fppfTopology.over X.left).over
        ((Over.pullback X.hom).obj T')) (Over.map ((Over.pullback X.hom).map g))
        (((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).over
          ((Over.pullback X.hom).obj T)))

/-- **Base change of automorphisms of the trivial `𝒢`-bundle.** Under base change along
`g : T' ⟶ T`, with the base change of the trivial bundle identified with the trivial bundle by
`mapTrivialIso`, the automorphism given by a section `s` of `𝒢` over `T ×_B X` becomes the
automorphism given by its restriction to `T' ×_B X`. -/
theorem autTrivialMulEquiv_autMulEquivOfIso_mapAut {T T' : Over B} (g : T' ⟶ T)
    (φ : Aut (trivial X G T)) :
    autTrivialMulEquiv X G T'
        (Aut.autMulEquivOfIso (mapTrivialIso X G g) (Functor.mapAut _ _ φ)) =
      (Over.pullback X.hom).map g ≫ autTrivialMulEquiv X G T φ := by
  obtain ⟨s, rfl⟩ := (autTrivialMulEquiv X G T).symm.surjective φ
  rw [MulEquiv.apply_symm_apply, ← MulEquiv.eq_symm_apply]
  ext1
  apply Iso.ext
  -- Restricting the section `s` of the sheaf of points of `𝒢` is precomposition.
  have hs : (GrothendieckTopology.uliftYonedaGrpObjEquiv G (op ((Over.pullback X.hom).obj T'))).symm
      ((Over.pullback X.hom).map g ≫ s) =
      ((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).obj.map
        ((Over.pullback X.hom).map g).op
        ((GrothendieckTopology.uliftYonedaGrpObjEquiv G (op ((Over.pullback X.hom).obj T))).symm
          s) :=
    (MulEquiv.symm_apply_eq _).2 (by
      rw [GrothendieckTopology.uliftYonedaGrpObjEquiv_map, MulEquiv.apply_symm_apply]
      rfl)
  rw [autTrivialMulEquiv_symm_apply_asIso_hom, hs,
    ← Sheaf.Torsor.overMapPullback_map_trivialOverEndEquiv_symm, Aut.autMulEquivOfIso_apply_asIso,
    Functor.mapAut_apply_asIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  -- Base change is, by definition, `E.inverse ⋙ R ⋙ E'.functor` for the fibre equivalences `E`
  -- over `T` and `E'` over `T'` and the restriction `R` of torsors of points, and the automorphism
  -- given by `s` is `E.functor.map ψ` for the endomorphism `ψ` of the trivial torsor of points
  -- (`autTrivialMulEquiv_symm_apply_asIso_hom`).
  exact conj_map_functor_map _ _ _ _ _

/-! ### Classification by nonabelian cohomology -/

/-- **The class of a `𝒢`-bundle** on `T ×_B X` in the first cohomology `H¹(T ×_B X, 𝒢)` of the
sheaf of points of `𝒢` on the big fppf site of `T ×_B X`: the class of its torsor of points.
It classifies `𝒢`-bundles up to isomorphism (`bundleClass_eq_bundleClass_iff` and
`bundleClass_surjective`), and the trivial bundle has the trivial class (`bundleClass_trivial`). -/
noncomputable def bundleClass {T : Over B} (P : (principalBundleStack X G).obj (.mk (op T))) :
    Sheaf.NonabelianH1 (((Scheme.fppfTopology.over X.left).uliftYonedaGrp.{u + 1}.obj G).over
      ((Over.pullback X.hom).obj T)) :=
  Sheaf.NonabelianH1.mk
    ((GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T)).inverse.obj P)

/-- The class of a `𝒢`-bundle is the class of its torsor of points. -/
lemma bundleClass_def {T : Over B} (P : (principalBundleStack X G).obj (.mk (op T))) :
    bundleClass X G P = Sheaf.NonabelianH1.mk
      ((GroupScheme.torsorOverEquivalence.{u + 1} G ((Over.pullback X.hom).obj T)).inverse.obj P) :=
  (rfl)

/-- **Isomorphism classes of `𝒢`-bundles are torsor classes.** Two `𝒢`-bundles on `T ×_B X` have
the same class in `H¹(T ×_B X, 𝒢)` if and only if they are isomorphic. -/
theorem bundleClass_eq_bundleClass_iff {T : Over B}
    {P Q : (principalBundleStack X G).obj (.mk (op T))} :
    bundleClass X G P = bundleClass X G Q ↔ Nonempty (P ≅ Q) := by
  rw [bundleClass_def, bundleClass_def, Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(GroupScheme.torsorOverEquivalence.{u + 1} G
      ((Over.pullback X.hom).obj T)).inverse.preimageIso e⟩,
    fun ⟨e⟩ ↦ ⟨(GroupScheme.torsorOverEquivalence.{u + 1} G
      ((Over.pullback X.hom).obj T)).inverse.mapIso e⟩⟩

/-- **Every class in `H¹(T ×_B X, 𝒢)` is the class of a `𝒢`-bundle.** -/
theorem bundleClass_surjective (T : Over B) :
    Function.Surjective (bundleClass X G (T := T)) := by
  intro x
  obtain ⟨P, rfl⟩ := Sheaf.NonabelianH1.mk_surjective x
  exact ⟨_, Sheaf.NonabelianH1.mk_eq_mk_iff.2 ⟨((GroupScheme.torsorOverEquivalence.{u + 1} G
    ((Over.pullback X.hom).obj T)).unitIso.app P).symm⟩⟩

/-- The trivial `𝒢`-bundle has the trivial class, the base point of `H¹(T ×_B X, 𝒢)`. -/
@[simp]
theorem bundleClass_trivial (T : Over B) : bundleClass X G (trivial X G T) = 1 :=
  Sheaf.NonabelianH1.mk_eq_mk_iff.2 ⟨((GroupScheme.torsorOverEquivalence.{u + 1} G
    ((Over.pullback X.hom).obj T)).unitIso.app _).symm⟩

/-- A `𝒢`-bundle is trivial if and only if its class in `H¹(T ×_B X, 𝒢)` is trivial. -/
theorem bundleClass_eq_one_iff {T : Over B} (P : (principalBundleStack X G).obj (.mk (op T))) :
    bundleClass X G P = 1 ↔ Nonempty (P ≅ trivial X G T) := by
  rw [← bundleClass_trivial X G T, bundleClass_eq_bundleClass_iff]

end principalBundleStack

end TauCeti.AlgebraicGeometry
