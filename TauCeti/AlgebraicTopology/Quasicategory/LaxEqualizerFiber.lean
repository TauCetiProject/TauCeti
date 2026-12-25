/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Basic

/-!
# Fibres and objects of the lax equalizer

Given functors `f g : A ⟶ X`, the fibre of the lax equalizer over `a` is the mapping space
from `f a` to `g a` in `X`. The isomorphism is obtained by taking fibres of the defining
pullback. It holds for all simplicial sets, and if `X` is a quasicategory each fibre is Kan.

In particular the objects of the lax equalizer are pairs of a vertex `a` and a chosen edge
from `f a` to `g a`. Taking `f = g = 𝟙 A` gives the objects equipped with an endomorphism.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Definition II.1.4.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {A X : SSet.{u}} (f g : A ⟶ X) (a : A _⦋0⦌)

/-- On a vertex the endpoint diagram selects its images under the two functors, in order. -/
lemma pathEndpoints_app_obj₀ :
    (pathEndpoints f g).app _ a =
      (ihomObj₀Equiv _ X).symm (boundary.descOne (f.app _ a) (g.app _ a)) := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, yonedaEquiv_symm_ihomObj₀Equiv_symm,
    eq_curry_iff, uncurry_natural_left]
  apply boundary.hom_ext_whiskerRight
  intro i
  rw [← whisker_exchange_assoc, pathEndpoints_face, whiskerRight_fst_assoc, boundary.ι_descOne]
  fin_cases i <;> simp

namespace homotopyEqualizer

/-- The fibre of the lax equalizer projection over `a` is the space of arrows `f a ⟶ g a`. -/
noncomputable def fiberIsoMappingSpace :
    (fiber (parameter f g) a : SSet.{u}) ≅
      (X.mappingSpace (f.app _ a) (g.app _ a) : SSet.{u}) :=
  fiber.isoOfIsPullbackOfEq (isPullback f g) (pathEndpoints_app_obj₀ f g a) ≪≫
    Subcomplex.eqToIso (by rw [mappingSpace_eq_fixedRestriction, fixedRestriction_eq_fiber])

/-- The fibre identification is induced by the projection to the arrow. -/
@[reassoc (attr := simp)]
lemma fiberIsoMappingSpace_hom_ι :
    (fiberIsoMappingSpace f g a).hom ≫ (X.mappingSpace (f.app _ a) (g.app _ a)).ι =
      (fiber (parameter f g) a).ι ≫ path f g := by
  simp [fiberIsoMappingSpace]

open modelCategoryQuillen in
/-- For a quasicategory target the fibre is Kan, even when the target itself is not Kan. -/
instance kanComplex_fiber_parameter [X.Quasicategory] :
    KanComplex (fiber (parameter f g) a : SSet.{u}) :=
  HomotopicalAlgebra.isFibrant_of_fibration (fiberIsoMappingSpace f g a).hom

/-- The objects of the lax equalizer are pairs consisting of an object and an arrow between
its two images. -/
noncomputable def obj₀Equiv :
    (homotopyEqualizer f g) _⦋0⦌ ≃ Σ a : A _⦋0⦌, Edge (f.app _ a) (g.app _ a) :=
  (Equiv.sigmaFiberEquiv ((parameter f g).app (op ⦋0⦌))).symm.trans
    (Equiv.sigmaCongrRight fun a ↦
      (Equiv.subtypeEquiv (Equiv.refl _) (fun x ↦ by
        simp [mem_fiber_iff, SimplexCategory.const_eq_id])).trans
      (((fiberIsoMappingSpace f g a).app (op ⦋0⦌)).toEquiv.trans mappingSpace.obj₀Equiv))

/-- The object component of the pair is the parameter. -/
@[simp]
lemma obj₀Equiv_fst (x : (homotopyEqualizer f g) _⦋0⦌) :
    (obj₀Equiv f g x).1 = (parameter f g).app _ x :=
  (rfl)

/-- The arrow component is the path projection viewed as a simplex. -/
lemma obj₀Equiv_snd_edge (x : (homotopyEqualizer f g) _⦋0⦌) :
    (obj₀Equiv f g x).2.edge = yonedaEquiv (ihomObj₀Equiv _ X ((path f g).app _ x)) := by
  let y := (parameter f g).app _ x
  let z : (fiber (parameter f g) y : SSet) _⦋0⦌ :=
    ⟨x, by simp [y, SimplexCategory.const_eq_id]⟩
  change (mappingSpace.obj₀Equiv ((fiberIsoMappingSpace f g y).hom.app _ z)).edge = _
  rw [mappingSpace.obj₀Equiv_apply_edge]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fiberIsoMappingSpace_hom_ι f g ((parameter f g).app _ x)) _) z
  exact congrArg (fun t ↦ yonedaEquiv (ihomObj₀Equiv _ X t)) h

/-- The first projection recovers the given parameter when constructing an object. -/
@[simp]
lemma parameter_obj₀Equiv_symm (e : Edge (f.app _ a) (g.app _ a)) :
    (parameter f g).app _ ((obj₀Equiv f g).symm ⟨a, e⟩) = a := by
  rw [← obj₀Equiv_fst, Equiv.apply_symm_apply]

/-- The path projection recovers the given arrow when constructing an object. -/
@[simp]
lemma path_obj₀Equiv_symm (e : Edge (f.app _ a) (g.app _ a)) :
    (path f g).app _ ((obj₀Equiv f g).symm ⟨a, e⟩) =
      (ihomObj₀Equiv _ X).symm (yonedaEquiv.symm e.edge) := by
  apply (ihomObj₀Equiv _ X).injective
  apply yonedaEquiv.injective
  rw [← obj₀Equiv_snd_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

variable {f g} {B Y : SSet.{u}} {f' g' : B ⟶ Y} (u : A ⟶ B) (v : X ⟶ Y)
  (hf : f ≫ v = u ≫ f') (hg : g ≫ v = u ≫ g')

/-- For a commuting map of pairs the induced map on fibres corresponds to applying `v` to
arrows, identifying the endpoints by the two commutativities. -/
lemma fiberIsoMappingSpace_naturality :
    fiber.mapOfCommSq (show CommSq (map u v hf hg) (parameter f g) (parameter f' g') u
      from ⟨map_parameter u v hf hg⟩) a ≫ (fiberIsoMappingSpace f' g' (u.app _ a)).hom =
    (fiberIsoMappingSpace f g a).hom ≫ mappingSpace.map (f.app _ a) (g.app _ a) v ≫
      (Subcomplex.eqToIso (by
        rw [show v.app _ (f.app _ a) = f'.app _ (u.app _ a) from
          ConcreteCategory.congr_hom (NatTrans.congr_app hf _) a,
          show v.app _ (g.app _ a) = g'.app _ (u.app _ a) from
          ConcreteCategory.congr_hom (NatTrans.congr_app hg _) a])).hom := by
  rw [← cancel_mono (Y.mappingSpace (f'.app _ (u.app _ a)) (g'.app _ (u.app _ a))).ι]
  simp

/-- A commuting map of pairs sends `(a, e)` to `(u a, v e)`. -/
lemma map_obj₀Equiv_symm (e : Edge (f.app _ a) (g.app _ a)) :
    (map u v hf hg).app _ ((obj₀Equiv f g).symm ⟨a, e⟩) =
      (obj₀Equiv f' g').symm ⟨u.app _ a, (e.map v).ofEq
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) a)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) a)⟩ := by
  apply yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_comp]
  apply hom_ext
  · rw [Category.assoc, map_parameter, ← Category.assoc, yonedaEquiv_symm_comp,
      parameter_obj₀Equiv_symm, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
      parameter_obj₀Equiv_symm]
  · rw [Category.assoc, map_path, ← Category.assoc, yonedaEquiv_symm_comp,
      path_obj₀Equiv_symm, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
      path_obj₀Equiv_symm]
    apply congrArg yonedaEquiv.symm
    apply (ihomObj₀Equiv _ Y).injective
    rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm
      ((Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _)).symm

end homotopyEqualizer

end SSet
