/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Singular chains and homology of homeomorphic spaces in different universes

The singular chain complex and the singular homology with coefficients in a category `C` with
coproducts of size `w` are defined on the topological spaces in the universe `w`. When `C` also has
the coproducts of size `w'`, there is a second version, on the spaces in the universe `w'`. A
homeomorphism `X ≃ₜ Y` between spaces in the two universes identifies the singular simplices of `X`
and `Y`, compatibly with faces and degeneracies (`TopCat.toSSetObjEquivOfHomeomorph`). So the
singular chain complexes, which are the coproducts of copies of the coefficients over the simplices,
are isomorphic (`TopCat.singularChainComplexIsoOfHomeomorph`), and so is every invariant formed from
them, such as the homology (`TopCat.singularHomologyIsoOfHomeomorph`).

For the category of `R`-modules the modules can be lifted too. If an `R`-module `A` and `X` lie
in the universe `v`, and `Y` in a larger universe `max v u`, then the homology `Hₙ(X; A)`, a module
in the universe `v`, is linearly equivalent to `Hₙ(Y; ULift A)`, a module in the universe `max v u`
(`TopCat.singularHomologyEquivULiftOfHomeomorph`). So a statement on the homology of a space can be
proved on any homeomorphic space in a smaller universe.

## Main definitions

* `TopCat.toSSetObjEquivOfHomeomorph`: the singular simplices of homeomorphic spaces, possibly in
  different universes, correspond to each other.
* `TopCat.singularChainComplexIsoOfHomeomorph`: such spaces have isomorphic singular chain
  complexes.
* `TopCat.singularHomologyIsoOfHomeomorph`: such spaces have isomorphic singular homology.
* `TopCat.singularHomologyEquivULiftOfHomeomorph`: the same for modules over a ring, with the
  modules also in different universes.

## Main results

* `TopCat.ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f`: the comparison of chains sends
  the summand of a singular simplex to that of the corresponding simplex.
* `TopCat.singularChainComplexIsoOfHomeomorph_hom_naturality`,
  `TopCat.singularHomologyIsoOfHomeomorph_hom_naturality`,
  `TopCat.singularHomologyEquivULiftOfHomeomorph_map`: the comparisons are natural in the
  homeomorphism.
* `TopCat.singularChainComplexIsoOfHomeomorph_hom_eq_map`,
  `TopCat.singularHomologyIsoOfHomeomorph_hom_eq_map`: in one universe the comparisons of chains and
  of homology are the induced maps.
* `TopCat.singularChainComplexIsoOfHomeomorph_refl`,
  `TopCat.singularChainComplexIsoOfHomeomorph_trans`,
  `TopCat.singularChainComplexIsoOfHomeomorph_symm`, and the same for
  `TopCat.singularHomologyIsoOfHomeomorph`: the comparisons are compatible with identities,
  composites and inverses of homeomorphisms.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe w w' w'' v u

namespace TopCat

/-! ### Singular simplices -/

section Simplices

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism `e : X ≃ₜ Y`, possibly between spaces in different universes, identifies the
singular simplices of `X` and `Y`: it sends `x` to `e ∘ x`
(`TopCat.toSSetObjEquiv_toSSetObjEquivOfHomeomorph`). -/
def toSSetObjEquivOfHomeomorph (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj (of X)).obj n ≃ (toSSet.obj (of Y)).obj n :=
  ((of X).toSSetObjEquiv n).trans
    ((Homeomorph.continuousMapCongr (.refl _) e).trans ((of Y).toSSetObjEquiv n).symm)

/-- The singular simplex of `Y` that corresponds to a singular simplex `x` of `X` under a
homeomorphism `e : X ≃ₜ Y` is `e ∘ x`. -/
@[simp]
theorem toSSetObjEquiv_toSSetObjEquivOfHomeomorph (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ)
    (x : (toSSet.obj (of X)).obj n) :
    (of Y).toSSetObjEquiv n (toSSetObjEquivOfHomeomorph e n x) =
      (ContinuousMap.mk e e.continuous).comp ((of X).toSSetObjEquiv n x) :=
  ((of Y).toSSetObjEquiv n).apply_symm_apply _

/-- The correspondence of singular simplices is compatible with faces and degeneracies. -/
theorem toSSetObjEquivOfHomeomorph_map (e : X ≃ₜ Y) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (toSSet.obj (of X)).obj m) :
    toSSetObjEquivOfHomeomorph e n ((toSSet.obj (of X)).map f x) =
      (toSSet.obj (of Y)).map f (toSSetObjEquivOfHomeomorph e m x) :=
  -- Both sides are the composite of `e`, `x` and the map of simplices of `f`, up to `ULift`.
  (rfl)

/-- The correspondence of singular simplices for the identity homeomorphism is the identity. -/
@[simp]
theorem toSSetObjEquivOfHomeomorph_refl (n : SimplexCategoryᵒᵖ) :
    toSSetObjEquivOfHomeomorph (.refl X) n = .refl _ := by
  refine Equiv.ext fun x ↦ ((of X).toSSetObjEquiv n).injective ?_
  rw [toSSetObjEquiv_toSSetObjEquivOfHomeomorph]
  exact ContinuousMap.ext fun _ ↦ by simp

/-- The correspondence of singular simplices for a composite of homeomorphisms is the composite of
the correspondences. -/
@[simp]
theorem toSSetObjEquivOfHomeomorph_trans {Z : Type w''} [TopologicalSpace Z] (e : X ≃ₜ Y)
    (e' : Y ≃ₜ Z) (n : SimplexCategoryᵒᵖ) :
    toSSetObjEquivOfHomeomorph (e.trans e') n =
      (toSSetObjEquivOfHomeomorph e n).trans (toSSetObjEquivOfHomeomorph e' n) := by
  refine Equiv.ext fun x ↦ ((of Z).toSSetObjEquiv n).injective ?_
  rw [Equiv.trans_apply, toSSetObjEquiv_toSSetObjEquivOfHomeomorph,
    toSSetObjEquiv_toSSetObjEquivOfHomeomorph, toSSetObjEquiv_toSSetObjEquivOfHomeomorph]
  exact ContinuousMap.ext fun _ ↦ e.trans_apply e' _

/-- The correspondence of singular simplices for the inverse of a homeomorphism is the inverse of
the correspondence. -/
@[simp]
theorem toSSetObjEquivOfHomeomorph_symm (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ) :
    toSSetObjEquivOfHomeomorph e.symm n = (toSSetObjEquivOfHomeomorph e n).symm := by
  refine Equiv.ext fun y ↦ (Equiv.eq_symm_apply _).2 ?_
  rw [← Equiv.trans_apply, ← toSSetObjEquivOfHomeomorph_trans, e.symm_trans_self,
    toSSetObjEquivOfHomeomorph_refl, Equiv.refl_apply]

end Simplices

/-! ### Singular chains -/

section Chains

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoproducts.{w'} C] [Preadditive C] (R : C)

/-- **The singular chain complex does not depend on the universe of the space.** Homeomorphic spaces
`X` and `Y`, possibly in different universes, have isomorphic singular chain complexes with
coefficients in an object `R` of a category with the coproducts of both sizes. -/
def singularChainComplexIsoOfHomeomorph (e : X ≃ₜ Y) :
    (toSSet.obj (of X)).chainComplex R ≅ (toSSet.obj (of Y)).chainComplex R :=
  (alternatingFaceMapComplex C).mapIso
    (NatIso.ofComponents
      (F := ((SimplicialObject.whiskering _ _).obj (sigmaConst.{w}.obj R)).obj (toSSet.obj (of X)))
      (G := ((SimplicialObject.whiskering _ _).obj (sigmaConst.{w'}.obj R)).obj (toSSet.obj (of Y)))
      (fun n ↦ Sigma.whiskerEquiv (toSSetObjEquivOfHomeomorph e n) fun _ ↦ Iso.refl R)
      fun {m n} f ↦ by
        refine Sigma.hom_ext _ _ fun x ↦ ?_
        simp [Sigma.whiskerEquiv, sigmaConst, toSSetObjEquivOfHomeomorph_map])

/-- The comparison of the singular chains sends the summand of a singular simplex `x` to the summand
of the corresponding singular simplex. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f (e : X ≃ₜ Y) {n : ℕ}
    (x : (toSSet.obj (of X)) _⦋n⦌) :
    (toSSet.obj (of X)).ιChainComplex x ≫
        (singularChainComplexIsoOfHomeomorph.{w, w'} C R e).hom.f n =
      (toSSet.obj (of Y)).ιChainComplex (R := R) (toSSetObjEquivOfHomeomorph e _ x) := by
  simp [singularChainComplexIsoOfHomeomorph, SSet.ιChainComplex, Sigma.whiskerEquiv]

/-- **Naturality of the comparison of chains across universes.** If the homeomorphisms `e : X ≃ₜ Y`
and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the comparisons of
the singular chains carry the chain map of `f` to that of `g`. -/
@[reassoc]
theorem singularChainComplexIsoOfHomeomorph_hom_naturality {X' : Type w} {Y' : Type w'}
    [TopologicalSpace X'] [TopologicalSpace Y'] (e : X ≃ₜ Y) (e' : X' ≃ₜ Y')
    (f : C(X, X')) (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) :
    SSet.chainComplexMap (toSSet.map (ofHom f)) R ≫
        (singularChainComplexIsoOfHomeomorph.{w, w'} C R e').hom =
      (singularChainComplexIsoOfHomeomorph.{w, w'} C R e).hom ≫
        SSet.chainComplexMap (toSSet.map (ofHom g)) R := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_
  have hx : toSSetObjEquivOfHomeomorph e' _ ((toSSet.map (ofHom f)).app (.op ⦋n⦌) x) =
      (toSSet.map (ofHom g)).app (.op ⦋n⦌) (toSSetObjEquivOfHomeomorph e _ x) := by
    refine ((of Y').toSSetObjEquiv _).injective ?_
    rw [toSSetObjEquiv_toSSetObjEquivOfHomeomorph, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, toSSetObjEquiv_toSSetObjEquivOfHomeomorph]
    exact ContinuousMap.ext fun t ↦ h _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f,
    ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f_assoc, SSet.ι_chainComplexMap_f, hx]

omit [HasCoproducts.{w'} C] in
/-- For spaces in one universe, the comparison `TopCat.singularChainComplexIsoOfHomeomorph` is the
chain map induced by the homeomorphism. -/
theorem singularChainComplexIsoOfHomeomorph_hom_eq_map {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (singularChainComplexIsoOfHomeomorph.{w, w} C R e).hom =
      SSet.chainComplexMap (toSSet.map (ofHom ⟨e, e.continuous⟩)) R := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_
  have hx : toSSetObjEquivOfHomeomorph e _ x =
      (toSSet.map (ofHom ⟨e, e.continuous⟩)).app (.op ⦋n⦌) x := by
    refine ((of Y).toSSetObjEquiv _).injective ?_
    rw [toSSetObjEquiv_toSSetObjEquivOfHomeomorph, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      ConcreteCategory.hom_ofHom]
  rw [ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f, SSet.ι_chainComplexMap_f, hx]

omit [HasCoproducts.{w'} C] in
/-- The comparison of chains for the identity homeomorphism is the identity. -/
@[simp]
theorem singularChainComplexIsoOfHomeomorph_refl (X : Type w) [TopologicalSpace X] :
    singularChainComplexIsoOfHomeomorph.{w, w} C R (.refl X) = Iso.refl _ := by
  refine Iso.ext (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_)
  rw [ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f, toSSetObjEquivOfHomeomorph_refl,
    Equiv.refl_apply, Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id]

/-- The comparison of chains for a composite of homeomorphisms, between spaces in up to three
universes, is the composite of the comparisons. -/
@[simp]
theorem singularChainComplexIsoOfHomeomorph_trans [HasCoproducts.{w''} C] {Z : Type w''}
    [TopologicalSpace Z] (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) :
    singularChainComplexIsoOfHomeomorph.{w, w''} C R (e.trans e') =
      singularChainComplexIsoOfHomeomorph.{w, w'} C R e ≪≫
        singularChainComplexIsoOfHomeomorph.{w', w''} C R e' := by
  refine Iso.ext (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_)
  rw [Iso.trans_hom, HomologicalComplex.comp_f,
    ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f,
    ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f_assoc,
    ιChainComplex_singularChainComplexIsoOfHomeomorph_hom_f, toSSetObjEquivOfHomeomorph_trans,
    Equiv.trans_apply]

/-- The comparison of chains for the inverse of a homeomorphism is the inverse of the
comparison. -/
@[simp]
theorem singularChainComplexIsoOfHomeomorph_symm (e : X ≃ₜ Y) :
    singularChainComplexIsoOfHomeomorph.{w', w} C R e.symm =
      (singularChainComplexIsoOfHomeomorph.{w, w'} C R e).symm := by
  ext1
  rw [Iso.symm_hom, ← Iso.hom_comp_eq_id, ← Iso.trans_hom,
    ← singularChainComplexIsoOfHomeomorph_trans.{w, w', w}, e.self_trans_symm,
    singularChainComplexIsoOfHomeomorph_refl, Iso.refl_hom]

end Chains

/-! ### Singular homology -/

section Homology

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoproducts.{w'} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- **Singular homology does not depend on the universe of the space.** Homeomorphic spaces `X` and
`Y`, possibly in different universes, have isomorphic singular homology with coefficients in an
object `R` of a category with the coproducts of both sizes. -/
def singularHomologyIsoOfHomeomorph (e : X ≃ₜ Y) (n : ℕ) :
    ((singularHomologyFunctor.{w} C n).obj R).obj (of X) ≅
      ((singularHomologyFunctor.{w'} C n).obj R).obj (of Y) :=
  (HomologicalComplex.homologyFunctor C (.down ℕ) n).mapIso
    (singularChainComplexIsoOfHomeomorph.{w, w'} C R e)

/-- The comparison of homology is the map induced on homology by the comparison of chains. -/
theorem singularHomologyIsoOfHomeomorph_hom (e : X ≃ₜ Y) (n : ℕ) :
    (singularHomologyIsoOfHomeomorph.{w, w'} C R e n).hom =
      HomologicalComplex.homologyMap (singularChainComplexIsoOfHomeomorph.{w, w'} C R e).hom n :=
  -- This is the definition of `singularHomologyIsoOfHomeomorph`, by `Functor.mapIso`.
  (rfl)

/-- **Naturality of the comparison of homology across universes.** If the homeomorphisms
`e : X ≃ₜ Y` and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the
isomorphisms `Hₙ(X; R) ≅ Hₙ(Y; R)` and `Hₙ(X'; R) ≅ Hₙ(Y'; R)` carry `f_*` to `g_*`. -/
@[reassoc]
theorem singularHomologyIsoOfHomeomorph_hom_naturality {X' : Type w} {Y' : Type w'}
    [TopologicalSpace X'] [TopologicalSpace Y'] (e : X ≃ₜ Y) (e' : X' ≃ₜ Y')
    (f : C(X, X')) (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) :
    ((singularHomologyFunctor.{w} C n).obj R).map (ofHom f) ≫
        (singularHomologyIsoOfHomeomorph.{w, w'} C R e' n).hom =
      (singularHomologyIsoOfHomeomorph.{w, w'} C R e n).hom ≫
        ((singularHomologyFunctor.{w'} C n).obj R).map (ofHom g) := by
  rw [singularHomologyIsoOfHomeomorph_hom, singularHomologyIsoOfHomeomorph_hom,
    TauCeti.singularHomologyFunctor_obj_map, TauCeti.singularHomologyFunctor_obj_map]
  -- The homology objects are by definition the homology of the singular chain complexes, so both
  -- sides are composites of maps induced on homology.
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ((congrArg
    (HomologicalComplex.homologyMap · n)
      (singularChainComplexIsoOfHomeomorph_hom_naturality C R e e' f g h)).trans
        (HomologicalComplex.homologyMap_comp _ _ n))

omit [HasCoproducts.{w'} C] in
/-- For spaces in one universe, the comparison `TopCat.singularHomologyIsoOfHomeomorph` is the map
induced by the homeomorphism. -/
theorem singularHomologyIsoOfHomeomorph_hom_eq_map {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    (singularHomologyIsoOfHomeomorph.{w, w} C R e n).hom =
      ((singularHomologyFunctor.{w} C n).obj R).map (ofHom ⟨e, e.continuous⟩) := by
  rw [singularHomologyIsoOfHomeomorph_hom, singularChainComplexIsoOfHomeomorph_hom_eq_map,
    TauCeti.singularHomologyFunctor_obj_map]

-- In the next three proofs, the homology objects are by definition the values of the homology
-- functor on the singular chain complexes, so the statements are those for `Functor.mapIso`.

omit [HasCoproducts.{w'} C] in
/-- The comparison of homology for the identity homeomorphism is the identity. -/
@[simp]
theorem singularHomologyIsoOfHomeomorph_refl (X : Type w) [TopologicalSpace X] (n : ℕ) :
    singularHomologyIsoOfHomeomorph.{w, w} C R (.refl X) n = Iso.refl _ := by
  rw [singularHomologyIsoOfHomeomorph, singularChainComplexIsoOfHomeomorph_refl]
  exact Functor.mapIso_refl _ _

/-- The comparison of homology for a composite of homeomorphisms, between spaces in up to three
universes, is the composite of the comparisons. -/
@[simp]
theorem singularHomologyIsoOfHomeomorph_trans [HasCoproducts.{w''} C] {Z : Type w''}
    [TopologicalSpace Z] (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) (n : ℕ) :
    singularHomologyIsoOfHomeomorph.{w, w''} C R (e.trans e') n =
      singularHomologyIsoOfHomeomorph.{w, w'} C R e n ≪≫
        singularHomologyIsoOfHomeomorph.{w', w''} C R e' n := by
  rw [singularHomologyIsoOfHomeomorph, singularChainComplexIsoOfHomeomorph_trans.{w, w', w''}]
  exact Functor.mapIso_trans _ _ _

/-- The comparison of homology for the inverse of a homeomorphism is the inverse of the
comparison. -/
@[simp]
theorem singularHomologyIsoOfHomeomorph_symm (e : X ≃ₜ Y) (n : ℕ) :
    singularHomologyIsoOfHomeomorph.{w', w} C R e.symm n =
      (singularHomologyIsoOfHomeomorph.{w, w'} C R e n).symm := by
  rw [singularHomologyIsoOfHomeomorph, singularChainComplexIsoOfHomeomorph_symm]
  exact Functor.mapIso_symm _ _

end Homology

/-! ### Homology of modules in a larger universe -/

/-- **Singular homology in a larger universe.** Let `X` be a space in the universe of the
`R`-module `A`, homeomorphic to a space `Y` in a larger universe. The singular homology `Hₙ(X; A)`
is linearly equivalent to the singular homology of `Y` with coefficients in the universe lift
`ULift A`, formed in the larger universe. -/
def singularHomologyEquivULiftOfHomeomorph (R : Type*) [Ring R] (A : ModuleCat.{v} R) {X : Type v}
    {Y : Type (max v u)} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X) ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        ((ModuleCat.uliftFunctor.{u} R).obj A)).obj (of Y) :=
  ULift.moduleEquiv.symm.trans
    (((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).app
      (of X) ≪≫ singularHomologyIsoOfHomeomorph.{v, max v u} _ _ e n).toLinearEquiv

/-- The comparison with homology in a larger universe lifts a class of `Hₙ(X; A)` to `ULift`, and
applies the comparisons for the change of coefficients and for the homeomorphism. -/
theorem singularHomologyEquivULiftOfHomeomorph_apply (R : Type*) [Ring R] (A : ModuleCat.{v} R)
    {X : Type v} {Y : Type (max v u)} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) (x : ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X)) :
    singularHomologyEquivULiftOfHomeomorph.{v, u} R A e n x =
      (((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).hom.app (of X) ≫
        (singularHomologyIsoOfHomeomorph.{v, max v u} (ModuleCat.{max v u} R)
          ((ModuleCat.uliftFunctor.{u} R).obj A) e n).hom) (ULift.up x) :=
  -- By definition: `ULift.moduleEquiv.symm` is `ULift.up`, `(ModuleCat.uliftFunctor R).obj` is
  -- `ULift`, and `Iso.toLinearEquiv` is the underlying map of the morphism `Iso.hom`.
  (rfl)

/-- **Naturality of the comparison with homology in a larger universe.** If the homeomorphisms
`e : X ≃ₜ Y` and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the
equivalences `Hₙ(X; A) ≃ Hₙ(Y; ULift A)` and `Hₙ(X'; A) ≃ Hₙ(Y'; ULift A)` carry `f_*` to
`g_*`. -/
theorem singularHomologyEquivULiftOfHomeomorph_map (R : Type*) [Ring R] (A : ModuleCat.{v} R)
    {X X' : Type v} {Y Y' : Type (max v u)} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : C(X, X'))
    (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X)) :
    singularHomologyEquivULiftOfHomeomorph.{v, u} R A e' n
        (((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).map (ofHom f) x) =
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        ((ModuleCat.uliftFunctor.{u} R).obj A)).map (ofHom g)
          (singularHomologyEquivULiftOfHomeomorph.{v, u} R A e n x) := by
  have h₁ := ((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).hom.naturality
    (ofHom f)
  have h₂ := singularHomologyIsoOfHomeomorph_hom_naturality.{v, max v u} (ModuleCat.{max v u} R)
    ((ModuleCat.uliftFunctor.{u} R).obj A) e e' f g h n
  have h₃ := h₁ =≫ (singularHomologyIsoOfHomeomorph.{v, max v u} _ _ e' n).hom
  rw [Category.assoc, Category.assoc] at h₃
  have h₄ := ConcreteCategory.congr_hom (h₃.trans (congrArg _ h₂)) (ULift.up x)
  rw [singularHomologyEquivULiftOfHomeomorph_apply, singularHomologyEquivULiftOfHomeomorph_apply,
    ← ModuleCat.uliftFunctor_map_up]
  -- What is left is `h₄`, with the composites evaluated.
  exact h₄

end TopCat
