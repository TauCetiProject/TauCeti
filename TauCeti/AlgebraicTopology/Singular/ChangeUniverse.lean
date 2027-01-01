/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift

/-!
# Singular chains and homology of homeomorphic spaces in different universes

The singular chain complex and the singular homology with coefficients in a category `C` with
coproducts of size `w` are defined on the topological spaces in the universe `w`. When `C` also has
the coproducts of size `w'`, there is a second version, on the spaces in the universe `w'`. A
homeomorphism `X ≃ₜ Y` between spaces in the two universes identifies the singular simplices of `X`
and `Y`, compatibly with faces and degeneracies (`Homeomorph.toSSetObjEquiv`). So the singular chain
complexes, which are the coproducts of copies of the coefficients over the simplices, are isomorphic
(`Homeomorph.singularChainComplexIso`), and so is every invariant formed from them, such as the
homology (`Homeomorph.singularHomologyIso`).

For the category of `R`-modules the modules can be lifted too. If an `R`-module `A` and `X` lie
in the universe `v`, and `Y` in a larger universe `max v u`, then the homology `Hₙ(X; A)`, a module
in the universe `v`, is linearly equivalent to `Hₙ(Y; ULift A)`, a module in the universe `max v u`
(`Homeomorph.singularHomologyEquivULift`). So a statement on the homology of a space can be proved
on any homeomorphic space in a smaller universe.

## Main definitions

* `Homeomorph.singularChainComplexIso`: homeomorphic spaces, possibly in different universes, have
  isomorphic singular chain complexes.
* `Homeomorph.singularHomologyIso`: such spaces have isomorphic singular homology.
* `Homeomorph.singularHomologyEquivULift`: the same for modules over a ring, with the modules also
  in different universes.

## Main results

* `Homeomorph.ιChainComplex_singularChainComplexIso_hom_f`,
  `Homeomorph.ιChainComplex_singularChainComplexIso_inv_f`: the comparison of chains and its inverse
  send the summand of a singular simplex to that of the corresponding simplex.
* `Homeomorph.singularChainComplexIso_hom_naturality`,
  `Homeomorph.singularHomologyIso_hom_naturality`, `Homeomorph.singularHomologyEquivULift_map`: the
  comparisons are natural in the homeomorphism.
* `Homeomorph.singularChainComplexIso_hom_eq_map`, `Homeomorph.singularHomologyIso_hom_eq_map`: in
  one universe the comparisons of chains and of homology are the induced maps.
* `Homeomorph.singularChainComplexIso_refl`, `Homeomorph.singularChainComplexIso_trans`,
  `Homeomorph.singularChainComplexIso_symm`, and the same for `Homeomorph.singularHomologyIso`: the
  comparisons are compatible with identities, composites and inverses of homeomorphisms.
* `Homeomorph.finite_singularHomology_uLift_iff`: finite generation of the homology with
  coefficients in a ring does not depend on the universe.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial

universe w w' w'' v u

namespace Homeomorph

open TopCat (of ofHom toSSet)

/-! ### Singular chains -/

section Chains

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
  (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoproducts.{w'} C] [Preadditive C] (R : C)

/-- **The singular chain complex does not depend on the universe of the space.** Homeomorphic spaces
`X` and `Y`, possibly in different universes, have isomorphic singular chain complexes with
coefficients in an object `R` of a category with the coproducts of both sizes. -/
def singularChainComplexIso :
    (toSSet.obj (of X)).chainComplex R ≅ (toSSet.obj (of Y)).chainComplex R :=
  (alternatingFaceMapComplex C).mapIso
    (NatIso.ofComponents
      (F := ((SimplicialObject.whiskering _ _).obj (sigmaConst.{w}.obj R)).obj (toSSet.obj (of X)))
      (G := ((SimplicialObject.whiskering _ _).obj (sigmaConst.{w'}.obj R)).obj (toSSet.obj (of Y)))
      (fun n ↦ Sigma.whiskerEquiv (e.toSSetObjEquiv n) fun _ ↦ Iso.refl R)
      fun {m n} f ↦ by
        refine Sigma.hom_ext _ _ fun x ↦ ?_
        simp [Sigma.whiskerEquiv, sigmaConst, toSSetObjEquiv_map])

/-- The comparison of the singular chains sends the summand of a singular simplex `x` to the summand
of the corresponding singular simplex. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_singularChainComplexIso_hom_f {n : ℕ} (x : (toSSet.obj (of X)) _⦋n⦌) :
    (toSSet.obj (of X)).ιChainComplex x ≫ (e.singularChainComplexIso C R).hom.f n =
      (toSSet.obj (of Y)).ιChainComplex (R := R) (e.toSSetObjEquiv _ x) := by
  simp [singularChainComplexIso, SSet.ιChainComplex, Sigma.whiskerEquiv]

/-- The inverse of the comparison of the singular chains sends the summand of a singular simplex `y`
to the summand of the corresponding singular simplex. -/
@[reassoc (attr := simp)]
theorem ιChainComplex_singularChainComplexIso_inv_f {n : ℕ} (y : (toSSet.obj (of Y)) _⦋n⦌) :
    (toSSet.obj (of Y)).ιChainComplex y ≫ (e.singularChainComplexIso C R).inv.f n =
      (toSSet.obj (of X)).ιChainComplex (R := R) ((e.toSSetObjEquiv _).symm y) := by
  obtain ⟨x, rfl⟩ := (e.toSSetObjEquiv _).surjective y
  rw [← ιChainComplex_singularChainComplexIso_hom_f_assoc, ← HomologicalComplex.comp_f]
  simp

/-- **Naturality of the comparison of chains across universes.** If the homeomorphisms `e : X ≃ₜ Y`
and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the comparisons of
the singular chains carry the chain map of `f` to that of `g`. -/
@[reassoc]
theorem singularChainComplexIso_hom_naturality {X' : Type w} {Y' : Type w'}
    [TopologicalSpace X'] [TopologicalSpace Y'] (e' : X' ≃ₜ Y')
    (f : C(X, X')) (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) :
    SSet.chainComplexMap (toSSet.map (ofHom f)) R ≫ (e'.singularChainComplexIso C R).hom =
      (e.singularChainComplexIso C R).hom ≫ SSet.chainComplexMap (toSSet.map (ofHom g)) R := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_
  simp [toSSetObjEquiv_naturality e e' f g h]

omit [HasCoproducts.{w'} C] in
/-- For spaces in one universe, the comparison `Homeomorph.singularChainComplexIso` is the chain map
induced by the homeomorphism. -/
theorem singularChainComplexIso_hom_eq_map {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (e.singularChainComplexIso C R).hom =
      SSet.chainComplexMap (toSSet.map (ofHom ⟨e, e.continuous⟩)) R := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_
  simp [toSSetObjEquiv_eq_map]

omit [HasCoproducts.{w'} C] in
/-- The comparison of chains for the identity homeomorphism is the identity. -/
@[simp]
theorem singularChainComplexIso_refl (X : Type w) [TopologicalSpace X] :
    (Homeomorph.refl X).singularChainComplexIso C R = Iso.refl _ := by
  refine Iso.ext (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_)
  simp

/-- The comparison of chains for a composite of homeomorphisms, between spaces in up to three
universes, is the composite of the comparisons. -/
@[simp]
theorem singularChainComplexIso_trans [HasCoproducts.{w''} C] {Z : Type w''} [TopologicalSpace Z]
    (e' : Y ≃ₜ Z) :
    (e.trans e').singularChainComplexIso C R =
      e.singularChainComplexIso C R ≪≫ e'.singularChainComplexIso C R := by
  refine Iso.ext (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_)
  simp

/-- The comparison of chains for the inverse of a homeomorphism is the inverse of the
comparison. -/
@[simp]
theorem singularChainComplexIso_symm :
    e.symm.singularChainComplexIso C R = (e.singularChainComplexIso C R).symm := by
  refine Iso.ext (HomologicalComplex.hom_ext _ _ fun n ↦ SSet.chainComplex_hom_ext fun x ↦ ?_)
  simp

end Chains

/-! ### Singular homology -/

section Homology

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
  (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoproducts.{w'} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- **Singular homology does not depend on the universe of the space.** Homeomorphic spaces `X` and
`Y`, possibly in different universes, have isomorphic singular homology with coefficients in an
object `R` of a category with the coproducts of both sizes. -/
def singularHomologyIso (n : ℕ) :
    ((singularHomologyFunctor.{w} C n).obj R).obj (of X) ≅
      ((singularHomologyFunctor.{w'} C n).obj R).obj (of Y) :=
  (HomologicalComplex.homologyFunctor C (.down ℕ) n).mapIso (e.singularChainComplexIso C R)

/-- The comparison of homology is the map induced on homology by the comparison of chains. -/
theorem singularHomologyIso_hom (n : ℕ) :
    (e.singularHomologyIso C R n).hom =
      HomologicalComplex.homologyMap (e.singularChainComplexIso C R).hom n :=
  -- This is the definition of `singularHomologyIso`, by `Functor.mapIso`.
  (rfl)

/-- **Naturality of the comparison of homology across universes.** If the homeomorphisms
`e : X ≃ₜ Y` and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the
isomorphisms `Hₙ(X; R) ≅ Hₙ(Y; R)` and `Hₙ(X'; R) ≅ Hₙ(Y'; R)` carry `f_*` to `g_*`. -/
@[reassoc]
theorem singularHomologyIso_hom_naturality {X' : Type w} {Y' : Type w'}
    [TopologicalSpace X'] [TopologicalSpace Y'] (e' : X' ≃ₜ Y')
    (f : C(X, X')) (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) :
    ((singularHomologyFunctor.{w} C n).obj R).map (ofHom f) ≫ (e'.singularHomologyIso C R n).hom =
      (e.singularHomologyIso C R n).hom ≫
        ((singularHomologyFunctor.{w'} C n).obj R).map (ofHom g) :=
  -- The homology objects are by definition the values of the homology functor on the singular chain
  -- complexes, so this is the image under that functor of the square of chain maps.
  ((HomologicalComplex.homologyFunctor C (.down ℕ) n).map_commSq
    ⟨e.singularChainComplexIso_hom_naturality C R e' f g h⟩).w

omit [HasCoproducts.{w'} C] in
/-- For spaces in one universe, the comparison `Homeomorph.singularHomologyIso` is the map induced
by the homeomorphism. -/
theorem singularHomologyIso_hom_eq_map {X Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    (e.singularHomologyIso C R n).hom =
      ((singularHomologyFunctor.{w} C n).obj R).map (ofHom ⟨e, e.continuous⟩) := by
  rw [singularHomologyIso_hom, singularChainComplexIso_hom_eq_map,
    TauCeti.singularHomologyFunctor_obj_map]

-- In the next three proofs, the homology objects are by definition the values of the homology
-- functor on the singular chain complexes, so the statements are those for `Functor.mapIso`.

omit [HasCoproducts.{w'} C] in
/-- The comparison of homology for the identity homeomorphism is the identity. -/
@[simp]
theorem singularHomologyIso_refl (X : Type w) [TopologicalSpace X] (n : ℕ) :
    (Homeomorph.refl X).singularHomologyIso C R n = Iso.refl _ := by
  rw [singularHomologyIso, singularChainComplexIso_refl]
  exact Functor.mapIso_refl _ _

/-- The comparison of homology for a composite of homeomorphisms, between spaces in up to three
universes, is the composite of the comparisons. -/
@[simp]
theorem singularHomologyIso_trans [HasCoproducts.{w''} C] {Z : Type w''} [TopologicalSpace Z]
    (e' : Y ≃ₜ Z) (n : ℕ) :
    (e.trans e').singularHomologyIso C R n =
      e.singularHomologyIso C R n ≪≫ e'.singularHomologyIso C R n := by
  rw [singularHomologyIso, singularChainComplexIso_trans]
  exact Functor.mapIso_trans _ _ _

/-- The comparison of homology for the inverse of a homeomorphism is the inverse of the
comparison. -/
@[simp]
theorem singularHomologyIso_symm (n : ℕ) :
    e.symm.singularHomologyIso C R n = (e.singularHomologyIso C R n).symm := by
  rw [singularHomologyIso, singularChainComplexIso_symm]
  exact Functor.mapIso_symm _ _

end Homology

/-! ### Homology of modules in a larger universe -/

section Modules

variable {X : Type v} {Y : Type (max v u)} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)

/-- **Singular homology in a larger universe.** Let `X` be a space in the universe of the
`R`-module `A`, homeomorphic to a space `Y` in a larger universe. The singular homology `Hₙ(X; A)`
is linearly equivalent to the singular homology of `Y` with coefficients in the universe lift
`ULift A`, formed in the larger universe. -/
def singularHomologyEquivULift (R : Type*) [Ring R] (A : ModuleCat.{v} R) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X) ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        ((ModuleCat.uliftFunctor.{u} R).obj A)).obj (of Y) :=
  ULift.moduleEquiv.symm.trans
    (((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).app
      (of X) ≪≫ e.singularHomologyIso _ _ n).toLinearEquiv

/-- The comparison with homology in a larger universe lifts a class of `Hₙ(X; A)` to `ULift`, and
applies the comparisons for the change of coefficients and for the homeomorphism. -/
theorem singularHomologyEquivULift_apply (R : Type*) [Ring R] (A : ModuleCat.{v} R)
    (n : ℕ) (x : ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X)) :
    singularHomologyEquivULift.{v, u} e R A n x =
      (((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).hom.app (of X) ≫
        (e.singularHomologyIso (ModuleCat.{max v u} R)
          ((ModuleCat.uliftFunctor.{u} R).obj A) n).hom) (ULift.up x) :=
  -- By definition: `ULift.moduleEquiv.symm` is `ULift.up`, `(ModuleCat.uliftFunctor R).obj` is
  -- `ULift`, and `Iso.toLinearEquiv` is the underlying map of the morphism `Iso.hom`.
  (rfl)

/-- **Naturality of the comparison with homology in a larger universe.** If the homeomorphisms
`e : X ≃ₜ Y` and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the
equivalences `Hₙ(X; A) ≃ Hₙ(Y; ULift A)` and `Hₙ(X'; A) ≃ Hₙ(Y'; ULift A)` carry `f_*` to
`g_*`. -/
theorem singularHomologyEquivULift_map (R : Type*) [Ring R] (A : ModuleCat.{v} R)
    {X' : Type v} {Y' : Type (max v u)} [TopologicalSpace X'] [TopologicalSpace Y']
    (e' : X' ≃ₜ Y') (f : C(X, X')) (g : C(Y, Y')) (h : ∀ x, e' (f x) = g (e x)) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).obj (of X)) :
    singularHomologyEquivULift.{v, u} e' R A n
        (((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).map (ofHom f) x) =
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        ((ModuleCat.uliftFunctor.{u} R).obj A)).map (ofHom g)
          (singularHomologyEquivULift.{v, u} e R A n x) := by
  have h₁ := ((ModuleCat.uliftFunctor.{u} R).singularHomologyFunctorObjCompIso A n).hom.naturality
    (ofHom f)
  have h₂ := e.singularHomologyIso_hom_naturality (ModuleCat.{max v u} R)
    ((ModuleCat.uliftFunctor.{u} R).obj A) e' f g h n
  rw [singularHomologyEquivULift_apply, singularHomologyEquivULift_apply,
    ← ModuleCat.uliftFunctor_map_up]
  -- What is left is the composite of the two squares, evaluated at `ULift.up x`.
  exact ConcreteCategory.congr_hom (CommSq.vert_comp ⟨h₁⟩ ⟨h₂⟩).w (ULift.up x)

include e in
/-- For a space `X` in the universe of the ring `R`, homeomorphic to a space `Y` in a larger
universe, `Hₙ(Y; ULift R)` is finitely generated exactly when `Hₙ(X; R)` is. -/
theorem finite_singularHomology_uLift_iff (R : Type v) [Ring R] (n : ℕ) :
    Module.Finite (ULift.{u} R) (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R))
        n).obj (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj (of Y)) ↔
      Module.Finite R (((singularHomologyFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R R)).obj
        (of X)) := by
  rw [Module.Finite.equiv_iff (singularHomologyEquivULift.{v, u} e R (.of R R) n)]
  -- The homology with coefficients `(ModuleCat.uliftFunctor R).obj R` is by definition that with
  -- coefficients `ModuleCat.of R (ULift R)`, and that is the homology over `ULift R` with its
  -- scalars restricted to `R`.
  exact (RingHom.finite_restrictScalars_iff _ ULift.up_surjective _).symm.trans
    (Module.Finite.equiv_iff ((of Y).singularHomologyUliftIso R n).toLinearEquiv).symm

end Modules

end Homeomorph
