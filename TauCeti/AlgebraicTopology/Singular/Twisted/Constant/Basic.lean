/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic

/-!
# Comparison of twisted singular homology with ordinary singular homology

For a constant local coefficient system on a space `X` with fibre `M`, the transport along every
path is the identity, so twisted singular chains coincide with Mathlib's ordinary singular chains
with coefficients in `M`.

This file packages that comparison at the simplicial-module, chain-complex, and homology levels,
and records its naturality both in the coefficient module and in the space. The relative analogue
for topological pairs is in `TauCeti.AlgebraicTopology.Singular.Twisted.Relative` and
`TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality`.

## Main declarations

* `TauCeti.LocalCoefficientSystem.twistedChainsConstantIso`,
  `TauCeti.LocalCoefficientSystem.twistedChainComplexConstantIso`,
  `TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso`: isomorphisms identifying twisted
  chains, the twisted chain complex, and twisted homology for a constant local coefficient system
  with ordinary singular chains and homology.
* `TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso_hom_naturality`,
  `TauCeti.LocalCoefficientSystem.twistedHomologyConstantIso_hom_space_naturality`: naturality of
  the comparison in the coefficient module and in continuous maps of spaces.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits

open scoped Simplicial

universe u v w

namespace TauCeti

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R] {X Y : TopCat.{v}}

section Constant

-- The degreewise comparison maps are kept as separate definitions so that the identification of
-- `((constantFunctor X).obj M).obj _` with `M` stays hidden from the proofs of `hom_inv_id`,
-- `inv_hom_id`, and `naturality` below.
private def twistedChainsConstantTo (X : TopCat.{v}) (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) :
    (twistedChains ((constantFunctor X).obj M)).obj n ⟶
      (TopCat.toSSet.obj X ⋙ (sigmaConst.{v}).obj M).obj n :=
  twistedChainsDesc ((constantFunctor X).obj M)
    (fun σ : (TopCat.toSSet.obj X).obj n ↦ Sigma.ι (fun _ ↦ M) σ)

private def twistedChainsConstantFrom (X : TopCat.{v}) (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj X ⋙ (sigmaConst.{v}).obj M).obj n ⟶
      (twistedChains ((constantFunctor X).obj M)).obj n :=
  Sigma.desc (fun σ : (TopCat.toSSet.obj X).obj n ↦
    ιTwistedChains ((constantFunctor X).obj M) σ)

@[reassoc]
private lemma ιTwistedChains_twistedChainsConstantTo (X : TopCat.{v}) (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains ((constantFunctor X).obj M) σ ≫ twistedChainsConstantTo X M n =
      Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj n ↦ M) σ :=
  ιTwistedChains_twistedChainsDesc ((constantFunctor X).obj M)
    (fun τ : (TopCat.toSSet.obj X).obj n ↦ Sigma.ι (fun _ ↦ M) τ) σ

@[reassoc]
private lemma ι_twistedChainsConstantFrom (X : TopCat.{v}) (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj n ↦ M) σ ≫ twistedChainsConstantFrom X M n =
      ιTwistedChains ((constantFunctor X).obj M) σ :=
  Sigma.ι_comp_desc
    (fun τ : (TopCat.toSSet.obj X).obj n ↦ ιTwistedChains ((constantFunctor X).obj M) τ) σ

variable (X) in
/-- For a constant local coefficient system, twisted chains are the ordinary singular chains. -/
def twistedChainsConstantIso (M : ModuleCat.{max v w} R) :
    twistedChains ((constantFunctor X).obj M) ≅
      TopCat.toSSet.obj X ⋙ (sigmaConst.{v}).obj M :=
  NatIso.ofComponents
    (fun n ↦
      { hom := twistedChainsConstantTo X M n
        inv := twistedChainsConstantFrom X M n
        hom_inv_id := twistedChains_hom_ext _ fun σ ↦ by
          rw [ιTwistedChains_twistedChainsConstantTo_assoc, Category.comp_id]
          exact ι_twistedChainsConstantFrom X M n σ
        inv_hom_id := Sigma.hom_ext _ _ fun σ ↦ by
          rw [ι_twistedChainsConstantFrom_assoc]
          exact (ιTwistedChains_twistedChainsConstantTo X M n σ).trans (Category.comp_id _).symm })
    (fun {m n} α ↦ twistedChains_hom_ext _ fun σ ↦ by
      rw [ιTwistedChains_map_assoc, ιTwistedChains_twistedChainsConstantTo,
        ιTwistedChains_twistedChainsConstantTo_assoc]
      simp [Functor.comp_map, sigmaConst_obj_map, Sigma.ι_comp_map'])

variable (X) in
/-- In each degree, the comparison of twisted chains with ordinary singular chains carries the
summand of a simplex `σ` onto the summand of `σ`. -/
-- Not `@[simp]`: `simp` first rewrites the composite's source object to `M`, after which this
-- left-hand side never matches; use `rw` or apply it as a term.
@[reassoc]
lemma ιTwistedChains_twistedChainsConstantIso_hom_app (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    ιTwistedChains ((constantFunctor X).obj M) σ ≫ (twistedChainsConstantIso X M).hom.app n =
      Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj n ↦ M) σ :=
  ιTwistedChains_twistedChainsConstantTo X M n σ

variable (X) in
/-- In each degree, the inverse of the comparison of twisted chains with ordinary singular chains
carries the summand of a simplex `σ` onto the twisted summand of `σ`. -/
@[reassoc (attr := simp)]
lemma ι_twistedChainsConstantIso_inv_app (M : ModuleCat.{max v w} R)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    Sigma.ι (fun _ : (TopCat.toSSet.obj X).obj n ↦ M) σ ≫
        (twistedChainsConstantIso X M).inv.app n =
      ιTwistedChains ((constantFunctor X).obj M) σ :=
  ι_twistedChainsConstantFrom X M n σ

variable (X) in
/-- The comparison of twisted chains with ordinary singular chains is natural in the coefficient
module: a morphism of modules acts on the twisted side through the constant systems it induces,
and on the singular side summandwise. -/
lemma twistedChainsConstantIso_hom_naturality {M N : ModuleCat.{max v w} R} (φ : M ⟶ N) :
    twistedChainsCoefficientMap ((constantFunctor X).map φ) ≫
        (twistedChainsConstantIso X N).hom =
      (twistedChainsConstantIso X M).hom ≫
        Functor.whiskerLeft (TopCat.toSSet.obj X) ((sigmaConst.{v}).map φ) := by
  refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [ιTwistedChains_twistedChainsCoefficientMap_app_assoc,
    ιTwistedChains_twistedChainsConstantIso_hom_app,
    ιTwistedChains_twistedChainsConstantIso_hom_app_assoc]
  exact (Sigma.ι_map (f := fun _ : (TopCat.toSSet.obj X).obj n ↦ N)
    (g := fun _ : (TopCat.toSSet.obj X).obj n ↦ M) (fun _ ↦ φ) σ).symm

variable (X) in
/-- For a constant local coefficient system, the twisted chain complex is the ordinary singular
chain complex with coefficients in the same module. -/
def twistedChainComplexConstantIso (M : ModuleCat.{max v w} R) :
    twistedChainComplex ((constantFunctor X).obj M) ≅
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).obj M).obj X :=
  twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M) ≪≫
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (twistedChainsConstantIso X M)

variable (X) in
/-- In each degree, the comparison of the twisted chain complex with the ordinary singular chain
complex carries the summand of a simplex `σ` onto the summand of `σ`. -/
-- Not `@[simp]`: `simp` first rewrites the composite's source object to `M`, after which this
-- left-hand side never matches; use `rw` or apply it as a term.
@[reassoc]
lemma ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f (M : ModuleCat.{max v w} R) (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    ιTwistedChainComplex ((constantFunctor X).obj M) k σ ≫
        (twistedChainComplexConstantIso X M).hom.f k =
      Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ M) σ :=
  (ιTwistedChainComplex_isoAlternatingFaceMapComplex_hom_f_assoc
      ((constantFunctor X).obj M) k σ
      ((twistedChainsConstantIso X M).hom.app (Opposite.op ⦋k⦌))).trans
    (ιTwistedChains_twistedChainsConstantIso_hom_app X M (Opposite.op ⦋k⦌) σ)

variable (X) in
/-- In each degree, the inverse of the comparison of the twisted chain complex with the ordinary
singular chain complex carries the summand of a simplex `σ` onto the twisted summand of `σ`. -/
-- No `reassoc` here, unlike for the forward comparison: the coproduct is only definitionally the
-- degree-`k` term of the singular chain complex, so `Category.assoc` cannot see through the left
-- hand side and the reassociated lemma would come out unassociated, hence redundant.
@[simp]
lemma ι_twistedChainComplexConstantIso_inv_f (M : ModuleCat.{max v w} R) (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋k⦌ ↦ M) σ ≫
        (twistedChainComplexConstantIso X M).inv.f k =
      ιTwistedChainComplex ((constantFunctor X).obj M) k σ :=
  (ι_twistedChainsConstantIso_inv_app_assoc X M (Opposite.op ⦋k⦌) σ
      ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).inv.f k)).trans
    (ιTwistedChains_isoAlternatingFaceMapComplex_inv_f ((constantFunctor X).obj M) k σ)

variable (X) in
/-- The comparison of the twisted chain complex with the ordinary singular chain complex is
natural in the coefficient module. -/
@[reassoc]
lemma twistedChainComplexConstantIso_hom_naturality {M N : ModuleCat.{max v w} R} (φ : M ⟶ N) :
    twistedChainComplexCoefficientMap ((constantFunctor X).map φ) ≫
        (twistedChainComplexConstantIso X N).hom =
      (twistedChainComplexConstantIso X M).hom ≫
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{max v w} R)).map φ).app X := by
  -- `((AlgebraicTopology.singularChainComplexFunctor _).obj M).obj X` and
  -- `((AlgebraicTopology.singularChainComplexFunctor _).map φ).app X` agree with
  -- `(AlgebraicTopology.alternatingFaceMapComplex _).obj (TopCat.toSSet.obj X ⋙ sigmaConst.obj M)`
  -- and its whiskered map only at default transparency, and `twistedChainComplexConstantIso`
  -- unfolds to the composite through `twistedChainComplexIsoAlternatingFaceMapComplex` on that
  -- codomain. Rewriting with `rw`/`simp` cannot bridge that codomain mismatch, so `change`
  -- exposes the alternating-face presentation once before the `calc` chain.
  change twistedChainComplexCoefficientMap ((constantFunctor X).map φ) ≫
      ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj N)).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map
          (twistedChainsConstantIso X N).hom) =
    ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map
          (twistedChainsConstantIso X M).hom) ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map
        (Functor.whiskerLeft (TopCat.toSSet.obj X) ((sigmaConst.{v}).map φ))
  calc twistedChainComplexCoefficientMap ((constantFunctor X).map φ) ≫
        ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj N)).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsConstantIso X N).hom)
      = (twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (twistedChainsCoefficientMap ((constantFunctor X).map φ) ≫
              (twistedChainsConstantIso X N).hom) := by
        rw [twistedChainComplexIsoAlternatingFaceMapComplex_hom_naturality_assoc, Functor.map_comp]
    _ = (twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            ((twistedChainsConstantIso X M).hom ≫
              Functor.whiskerLeft (TopCat.toSSet.obj X) ((sigmaConst.{v}).map φ)) := by
        rw [twistedChainsConstantIso_hom_naturality]
    _ = ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map (twistedChainsConstantIso X M).hom) ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (Functor.whiskerLeft (TopCat.toSSet.obj X) ((sigmaConst.{v}).map φ)) := by
        simp only [Functor.map_comp, Category.assoc]

variable (X) in
/-- For a constant local coefficient system, twisted homology is ordinary singular homology. -/
def twistedHomologyConstantIso (M : ModuleCat.{max v w} R) (k : ℕ) :
    twistedHomology ((constantFunctor X).obj M) k ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v w} R) k).obj M).obj X :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (twistedChainComplexConstantIso X M)

-- Not `simp` lemmas, here or for the relative comparison in
-- `TauCeti.AlgebraicTopology.Singular.Twisted.Relative`: the comparison isomorphism is the simp
-- normal form, so that the lemmas relating it to the other maps of the theory can themselves be
-- `simp`.  They are stated for rewriting a comparison down to the chain level when needed.
variable (X) in
/-- The comparison of twisted homology with ordinary singular homology is the map induced on
homology by the comparison of the chain complexes. -/
lemma twistedHomologyConstantIso_hom (M : ModuleCat.{max v w} R) (k : ℕ) :
    (twistedHomologyConstantIso X M k).hom =
      HomologicalComplex.homologyMap (twistedChainComplexConstantIso X M).hom k :=
  (rfl)

variable (X) in
/-- The inverse of the comparison of twisted homology with ordinary singular homology is the map
induced on homology by the inverse comparison of the chain complexes. -/
lemma twistedHomologyConstantIso_inv (M : ModuleCat.{max v w} R) (k : ℕ) :
    (twistedHomologyConstantIso X M k).inv =
      HomologicalComplex.homologyMap (twistedChainComplexConstantIso X M).inv k :=
  (rfl)

variable (X) in
/-- The comparison of twisted homology with ordinary singular homology is natural in the
coefficient module. -/
lemma twistedHomologyConstantIso_hom_naturality {M N : ModuleCat.{max v w} R} (φ : M ⟶ N)
    (k : ℕ) :
    twistedHomologyCoefficientMap ((constantFunctor X).map φ) k ≫
        (twistedHomologyConstantIso X N k).hom =
      (twistedHomologyConstantIso X M k).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v w} R) k).map φ).app X :=
  ((CommSq.mk (twistedChainComplexConstantIso_hom_naturality X φ)).map
    (HomologicalComplex.homologyFunctor _ _ k)).w

end Constant

section ConstantMap

variable (f : X ⟶ Y) (M : ModuleCat.{max v w} R)

/-- The comparison of twisted chains with ordinary singular chains is natural in the space: a
continuous map acts on both sides by pushing singular simplices forward, once the pullback of a
constant system is identified with the constant system. -/
lemma twistedChainsConstantIso_hom_space_naturality :
    twistedChainsMap f ((constantFunctor Y).obj M) ≫ (twistedChainsConstantIso Y M).hom =
      twistedChainsCoefficientMap (pullbackConstantIso f.hom M).hom ≫
        (twistedChainsConstantIso X M).hom ≫
          Functor.whiskerRight (TopCat.toSSet.map f) ((sigmaConst.{v}).obj M) := by
  refine NatTrans.ext (funext fun n ↦ twistedChains_hom_ext _ fun σ ↦ ?_)
  -- The coefficient modules on the two sides agree only definitionally, so rewriting with the
  -- summand formulas leaves a goal that `rw` can no longer see into; each step is therefore
  -- applied as a term.
  have key : ιTwistedChains ((constantFunctor X).obj M) σ ≫
        (twistedChainsConstantIso X M).hom.app n ≫
          (Functor.whiskerRight (TopCat.toSSet.map f) ((sigmaConst.{v}).obj M)).app n =
      Sigma.ι (fun _ : (TopCat.toSSet.obj Y).obj n ↦ M) ((TopCat.toSSet.map f).app n σ) :=
    (ιTwistedChains_twistedChainsConstantIso_hom_app_assoc X M n σ _).trans
      ((Sigma.ι_comp_map' (f := fun _ : (TopCat.toSSet.obj Y).obj n ↦ M)
          (g := fun _ : (TopCat.toSSet.obj X).obj n ↦ M)
          (fun τ ↦ (TopCat.toSSet.map f).app n τ) (fun _ ↦ 𝟙 M) σ).trans
        (Category.id_comp _))
  refine ((ιTwistedChains_twistedChainsMap_app_assoc f ((constantFunctor Y).obj M) n σ
      ((twistedChainsConstantIso Y M).hom.app n)).trans
    (ιTwistedChains_twistedChainsConstantIso_hom_app Y M n _)).trans ?_
  refine Eq.trans ?_ (ιTwistedChains_twistedChainsCoefficientMap_app_assoc
    (pullbackConstantIso f.hom M).hom n σ _).symm
  rw [pullbackConstantIso_hom_app]
  exact key.symm.trans (Category.id_comp _).symm

/-- The chain-complex form of `twistedChainsConstantIso_hom_space_naturality`. -/
@[reassoc]
lemma twistedChainComplexConstantIso_hom_space_naturality :
    twistedChainComplexMap f ((constantFunctor Y).obj M) ≫
        (twistedChainComplexConstantIso Y M).hom =
      twistedChainComplexCoefficientMap (pullbackConstantIso f.hom M).hom ≫
        (twistedChainComplexConstantIso X M).hom ≫
          ((AlgebraicTopology.singularChainComplexFunctor
            (ModuleCat.{max v w} R)).obj M).map f := by
  -- As in `twistedChainComplexConstantIso_hom_naturality`, the singular chain complex functor on
  -- objects and on `f` agrees with `AlgebraicTopology.alternatingFaceMapComplex` applied to
  -- `TopCat.toSSet` whiskered with `sigmaConst` only at default transparency, so `rw`/`simp`
  -- cannot rewrite `(twistedChainComplexConstantIso _ M).hom` across the codomain mismatch;
  -- `change` switches the whole equality to the alternating-face presentation once before `calc`.
  change twistedChainComplexMap f ((constantFunctor Y).obj M) ≫
      ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor Y).obj M)).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map
          (twistedChainsConstantIso Y M).hom) =
    twistedChainComplexCoefficientMap (pullbackConstantIso f.hom M).hom ≫
      ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex _).map
          (twistedChainsConstantIso X M).hom) ≫
      (AlgebraicTopology.alternatingFaceMapComplex _).map
        (Functor.whiskerRight (TopCat.toSSet.map f) ((sigmaConst.{v}).obj M))
  calc twistedChainComplexMap f ((constantFunctor Y).obj M) ≫
        ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor Y).obj M)).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (twistedChainsConstantIso Y M).hom)
      = (twistedChainComplexIsoAlternatingFaceMapComplex
          ((pullback f.hom).obj ((constantFunctor Y).obj M))).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (twistedChainsMap f ((constantFunctor Y).obj M) ≫
              (twistedChainsConstantIso Y M).hom) := by
        rw [twistedChainComplexIsoAlternatingFaceMapComplex_hom_space_naturality_assoc,
          Functor.map_comp]
    _ = (twistedChainComplexIsoAlternatingFaceMapComplex
          ((pullback f.hom).obj ((constantFunctor Y).obj M))).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (twistedChainsCoefficientMap (pullbackConstantIso f.hom M).hom ≫
              (twistedChainsConstantIso X M).hom ≫
                Functor.whiskerRight (TopCat.toSSet.map f) ((sigmaConst.{v}).obj M)) := by
        rw [twistedChainsConstantIso_hom_space_naturality]
    _ = twistedChainComplexCoefficientMap (pullbackConstantIso f.hom M).hom ≫
          ((twistedChainComplexIsoAlternatingFaceMapComplex ((constantFunctor X).obj M)).hom ≫
            (AlgebraicTopology.alternatingFaceMapComplex _).map
              (twistedChainsConstantIso X M).hom) ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map
            (Functor.whiskerRight (TopCat.toSSet.map f) ((sigmaConst.{v}).obj M)) := by
        simp only [Functor.map_comp,
          ← twistedChainComplexIsoAlternatingFaceMapComplex_hom_naturality_assoc, Category.assoc]

/-- The homology form of `twistedChainsConstantIso_hom_space_naturality`. -/
lemma twistedHomologyConstantIso_hom_space_naturality (k : ℕ) :
    twistedHomologyMap f ((constantFunctor Y).obj M) k ≫ (twistedHomologyConstantIso Y M k).hom =
      twistedHomologyCoefficientMap (pullbackConstantIso f.hom M).hom k ≫
        (twistedHomologyConstantIso X M k).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v w} R) k).obj M).map f :=
  ((HomologicalComplex.homologyFunctor _ _ k).map_comp _ _).symm.trans
    ((congrArg (fun φ ↦ (HomologicalComplex.homologyFunctor _ _ k).map φ)
      (twistedChainComplexConstantIso_hom_space_naturality f M)).trans
      (by rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl))

end ConstantMap

end LocalCoefficientSystem

end TauCeti
