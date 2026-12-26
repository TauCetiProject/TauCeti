/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.SimplexLifts
import TauCeti.Topology.Homotopy.SerreFibration.MappingSpace

/-!
# The cohomology of the simplicial space of lifts of a Serre fibration

Let `p : E ⟶ B` be a Serre fibration, over an arbitrary base `B`. The singular simplices of `E` in
degree `s`, topologized as the lifts along `p` of the singular `s`-simplices `σ` of `B`, form a
simplicial space `TopCat.Hom.simplexLifts p`. This file computes its cohomology in the direction of
the fibres and then in the direction of the base:

`H^s (s ↦ H^q(simplexLifts p s; M)) ≅ H^s(B; H^q(F; M))`,

the cohomology of `B` with values in the local system `b ↦ H^q(p⁻¹(b); M)` of the cohomology of the
fibres. In Dress's construction of the Serre spectral sequence, from the double complex of singular
cochains of this simplicial space, this is the identification of the second page.

There are two steps. Evaluation at a point `v` of `Δˢ` is a weak equivalence from the space of lifts
of `σ` to the fibre of `p` over `σ v`, so at the initial vertex it identifies the cohomology of the
space of lifts of `σ` with the value at `σ` of the local system
(`TauCeti.TopCat.initialVertexRestriction`). Since the space of lifts in degree `s` is a disjoint
union over `σ`, a class on it is then a family of values of the local system, that is, an
`s`-cochain of `B`. The face which omits the initial vertex moves the point of evaluation; the
evaluations at two points of `Δˢ`, as of any contractible space, differ by transport along `σ`
(`TauCeti.TopCat.pullbackFiberCohomologyTransport_comp_singularCohomologyMap_liftEval`), which is
how the local system enters the coboundary. So the identification respects the cosimplicial
structure.

## Main definitions

* `TopCat.Hom.simplexLiftsCohomology`: the cosimplicial module `s ↦ H^q(simplexLifts p s; M)`.
* `TauCeti.TopCat.cochainsToSimplexLiftsCohomology`: the map to it from the cosimplicial module of
  singular cochains of `B` with values in the local system of fibre cohomology.
* `TauCeti.TopCat.cohomologyIsoSimplexLifts`: the resulting isomorphism from `H^s(B; H^q(F; M))` to
  the cohomology of the cosimplicial module.

## Main results

* `TauCeti.TopCat.isIso_singularCohomologyMap_liftEval`: evaluation of the lifts of a simplex
  induces isomorphisms on cohomology.
* `TauCeti.TopCat.isIso_cochainsToSimplexLiftsCohomology`: the map of cosimplicial modules is an
  isomorphism.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TauCeti.LocalCoefficientSystem

universe w w' v u

/-! ### The cohomology of the simplicial space of lifts -/

-- `rw` has to see that the terms of the composite functor `TopCat.Hom.simplexLiftsCohomology` below
-- are singular cohomology modules, the source of the restrictions to the lifts of a simplex.
attribute [local implicit_reducible] TauCeti.singularCohomologyFunctor

namespace TopCat.Hom

section General

variable {E B : TopCat.{u}} (p : E ⟶ B) {C : Type*} [Category.{v} C] [HasCoproducts.{u} C]
  [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (q : ℕ)

/-- The cohomology in degree `q` of the simplicial space of lifts of singular simplices along
`p : E ⟶ B`, as a cosimplicial module. -/
abbrev simplexLiftsCohomology : CosimplicialObject (ModuleCat.{v} k) :=
  p.simplexLifts.rightOp ⋙ TauCeti.singularCohomologyFunctor R k M q

end General

variable {E B : TopCat.{u}} (p : E ⟶ B)
  {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (q : ℕ)

/-- In each degree, the cohomology of the simplicial space of lifts is the product, over the
singular simplices `σ` of the base, of the cohomology of the spaces of lifts of `σ`. -/
def isLimitFanSimplexLiftsCohomology (n : SimplexCategory) :
    IsLimit (Fan.mk ((p.simplexLiftsCohomology R k M q).obj n)
      (fun σ : (TopCat.toSSet.obj B).obj (op n) ↦
        TopCat.singularCohomologyMap (p.simplexLiftsι σ) q)) :=
  TauCeti.isLimitFanSingularCohomology
    (fun σ : (TopCat.toSSet.obj B).obj (op n) ↦ p.liftsOfSimplex σ) (ModuleCat.{u} A) R k M q

variable {p R k M q} in
/-- Two maps into the cohomology of the simplicial space of lifts in degree `n` are equal if their
restrictions to the lifts of every singular `n`-simplex of the base are equal. -/
lemma simplexLiftsCohomology_hom_ext {n : SimplexCategory} {X : ModuleCat.{u} k}
    {f g : X ⟶ (p.simplexLiftsCohomology R k M q).obj n}
    (h : ∀ σ : (TopCat.toSSet.obj B).obj (op n),
      f ≫ TopCat.singularCohomologyMap (p.simplexLiftsι σ) q =
        g ≫ TopCat.singularCohomologyMap (p.simplexLiftsι σ) q) : f = g :=
  Fan.IsLimit.hom_ext (p.isLimitFanSimplexLiftsCohomology R k M q n) f g h

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
  {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (q : ℕ)

/-! ### Evaluation of lifts on cohomology -/

include hp in
/-- **The cohomology of the lifts of a simplex.** Evaluation at a point `v` of `Δⁿ` induces an
isomorphism from the cohomology of the fibre of a Serre fibration `p` over `g v` to that of the
space of lifts of `g : Δⁿ → B` along `p`. -/
theorem isIso_singularCohomologyMap_liftEval {n : SimplexCategory}
    (g : C(SimplexCategory.toTop.{u}.obj n, B)) {v : SimplexCategory.toTop.{u}.obj n} {b : B}
    (h : g v = b) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (p.liftEval g h) q) :=
  (isWeakHomotopyEquivalence_liftEval hp g h).isIso_singularCohomologyMap R k M q

/-- **Evaluations at two points differ by transport.** For a contractible space `K`, transport along
`g : K → B` from the fibre over `g v₀` to the fibre over `g v₁`, followed by restriction along
evaluation of lifts at `v₁`, is restriction along evaluation of lifts at `v₀`. -/
@[reassoc (attr := simp)]
theorem pullbackFiberCohomologyTransport_comp_singularCohomologyMap_liftEval
    {K : _root_.TopCat.{u}} [ContractibleSpace K] (g : C(K, B)) {v₀ v₁ : K} {b₀ b₁ : B}
    (h₀ : g v₀ = b₀) (h₁ : g v₁ = b₁) :
    pullbackFiberCohomologyTransport hp R k M q (_root_.TopCat.ofHom g) h₀ h₁ ≫
        _root_.TopCat.singularCohomologyMap (p.liftEval g h₁) q =
      _root_.TopCat.singularCohomologyMap (p.liftEval g h₀) q := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M q (_root_.TopCat.ofHom g) h₀
  obtain ⟨γ⟩ := PathConnectedSpace.joined v₀ v₁
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
      (p.pullbackFiberι (_root_.TopCat.ofHom g) h₀) q),
    singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport_assoc,
    ← _root_.TopCat.singularCohomologyMap_comp, ← _root_.TopCat.singularCohomologyMap_comp]
  exact ((p.liftEvalHomotopy g γ h₀ h₁).congr_singularCohomologyMap R k M q).symm

/-! ### Restriction to the lifts of a singular simplex -/

/-- Restriction along evaluation of lifts at the initial vertex, as a map from the value of the
local system of fibre cohomology at the initial vertex of a singular simplex `σ` to the cohomology
of the space of lifts of `σ`. -/
def initialVertexRestriction {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    (serreFiberCohomologyLocalSystem hp R k M q).obj (initialVertex σ) ⟶
      (p.liftsOfSimplex σ).singularCohomology R k M q :=
  (serreFiberCohomologyLocalSystemObjIso hp R k M q (initialVertex σ)).hom ≫
    _root_.TopCat.singularCohomologyMap (p.liftEval (simplexMap σ) rfl) q

/-- Restriction along evaluation at the initial vertex is the map induced on cohomology by
evaluation of lifts, after the identification of the value of the local system with the cohomology
of the fibre. -/
lemma initialVertexRestriction_def {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    initialVertexRestriction hp R k M q σ =
      (serreFiberCohomologyLocalSystemObjIso hp R k M q (initialVertex σ)).hom ≫
        _root_.TopCat.singularCohomologyMap (p.liftEval (simplexMap σ) rfl) q :=
  (rfl)

instance isIso_initialVertexRestriction {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj B).obj n) : IsIso (initialVertexRestriction hp R k M q σ) := by
  have := isIso_singularCohomologyMap_liftEval hp R k M q (simplexMap σ)
    (v := SimplexCategory.toTopInitialVertex n.unop) rfl
  rw [initialVertexRestriction_def]
  infer_instance

/-- **Restriction to the lifts of a simplex is compatible with reindexing.** For a reindexing `α` of
a singular simplex `σ`, transport in the local system of fibre cohomology from the initial vertex of
the reindexed simplex back to that of `σ`, followed by restriction to the lifts of `σ`, is
restriction to the lifts of the reindexed simplex, followed by the map induced by restriction of
lifts along `α`. -/
@[reassoc]
theorem map_inv_vertexTransport_comp_initialVertexRestriction {m n : SimplexCategoryᵒᵖ}
    (α : m ⟶ n) (σ : (TopCat.toSSet.obj B).obj m) :
    (serreFiberCohomologyLocalSystem hp R k M q).map (inv (vertexTransport α σ)) ≫
        initialVertexRestriction hp R k M q σ =
      initialVertexRestriction hp R k M q ((TopCat.toSSet.obj B).map α σ) ≫
        _root_.TopCat.singularCohomologyMap (p.liftPrecomp (SimplexCategory.toTop.map α.unop)
          (simplexMap σ) (simplexMap_map α σ).symm) q := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined
    (SimplexCategory.toTop.{u}.map α.unop (SimplexCategory.toTopInitialVertex n.unop))
    (SimplexCategory.toTopInitialVertex m.unop)
  -- Transport along the image of `γ`, followed by evaluation at its end point, is evaluation at its
  -- starting point.
  have h := pullbackFiberCohomologyTransport_comp_singularCohomologyMap_liftEval hp R k M q
    (simplexMap σ) (v₀ := SimplexCategory.toTop.{u}.map α.unop
      (SimplexCategory.toTopInitialVertex n.unop))
    (v₁ := SimplexCategory.toTopInitialVertex m.unop) rfl rfl
  rw [← fiberCohomologyTransport_map_eq_pullbackFiberCohomologyTransport hp R k M q
    (_root_.TopCat.ofHom (simplexMap σ)) γ] at h
  rw [inv_vertexTransport, pathTransport_eq_mk σ γ]
  refine (congrArg (· ≫ _) (serreFiberCohomologyLocalSystem_map_mk hp R k M q
    (b₀ := initialVertex ((TopCat.toSSet.obj B).map α σ)) (b₁ := initialVertex σ)
    (γ.map (simplexMap σ).continuous))).trans ?_
  simp only [initialVertexRestriction, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← _root_.TopCat.singularCohomologyMap_comp, p.liftPrecomp_comp_liftEval]
  -- The initial vertex of the reindexed simplex is the value of `σ` at the image of the initial
  -- vertex under `α` by definition.
  exact congrArg (_ ≫ ·) h

/-! ### Comparison with cochains of the base -/

/-- In degree `n`, the map sending an `n`-cochain `c` of the base with values in the local system of
fibre cohomology to the class on the space of lifts of singular `n`-simplices which restricts, on
the lifts of a singular simplex `σ`, to the pullback of `c σ` along evaluation at the initial
vertex. -/
def cochainsToSimplexLiftsCohomologyApp (n : SimplexCategory) :
    (cochains (serreFiberCohomologyLocalSystem hp R k M q)).obj n ⟶
      (p.simplexLiftsCohomology R k M q).obj n :=
  Fan.IsLimit.lift (p.isLimitFanSimplexLiftsCohomology R k M q n) fun σ ↦
    ModuleCat.ofHom (cochainsEval _ σ) ≫ initialVertexRestriction hp R k M q σ

/-- On the lifts of a singular simplex `σ`, the class of a cochain is the pullback of its value at
`σ` along evaluation at the initial vertex. -/
@[reassoc (attr := simp)]
theorem cochainsToSimplexLiftsCohomologyApp_comp {n : SimplexCategory}
    (σ : (TopCat.toSSet.obj B).obj (op n)) :
    cochainsToSimplexLiftsCohomologyApp hp R k M q n ≫
        _root_.TopCat.singularCohomologyMap (p.simplexLiftsι σ) q =
      ModuleCat.ofHom (cochainsEval _ σ) ≫ initialVertexRestriction hp R k M q σ :=
  Fan.IsLimit.fac (p.isLimitFanSimplexLiftsCohomology R k M q n) _ σ

/-- **Cochains with values in the cohomology of the fibres, and the cohomology of lifts.** The map
of cosimplicial modules sending a cochain `c` of the base with values in the local system of fibre
cohomology to the class on the simplicial space of lifts which restricts, on the lifts of a singular
simplex `σ`, to the pullback of `c σ` along evaluation at the initial vertex. -/
def cochainsToSimplexLiftsCohomology :
    cochains (serreFiberCohomologyLocalSystem hp R k M q) ⟶ p.simplexLiftsCohomology R k M q where
  app := cochainsToSimplexLiftsCohomologyApp hp R k M q
  naturality m n α := by
    refine _root_.TopCat.Hom.simplexLiftsCohomology_hom_ext fun σ ↦ ?_
    have h₁ : (cochains (serreFiberCohomologyLocalSystem hp R k M q)).map α ≫
          ModuleCat.ofHom (cochainsEval _ σ) =
        ModuleCat.ofHom (cochainsEval _ ((TopCat.toSSet.obj B).map α.op σ)) ≫
          (serreFiberCohomologyLocalSystem hp R k M q).map (inv (vertexTransport α.op σ)) := by
      ext c
      exact cochains_map_eval _ α c σ
    rw [Category.assoc, Category.assoc, Functor.comp_map, Functor.rightOp_map,
      singularCohomologyFunctor_map, Quiver.Hom.unop_op, ← _root_.TopCat.singularCohomologyMap_comp,
      p.simplexLiftsι_comp_map, _root_.TopCat.singularCohomologyMap_comp,
      cochainsToSimplexLiftsCohomologyApp_comp, cochainsToSimplexLiftsCohomologyApp_comp_assoc,
      reassoc_of% h₁, map_inv_vertexTransport_comp_initialVertexRestriction]

/-- The component in degree `n` of the map of cosimplicial modules
`TauCeti.TopCat.cochainsToSimplexLiftsCohomology`. -/
@[simp]
lemma cochainsToSimplexLiftsCohomology_app (n : SimplexCategory) :
    (cochainsToSimplexLiftsCohomology hp R k M q).app n =
      cochainsToSimplexLiftsCohomologyApp hp R k M q n :=
  (rfl)

/-- **The cohomology of the lifts computes cochains with values in the cohomology of the fibres.**
For a Serre fibration `p`, the map from the cosimplicial module of cochains of `B` with values in
the local system `b ↦ H^q(p⁻¹(b); M)` to the cosimplicial module `s ↦ H^q(simplexLifts p s; M)` is
an isomorphism. -/
instance isIso_cochainsToSimplexLiftsCohomology :
    IsIso (cochainsToSimplexLiftsCohomology hp R k M q) := by
  have (n : SimplexCategory) : IsIso ((cochainsToSimplexLiftsCohomology hp R k M q).app n) := by
    rw [cochainsToSimplexLiftsCohomology_app, ConcreteCategory.isIso_iff_bijective]
    have happ (c) (σ : (TopCat.toSSet.obj B).obj (op n)) :
        _root_.TopCat.singularCohomologyMap (p.simplexLiftsι σ) q
            (cochainsToSimplexLiftsCohomologyApp hp R k M q n c) =
          initialVertexRestriction hp R k M q σ (cochainsEval _ σ c) :=
      ConcreteCategory.congr_hom (cochainsToSimplexLiftsCohomologyApp_comp hp R k M q σ) c
    refine ⟨fun c d h ↦ cochains_ext _ fun σ ↦ ?_, fun y ↦ ?_⟩
    · refine ((ConcreteCategory.isIso_iff_bijective _).1
        (isIso_initialVertexRestriction hp R k M q σ)).1 ?_
      rw [← happ, ← happ, h]
    · refine ⟨eqToHom (cochains_obj _ n).symm fun σ ↦ inv (initialVertexRestriction hp R k M q σ)
        (_root_.TopCat.singularCohomologyMap (p.simplexLiftsι σ) q y), ?_⟩
      refine Concrete.isLimit_ext _ (p.isLimitFanSimplexLiftsCohomology R k M q n) _ _ fun ⟨σ⟩ ↦ ?_
      rw [Fan.mk_π_app, happ, cochainsEval_eqToHom_cochains_obj_symm,
        ← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
  exact NatIso.isIso_of_isIso_app _

/-! ### The second page -/

/-- **The cohomology of the columns.** For a Serre fibration `p : E ⟶ B` over an arbitrary base, the
cohomology in degree `s` of the cosimplicial module of the cohomology groups `H^q` of the simplicial
space of lifts of singular simplices is the cohomology `H^s(B; H^q(F; M))` of the base with values
in the local system of the cohomology of the fibres of `p`. -/
def cohomologyIsoSimplexLifts (s : ℕ) :
    cohomology (serreFiberCohomologyLocalSystem hp R k M q) s ≅
      ((alternatingCofaceMapComplex _).obj (p.simplexLiftsCohomology R k M q)).homology s :=
  HomologicalComplex.homologyMapIso
    (eqToIso (cochainComplex_eq (serreFiberCohomologyLocalSystem hp R k M q)) ≪≫
      (alternatingCofaceMapComplex _).mapIso
        (asIso (cochainsToSimplexLiftsCohomology hp R k M q))) s

/-- The identification of the cohomology of the columns is induced by the map of cosimplicial
modules `TauCeti.TopCat.cochainsToSimplexLiftsCohomology`, which pulls back the value of a cochain
at a singular simplex along evaluation of its lifts at the initial vertex. -/
theorem cohomologyIsoSimplexLifts_hom (s : ℕ) :
    (cohomologyIsoSimplexLifts hp R k M q s).hom =
      HomologicalComplex.homologyMap
        (eqToHom (cochainComplex_eq (serreFiberCohomologyLocalSystem hp R k M q)) ≫
          (alternatingCofaceMapComplex _).map (cochainsToSimplexLiftsCohomology hp R k M q)) s :=
  (rfl)

end TauCeti.TopCat
