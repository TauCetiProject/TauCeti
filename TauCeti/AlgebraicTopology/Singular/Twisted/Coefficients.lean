/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
public import TauCeti.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.LocalCoefficient.Exact

/-!
# The coefficient long exact sequence in twisted singular homology

A short exact sequence of local coefficient systems on a space induces a short exact sequence
of twisted singular chain complexes. In each degree the chain module is a coproduct of fibres,
and coproducts of modules are exact. There is no flatness hypothesis on the fibres.

`TauCeti.LocalCoefficientSystem.twistedChainComplexFunctor` preserves finite limits and finite
colimits. Applying the homology sequence to its image gives
`CategoryTheory.ShortComplex.ShortExact.twistedHomologyδ`, the coefficient connecting morphism
`Hₙ(X; L₃) ⟶ Hₘ(X; L₁)` for `m + 1 = n`. The three exactness statements and naturality use the
existing maps `TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap`. In degree zero,
the map `H₀(X; L₂) ⟶ H₀(X; L₃)` is an epimorphism. The connecting maps are also natural along a
continuous map `f : X ⟶ Y`: morphisms from a short exact sequence on `X` to the pullback of one on
`Y`, followed by the maps induced by `f`, commute with them
(`CategoryTheory.ShortComplex.ShortExact.twistedHomologyδ_comp_twistedHomologyMap`).
The coefficient maps commute with negation, on absolute and on relative twisted homology
(`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_neg`,
`TopPair.twistedHomologyCoefficientMap_neg`), and on absolute twisted homology also with
subtraction (`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientMap_sub`). An isomorphism
of local systems induces an isomorphism on absolute and on relative twisted homology
(`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientIso`,
`TopPair.twistedHomologyCoefficientIso`). A short exact sequence of local systems on the ambient
space of a pair also induces a short exact sequence of relative twisted chain complexes
(`TopPair.shortExact_twistedChainComplexCoefficientShortComplex`).

These are sequences varying the coefficients on one space. They supply the geometric connecting
maps needed to compare local-coefficient homology with algebraic homology theories, in particular
group homology for a classifying space.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H (local coefficients).
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Section III.1 (coefficient sequences).

The exactness argument uses the AB4 instance `TauCeti.moduleCat_ab4OfSize` for modules in an
independent universe, together with Mathlib's homology-sequence API.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable (R : Type u) [Ring R] (X : TopCat.{v})

/-- Twisted singular chain complexes as a functor of the local coefficient system.
The abbreviation keeps its objects and maps definitionally identified with the existing
chain complexes and coefficient maps in homology-sequence statements. -/
abbrev twistedChainComplexFunctor :
    LocalCoefficientSystem.{u, v, max v w} R X ⥤ ChainComplex (ModuleCat.{max v w} R) ℕ where
  obj := twistedChainComplex
  map := twistedChainComplexCoefficientMap
  map_id := twistedChainComplexCoefficientMap_id
  map_comp := twistedChainComplexCoefficientMap_comp

/-- The twisted chain functor sends a local system to its twisted chain complex. -/
@[simp]
lemma twistedChainComplexFunctor_obj (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    (twistedChainComplexFunctor R X).obj L = twistedChainComplex L :=
  (rfl)

/-- The twisted chain functor acts by the existing coefficient chain map. -/
@[simp]
lemma twistedChainComplexFunctor_map {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (f : L ⟶ K) :
    (twistedChainComplexFunctor R X).map f = twistedChainComplexCoefficientMap f :=
  (rfl)

/-- **Twisted chains are additive in the coefficients**: the coefficient map of a sum of
morphisms of local systems is the sum of their coefficient maps. -/
instance twistedChainComplexFunctor_additive : (twistedChainComplexFunctor R X).Additive where
  map_add {L _ _ _} := HomologicalComplex.hom_ext _ _ fun _ ↦ twistedChainComplex_hom_ext L
    fun σ ↦ by
      simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add,
        ιTwistedChainComplex_twistedChainComplexCoefficientMap_f, NatTrans.app_add,
        Preadditive.add_comp]

variable {R X}

/-- The map on twisted homology induced by the negative of a morphism of local systems is the
negative of the induced map. -/
@[simp]
lemma twistedHomologyCoefficientMap_neg {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (η : L ⟶ K) (k : ℕ) :
    twistedHomologyCoefficientMap (-η) k = -twistedHomologyCoefficientMap η k :=
  (congrArg (HomologicalComplex.homologyMap · k)
    ((twistedChainComplexFunctor.{u, v, w} R X).map_neg (f := η))).trans
      (HomologicalComplex.homologyMap_neg _ k)

/-- The map on twisted homology induced by a sum of morphisms of local systems is the sum of the
induced maps. -/
@[simp]
lemma twistedHomologyCoefficientMap_add {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (η θ : L ⟶ K) (k : ℕ) :
    twistedHomologyCoefficientMap (η + θ) k =
      twistedHomologyCoefficientMap η k + twistedHomologyCoefficientMap θ k :=
  (congrArg (HomologicalComplex.homologyMap · k)
    ((twistedChainComplexFunctor.{u, v, w} R X).map_add (f := η) (g := θ))).trans
      (HomologicalComplex.homologyMap_add _ _ k)

/-- The map on twisted homology induced by a difference of morphisms of local systems is the
difference of the induced maps. -/
@[simp]
lemma twistedHomologyCoefficientMap_sub {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (η θ : L ⟶ K) (k : ℕ) :
    twistedHomologyCoefficientMap (η - θ) k =
      twistedHomologyCoefficientMap η k - twistedHomologyCoefficientMap θ k :=
  (congrArg (HomologicalComplex.homologyMap · k)
    ((twistedChainComplexFunctor.{u, v, w} R X).map_sub (f := η) (g := θ))).trans
      (HomologicalComplex.homologyMap_sub _ _ k)

/-- The twisted homology maps of an isomorphism of local coefficient systems and of its inverse
compose to the identity. -/
@[reassoc (attr := simp), elementwise]
lemma twistedHomologyCoefficientMap_hom_inv_id
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (e : L ≅ K) (k : ℕ) :
    twistedHomologyCoefficientMap e.hom k ≫ twistedHomologyCoefficientMap e.inv k = 𝟙 _ := by
  rw [← twistedHomologyCoefficientMap_comp, e.hom_inv_id, twistedHomologyCoefficientMap_id]

/-- The twisted homology maps of the inverse of an isomorphism of local coefficient systems and
of the isomorphism compose to the identity. -/
@[reassoc (attr := simp), elementwise]
lemma twistedHomologyCoefficientMap_inv_hom_id
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (e : L ≅ K) (k : ℕ) :
    twistedHomologyCoefficientMap e.inv k ≫ twistedHomologyCoefficientMap e.hom k = 𝟙 _ := by
  rw [← twistedHomologyCoefficientMap_comp, e.inv_hom_id, twistedHomologyCoefficientMap_id]

/-- An isomorphism of local coefficient systems induces an isomorphism on twisted homology. -/
def twistedHomologyCoefficientIso {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (e : L ≅ K) (k : ℕ) :
    twistedHomology L k ≅ twistedHomology K k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (twistedChainComplexCoefficientIso e)

@[simp]
lemma twistedHomologyCoefficientIso_hom {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (e : L ≅ K) (k : ℕ) :
    (twistedHomologyCoefficientIso e k).hom = twistedHomologyCoefficientMap e.hom k := by
  simp only [twistedHomologyCoefficientIso, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, twistedChainComplexCoefficientIso_hom]

@[simp]
lemma twistedHomologyCoefficientIso_inv {L K : LocalCoefficientSystem.{u, v, max v w} R X}
    (e : L ≅ K) (k : ℕ) :
    (twistedHomologyCoefficientIso e k).inv = twistedHomologyCoefficientMap e.inv k := by
  simp only [twistedHomologyCoefficientIso, Functor.mapIso_inv,
    HomologicalComplex.homologyFunctor_map, twistedChainComplexCoefficientIso_inv]

variable (X) in
/-- The inverse comparison with singular homology is natural in the coefficient module. -/
@[reassoc]
lemma twistedHomologyConstantIso_inv_naturality {M N : ModuleCat.{max v w} R} (φ : M ⟶ N) (k : ℕ) :
    (twistedHomologyConstantIso X M k).inv ≫
        twistedHomologyCoefficientMap ((constantFunctor X).map φ) k =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max v w} R) k).map φ).app X ≫
        (twistedHomologyConstantIso X N k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, twistedHomologyConstantIso_hom_naturality]

end TauCeti.LocalCoefficientSystem

namespace TopPair

open TauCeti

variable {R : Type u} [Ring R] {P : TopPair.{v}}

/-- The map on relative twisted chains induced by the negative of a morphism of local systems is
the negative of the induced map. -/
lemma twistedChainComplexCoefficientMap_neg
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) :
    P.twistedChainComplexCoefficientMap (-η) = -P.twistedChainComplexCoefficientMap η := by
  rw [← cancel_epi (P.twistedChainComplexπ L),
    twistedChainComplexπ_comp_twistedChainComplexCoefficientMap, Preadditive.comp_neg,
    twistedChainComplexπ_comp_twistedChainComplexCoefficientMap, ← Preadditive.neg_comp]
  exact congrArg (· ≫ _)
    ((LocalCoefficientSystem.twistedChainComplexFunctor.{u, v, w} R P.fst).map_neg (f := η))

/-- The map on relative twisted homology induced by the negative of a morphism of local systems is
the negative of the induced map. -/
@[simp]
lemma twistedHomologyCoefficientMap_neg
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K) (k : ℕ) :
    P.twistedHomologyCoefficientMap (-η) k = -P.twistedHomologyCoefficientMap η k :=
  (congrArg (HomologicalComplex.homologyMap · k)
    (twistedChainComplexCoefficientMap_neg η)).trans (HomologicalComplex.homologyMap_neg _ k)

/-- An isomorphism of local coefficient systems induces an isomorphism on relative twisted
homology. -/
def twistedHomologyCoefficientIso {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (e : L ≅ K) (k : ℕ) :
    P.twistedHomology L k ≅ P.twistedHomology K k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (P.twistedChainComplexCoefficientIso e)

@[simp]
lemma twistedHomologyCoefficientIso_hom {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (e : L ≅ K) (k : ℕ) :
    (P.twistedHomologyCoefficientIso e k).hom = P.twistedHomologyCoefficientMap e.hom k := by
  simp only [twistedHomologyCoefficientIso, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, twistedChainComplexCoefficientIso_hom]

@[simp]
lemma twistedHomologyCoefficientIso_inv {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (e : L ≅ K) (k : ℕ) :
    (P.twistedHomologyCoefficientIso e k).inv = P.twistedHomologyCoefficientMap e.inv k := by
  simp only [twistedHomologyCoefficientIso, Functor.mapIso_inv,
    HomologicalComplex.homologyFunctor_map, twistedChainComplexCoefficientIso_inv]

end TopPair

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

-- Evaluation in a chain degree is restriction to the initial vertices of singular simplices,
-- followed by the coproduct functor. The discrete-diagram comparison accounts for the two
-- presentations of the same coproduct without unfolding the twisted chain construction.
private def twistedChainComplexFunctorEvalIso (n : ℕ) :
    twistedChainComplexFunctor R X ⋙
        HomologicalComplex.eval (ModuleCat.{max v w} R) (.down ℕ) n ≅
      (CategoryTheory.Functor.whiskeringLeft (Discrete ((TopCat.toSSet.obj X) _⦋n⦌))
        (FundamentalGroupoid X) (ModuleCat.{max v w} R)).obj
        (Discrete.functor (fun σ ↦ initialVertex σ)) ⋙ colim := by
  refine NatIso.ofComponents (fun L ↦ eqToIso (twistedChainComplex_X L n) ≪≫
    (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F :=
      Discrete.functor (fun σ : (TopCat.toSSet.obj X) _⦋n⦌ ↦ initialVertex σ) ⋙ L))).symm) ?_
  intro L K f
  dsimp only [twistedChainComplexFunctor, CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.comp_map,
    HomologicalComplex.eval]
  apply twistedChainComplex_hom_ext L
  intro σ
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc]
  simp

/-- Twisted chains preserve finite limits of local coefficient systems. In particular a
coefficient monomorphism stays injective on chains, without any flatness assumption. -/
instance : PreservesFiniteLimits (twistedChainComplexFunctor.{u, v, w} R X) where
  preservesFiniteLimits J _ _ :=
    HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦ by
      have : PreservesFiniteLimits (twistedChainComplexFunctor R X ⋙
          HomologicalComplex.eval (ModuleCat.{max v w} R) (.down ℕ) n) :=
        preservesFiniteLimits_of_natIso (twistedChainComplexFunctorEvalIso.{u, v, w} n).symm
      infer_instance

/-- Twisted chains preserve finite colimits of local coefficient systems. -/
instance : PreservesFiniteColimits (twistedChainComplexFunctor.{u, v, w} R X) where
  preservesFiniteColimits J _ _ :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦ by
      have : PreservesFiniteColimits (twistedChainComplexFunctor R X ⋙
          HomologicalComplex.eval (ModuleCat.{max v w} R) (.down ℕ) n) :=
        preservesFiniteColimits_of_natIso (twistedChainComplexFunctorEvalIso.{u, v, w} n).symm
      infer_instance

end TauCeti.LocalCoefficientSystem

namespace CategoryTheory.ShortComplex

open TauCeti.LocalCoefficientSystem

/-- Consecutive maps of a coefficient short complex induce maps on twisted homology whose
composite is zero. -/
@[reassoc (attr := simp)]
lemma twistedHomologyCoefficientMap_comp_eq_zero
    {R : Type u} [Ring R] {X : TopCat.{v}}
    (S : ShortComplex (TauCeti.LocalCoefficientSystem.{u, v, max v w} R X)) (n : ℕ) :
    twistedHomologyCoefficientMap S.f n ≫ twistedHomologyCoefficientMap S.g n = 0 :=
  ((S.map (twistedChainComplexFunctor R X)).map
    (HomologicalComplex.homologyFunctor _ _ n)).zero

end CategoryTheory.ShortComplex

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  {S T : ShortComplex (TauCeti.LocalCoefficientSystem.{u, v, max v w} R X)} (hS : S.ShortExact)

include hS

/-- The coefficient connecting morphism in twisted singular homology associated to a short exact
sequence `0 ⟶ L₁ ⟶ L₂ ⟶ L₃ ⟶ 0` of local systems on one space. -/
def twistedHomologyδ (n m : ℕ) (h : m + 1 = n) :
    twistedHomology S.X₃ n ⟶ twistedHomology S.X₁ m :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).δ n m h

/-- The coefficient connecting map is the homology connecting map of the induced short exact
sequence of twisted chain complexes. -/
lemma twistedHomologyδ_eq_δ (n m : ℕ) (h : m + 1 = n) :
    hS.twistedHomologyδ n m h =
      (hS.map_of_exact (twistedChainComplexFunctor R X)).δ n m h :=
  (rfl)

/-- The coefficient connecting map followed by the map induced by `L₁ ⟶ L₂` is zero. -/
@[reassoc (attr := simp)]
lemma twistedHomologyδ_comp (n m : ℕ) (h : m + 1 = n) :
    hS.twistedHomologyδ n m h ≫ twistedHomologyCoefficientMap S.f m = 0 :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).δ_comp n m h

/-- The map induced by `L₂ ⟶ L₃` followed by the coefficient connecting map is zero. -/
@[reassoc (attr := simp)]
lemma comp_twistedHomologyδ (n m : ℕ) (h : m + 1 = n) :
    twistedHomologyCoefficientMap S.g n ≫ hS.twistedHomologyδ n m h = 0 :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).comp_δ n m h

/-- Exactness at `Hₘ(X; L₁)` in the coefficient long exact sequence. -/
lemma twistedHomology_exact₁ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (hS.twistedHomologyδ_comp n m h)).Exact :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).homology_exact₁ n m h

/-- Exactness at `Hₙ(X; L₂)` in the coefficient long exact sequence. -/
lemma twistedHomology_exact₂ (n : ℕ) :
    (ShortComplex.mk _ _ (S.twistedHomologyCoefficientMap_comp_eq_zero n)).Exact :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).homology_exact₂ n

/-- Exactness at `Hₙ(X; L₃)` in the coefficient long exact sequence. -/
lemma twistedHomology_exact₃ (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk _ _ (hS.comp_twistedHomologyδ n m h)).Exact :=
  (hS.map_of_exact (twistedChainComplexFunctor R X)).homology_exact₃ n m h

/-- A morphism of short exact coefficient sequences commutes with their connecting maps. -/
@[reassoc]
lemma twistedHomologyδ_naturality (hT : T.ShortExact) (φ : S ⟶ T)
    (n m : ℕ) (h : m + 1 = n) :
    hS.twistedHomologyδ n m h ≫ twistedHomologyCoefficientMap φ.τ₁ m =
      twistedHomologyCoefficientMap φ.τ₃ n ≫ hT.twistedHomologyδ n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((twistedChainComplexFunctor R X).mapShortComplex.map φ)
    (hS.map_of_exact _) (hT.map_of_exact _) n m h

/-- The coefficient long exact sequence ends with a surjection
`H₀(X; L₂) ⟶ H₀(X; L₃) ⟶ 0`. -/
lemma epi_twistedHomologyCoefficientMap_zero : Epi (twistedHomologyCoefficientMap S.g 0) := by
  have : Epi (twistedChainComplexCoefficientMap S.g) :=
    (hS.map_of_exact (twistedChainComplexFunctor R X)).epi_g
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    (twistedChainComplexCoefficientMap S.g) 0 (by simp)

section Map

variable {Y : TopCat.{v}} (f : X ⟶ Y)
  {S' : ShortComplex (TauCeti.LocalCoefficientSystem.{u, v, max v w} R Y)} (hS' : S'.ShortExact)
  (η₁ : S.X₁ ⟶ (TauCeti.LocalCoefficientSystem.pullback f.hom).obj S'.X₁)
  (η₂ : S.X₂ ⟶ (TauCeti.LocalCoefficientSystem.pullback f.hom).obj S'.X₂)
  (η₃ : S.X₃ ⟶ (TauCeti.LocalCoefficientSystem.pullback f.hom).obj S'.X₃)

/-- **The coefficient connecting map is natural along continuous maps**: let `f : X ⟶ Y`, let
`0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` and `0 ⟶ S'₁ ⟶ S'₂ ⟶ S'₃ ⟶ 0` be short exact sequences of local systems on
`X` and on `Y`, and let `ηᵢ : Sᵢ ⟶ f^* S'ᵢ` be morphisms compatible with the maps of the two
sequences. Then the maps `Hₙ(X; Sᵢ) ⟶ Hₙ(Y; S'ᵢ)` induced by `ηᵢ` and `f` commute with the
connecting maps. -/
@[reassoc]
lemma twistedHomologyδ_comp_twistedHomologyMap
    (h₁₂ : S.f ≫ η₂ = η₁ ≫ (TauCeti.LocalCoefficientSystem.pullback f.hom).map S'.f)
    (h₂₃ : S.g ≫ η₃ = η₂ ≫ (TauCeti.LocalCoefficientSystem.pullback f.hom).map S'.g)
    (n m : ℕ) (h : m + 1 = n) :
    hS.twistedHomologyδ n m h ≫ twistedHomologyCoefficientMap η₁ m ≫
        twistedHomologyMap f S'.X₁ m =
      twistedHomologyCoefficientMap η₃ n ≫ twistedHomologyMap f S'.X₃ n ≫
        hS'.twistedHomologyδ n m h := by
  -- The coefficient maps of the `ηᵢ` followed by the chain maps induced by `f` form a morphism
  -- between the two short exact sequences of twisted chain complexes.
  have hcomm {L₁ L₂ : TauCeti.LocalCoefficientSystem.{u, v, max v w} R X}
      {K₁ K₂ : TauCeti.LocalCoefficientSystem.{u, v, max v w} R Y} (a : L₁ ⟶ L₂) (b : K₁ ⟶ K₂)
      (ζ₁ : L₁ ⟶ (TauCeti.LocalCoefficientSystem.pullback f.hom).obj K₁)
      (ζ₂ : L₂ ⟶ (TauCeti.LocalCoefficientSystem.pullback f.hom).obj K₂)
      (hζ : a ≫ ζ₂ = ζ₁ ≫ (TauCeti.LocalCoefficientSystem.pullback f.hom).map b) :
      twistedChainComplexCoefficientMap a ≫ twistedChainComplexCoefficientMap ζ₂ ≫
          twistedChainComplexMap f K₂ =
        (twistedChainComplexCoefficientMap ζ₁ ≫ twistedChainComplexMap f K₁) ≫
          twistedChainComplexCoefficientMap b := by
    rw [← twistedChainComplexCoefficientMap_comp_assoc, hζ,
      twistedChainComplexCoefficientMap_comp_assoc, Category.assoc,
      twistedChainComplexMap_naturality]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.Hom.mk (S₁ := S.map (twistedChainComplexFunctor R X))
      (S₂ := S'.map (twistedChainComplexFunctor R Y))
      (twistedChainComplexCoefficientMap η₁ ≫ twistedChainComplexMap f S'.X₁)
      (twistedChainComplexCoefficientMap η₂ ≫ twistedChainComplexMap f S'.X₂)
      (twistedChainComplexCoefficientMap η₃ ≫ twistedChainComplexMap f S'.X₃)
      (hcomm S.f S'.f η₁ η₂ h₁₂).symm (hcomm S.g S'.g η₂ η₃ h₂₃).symm)
    (hS.map_of_exact _) (hS'.map_of_exact _) n m h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hδ
  rw [twistedHomologyδ_eq_δ, twistedHomologyδ_eq_δ]
  exact hδ

end Map

end CategoryTheory.ShortComplex.ShortExact

namespace TopPair

open TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (S : ShortComplex (TauCeti.LocalCoefficientSystem.{u, v, max v w} R P.fst))

/-- The sequence of relative twisted chain complexes of a pair induced by a short complex of local
coefficient systems on its ambient space. -/
abbrev twistedChainComplexCoefficientShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk (P.twistedChainComplexCoefficientMap S.f)
    (P.twistedChainComplexCoefficientMap S.g) (by
      rw [← P.twistedChainComplexCoefficientMap_comp, S.zero,
        ← cancel_epi (P.twistedChainComplexπ _),
        P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap, comp_zero,
        ← twistedChainComplexFunctor_map, Functor.map_zero, zero_comp])

/-- A short exact sequence of local coefficient systems on the ambient space of a pair induces a
short exact sequence of relative twisted chain complexes. -/
lemma shortExact_twistedChainComplexCoefficientShortComplex {S : ShortComplex
    (TauCeti.LocalCoefficientSystem.{u, v, max v w} R P.fst)} (hS : S.ShortExact) :
    (P.twistedChainComplexCoefficientShortComplex S).ShortExact := by
  let F := twistedChainComplexFunctor.{u, v, w} R P.snd
  let S' := S.map (TauCeti.LocalCoefficientSystem.pullback P.map.hom)
  have hX := hS.map_of_exact (twistedChainComplexFunctor.{u, v, w} R P.fst)
  have hA := (hS.map_of_exact (TauCeti.LocalCoefficientSystem.pullback P.map.hom)).map_of_exact F
  let i : S'.map F ⟶ S.map (twistedChainComplexFunctor.{u, v, w} R P.fst) :=
    ShortComplex.homMk (twistedChainComplexMap P.map S.X₁) (twistedChainComplexMap P.map S.X₂)
      (twistedChainComplexMap P.map S.X₃)
      (twistedChainComplexMap_naturality P.map S.f)
      (twistedChainComplexMap_naturality P.map S.g)
  let π : S.map (twistedChainComplexFunctor.{u, v, w} R P.fst) ⟶
      P.twistedChainComplexCoefficientShortComplex S :=
    ShortComplex.homMk (P.twistedChainComplexπ S.X₁) (P.twistedChainComplexπ S.X₂)
      (P.twistedChainComplexπ S.X₃)
      (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap S.f)
      (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap S.g)
  have : Epi (S'.map F).g := hA.epi_g
  have hi : i.τ₃ = twistedChainComplexMap P.map S.X₃ := rfl
  have : Mono i.τ₃ := by
    rw [hi]
    infer_instance
  exact hX.of_isColimit_cokernelCofork_of_components hA.exact i π
    (P.twistedChainComplexMap_comp_twistedChainComplexπ S.X₁)
    (P.twistedChainComplexMap_comp_twistedChainComplexπ S.X₂)
    (P.twistedChainComplexMap_comp_twistedChainComplexπ S.X₃)
    (P.isColimitCokernelCoforkTwistedChainComplexπ S.X₁)
    (P.isColimitCokernelCoforkTwistedChainComplexπ S.X₂)
    (P.isColimitCokernelCoforkTwistedChainComplexπ S.X₃)

end TopPair

variable {R : Type u} [Ring R]

/-- **The homology of a space with coefficients in a local system with zero fibres vanishes.** -/
theorem TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_forall_isZero {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (hL : ∀ x, IsZero (L.obj x)) (n : ℕ) :
    IsZero (L.twistedHomology n) :=
  (twistedChainComplexFunctor.{u, v, w} R X ⋙
    HomologicalComplex.homologyFunctor _ _ n).map_isZero (Functor.isZero L hL)

/-- **The relative homology of a pair with coefficients in a local system with zero fibres
vanishes.** -/
theorem TopPair.isZero_twistedHomology_of_forall_isZero (P : TopPair.{v})
    (L : TauCeti.LocalCoefficientSystem.{u, v, max v w} R P.fst) (hL : ∀ x, IsZero (L.obj x))
    (n : ℕ) : IsZero (P.twistedHomology L n) :=
  (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    (IsZero.of_epi (P.twistedChainComplexπ L)
      ((TauCeti.LocalCoefficientSystem.twistedChainComplexFunctor.{u, v, w} R P.fst).map_isZero
        (Functor.isZero L hL)))
