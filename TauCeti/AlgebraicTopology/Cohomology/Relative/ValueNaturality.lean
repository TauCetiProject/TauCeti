module

public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
# Changes of values in relative singular cohomology

A morphism of coefficient objects acts on the long exact sequence of a topological pair.
The chain coefficient object remains fixed.

The underlying relative singular cohomology construction is adapted from
[HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Cohomology.lean)
by the Formal Conjectures Authors.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C]
  {M N : C} (f : M ⟶ N)

/-- Changing the values of relative singular cochains induces this map of complexes. -/
def singularCochainComplexValueMap :
    P.singularCochainComplex R k M ⟶ P.singularCochainComplex R k N :=
  (P.singularChainComplex R).linearYonedaObjMap k f

/-- Changing the values of relative singular cochains induces this map on cohomology. -/
abbrev singularCohomologyValueMap (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.singularCohomology R k N n :=
  HomologicalComplex.homologyMap (P.singularCochainComplexValueMap R k f) n

/-- Changing cochain values gives a morphism of the short exact cochain sequences of a pair. -/
def singularCochainComplexShortComplexValueMap :
    P.singularCochainComplexShortComplex R k M ⟶ P.singularCochainComplexShortComplex R k N where
  τ₁ := P.singularCochainComplexValueMap R k f
  τ₂ := ((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObjMap k f
  τ₃ := ((TopCat.toSSet.obj P.snd).chainComplex R).linearYonedaObjMap k f
  comm₁₂ := by
    exact (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (P.singularChainComplexπ R) f)
  comm₂₃ := by
    exact (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) R) f)

/-- The connecting morphism in the long exact sequence commutes with changing cochain values. -/
@[reassoc]
lemma singularCohomologyδ_value_naturality (n m : ℕ) (h : n + 1 = m) :
    P.singularCohomologyδ R k M n m h ≫ P.singularCohomologyValueMap R k f m =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj P.snd).chainComplex R).linearYonedaObjMap k f) n ≫
        P.singularCohomologyδ R k N n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (P.singularCochainComplexShortComplexValueMap R k f)
    (P.shortExact_singularCochainComplexShortComplex R k M)
    (P.shortExact_singularCochainComplexShortComplex R k N) n m (by simpa using h)

end TopPair
