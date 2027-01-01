/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
import TauCeti.Algebra.Homology.ShortComplex.Basic

/-!
# Relative cohomology with values in a constant system is relative singular cohomology

Let `(X, A)` be a topological pair and `M` a module over a commutative ring `R`. The relative
cochains of `(X, A)` with values in the constant local system with fibre `M`
(`TopPair.directCochainComplex`) are the cochains of `X` vanishing on the simplices of `A`, and the
relative singular cochains `Hom_R(C_*(X, A; R), M)` (`TopPair.singularCochainComplex`) are the
singular cochains of `X` with the same property. The absolute comparison
`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso` commutes with restriction to `A`, so it
induces a morphism between the short exact cochain sequences of the pair
(`TopPair.directCochainComplexConstantShortComplexMap`). It is an isomorphism on the ambient and
subspace terms, hence on the relative terms, which are kernels
(`TopPair.isIso_directCochainComplexConstantMap`), and

`Hⁿ(X, A; M) ≅ Hⁿ(X, A; R, M)`

(`TopPair.directCohomologyConstantIso`): relative cohomology with values in a constant system is
ordinary relative singular cohomology. It is compatible with the maps to absolute cohomology
(`TopPair.directCohomologyConstantIso_hom_comp_singularCohomologyπ`) and with the connecting
morphisms (`TopPair.directCohomologyδ_comp_directCohomologyConstantIso_hom`), natural in maps of
pairs (`TopPair.directCohomologyConstantIso_hom_pair_naturality`), and natural in the fibre, which
acts on singular cochains by postcomposition
(`TopPair.directCohomologyConstantIso_hom_coefficient_naturality`).

## Main definitions

* `TopPair.directCochainComplexConstantShortComplexMap`: the morphism from the cochain sequence of
  the pair with values in the constant system to its singular cochain sequence.
* `TopPair.directCochainComplexConstantMap`: its component on relative cochains.
* `TopPair.directCohomologyConstantIso`: the induced isomorphism on relative cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.1 and 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace TopPair

variable {R : Type u} [CommRing R] (P : TopPair.{u}) (M : ModuleCat.{u} R)

/-- The absolute constant-system comparison followed by the inclusion of relative cochains lands in
the singular cochains of `X` that restrict to zero on `A`. -/
private lemma directCochainComplexι_comp_cochainComplexConstantIso_hom_comp :
    (P.directCochainComplexι ((constantFunctor P.fst).obj M) ≫
        (cochainComplexConstantIso P.fst M).hom) ≫
      (P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).g = 0 := by
  rw [singularCochainComplexShortComplex_g_eq, Category.assoc,
    ← cochainComplexConstantIso_hom_space_naturality M P.map,
    directCochainComplexι_comp_cochainComplexPullback_assoc, zero_comp]

/-- **The constant-system comparison on the cochain sequence of a pair.** The comparison
`C^*(X; M) ≅ Hom_R(C_*(X; R), M)` and its counterpart on `A` commute with restriction to `A`, so
they form a morphism from the cochain sequence of `(X, A)` with values in the constant system with
fibre `M` to its singular cochain sequence; on relative cochains it is the induced map of
kernels. -/
def directCochainComplexConstantShortComplexMap :
    P.directCochainComplexShortComplex ((constantFunctor P.fst).obj M) ⟶
      P.singularCochainComplexShortComplex (ModuleCat.of R R) R M where
  τ₁ :=
    letI := (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).mono_f
    (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).exact.lift _
      (directCochainComplexι_comp_cochainComplexConstantIso_hom_comp P M)
  τ₂ := (cochainComplexConstantIso P.fst M).hom
  τ₃ := cochainComplexCoefficientMap (pullbackConstantIso P.map.hom M).hom ≫
    (cochainComplexConstantIso P.snd M).hom
  comm₁₂ := by
    have := (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).mono_f
    exact ShortComplex.Exact.lift_f _ _ _
  comm₂₃ := (cochainComplexConstantIso_hom_space_naturality M P.map).symm

/-- The comparison of relative cochains with values in the constant system with fibre `M` and
relative singular cochains `Hom_R(C_*(X, A; R), M)`. -/
abbrev directCochainComplexConstantMap :
    P.directCochainComplex ((constantFunctor P.fst).obj M) ⟶
      P.singularCochainComplex (ModuleCat.of R R) R M :=
  (P.directCochainComplexConstantShortComplexMap M).τ₁

/-- The comparison of relative cochains is the absolute comparison on the underlying cochains of
the ambient space. -/
@[reassoc]
lemma directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f :
    P.directCochainComplexConstantMap M ≫
        (P.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f =
      P.directCochainComplexι ((constantFunctor P.fst).obj M) ≫
        (cochainComplexConstantIso P.fst M).hom :=
  (P.directCochainComplexConstantShortComplexMap M).comm₁₂

/-- **The relative constant-system comparison is an isomorphism of cochain complexes**: it is the
map of kernels induced by isomorphisms of the cochains of the ambient space and of the subspace. -/
instance isIso_directCochainComplexConstantMap : IsIso (P.directCochainComplexConstantMap M) := by
  let φ := P.directCochainComplexConstantShortComplexMap M
  have : IsIso φ.τ₂ := by
    dsimp [φ, directCochainComplexConstantShortComplexMap]
    infer_instance
  have : IsIso φ.τ₃ := by
    dsimp [φ, directCochainComplexConstantShortComplexMap]
    infer_instance
  have := (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).mono_f
  exact ShortComplex.isIso_τ₁_of_isLimit φ
    (P.shortExact_directCochainComplexShortComplex ((constantFunctor P.fst).obj M)).fIsKernel

/-- **Relative cohomology with values in a constant system is relative singular cohomology**:
`Hⁿ(X, A; M) ≅ Hⁿ(X, A; R, M)` for the constant local system with fibre `M`. -/
def directCohomologyConstantIso (n : ℕ) :
    P.directCohomology ((constantFunctor P.fst).obj M) n ≅
      P.singularCohomology (ModuleCat.of R R) R M n :=
  asIso (HomologicalComplex.homologyMap (P.directCochainComplexConstantMap M) n)

/-- The isomorphism on relative cohomology is induced by the comparison of relative cochains. -/
lemma directCohomologyConstantIso_hom (n : ℕ) :
    (P.directCohomologyConstantIso M n).hom =
      HomologicalComplex.homologyMap (P.directCochainComplexConstantMap M) n :=
  (rfl)

/-- **Compatibility with the maps to absolute cohomology**: the relative comparison followed by the
map to the singular cohomology of `X` is the map to the cohomology of `X` with values in the
constant system followed by the absolute comparison
`TauCeti.LocalCoefficientSystem.cohomologyConstantIso`. -/
@[reassoc]
lemma directCohomologyConstantIso_hom_comp_singularCohomologyπ (n : ℕ) :
    (P.directCohomologyConstantIso M n).hom ≫ P.singularCohomologyπ (ModuleCat.of R R) R M n =
      P.directCohomologyπ ((constantFunctor P.fst).obj M) n ≫
        (cohomologyConstantIso P.fst M n).hom := by
  rw [directCohomologyConstantIso_hom, cohomologyConstantIso_hom,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f]

/-- **Compatibility with the connecting morphisms**: the connecting morphism
`Hⁿ(A; M) ⟶ Hᵐ(X, A; M)` with values in the constant system, followed by the relative comparison,
is the absolute comparison on `A`, after identifying the restriction of the constant system with
the constant system on `A`, followed by the connecting morphism of singular cohomology. -/
@[reassoc]
lemma directCohomologyδ_comp_directCohomologyConstantIso_hom (n m : ℕ) (h : n + 1 = m := by lia) :
    P.directCohomologyδ ((constantFunctor P.fst).obj M) n m h ≫
        (P.directCohomologyConstantIso M m).hom =
      cohomologyCoefficientMap (pullbackConstantIso P.map.hom M).hom n ≫
        (cohomologyConstantIso P.snd M n).hom ≫
          P.singularCohomologyδ (ModuleCat.of R R) R M n m h := by
  rw [directCohomologyConstantIso_hom, cohomologyCoefficientMap_eq, cohomologyConstantIso_hom,
    ← HomologicalComplex.homologyMap_comp_assoc]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (P.directCochainComplexConstantShortComplexMap M)
    (P.shortExact_directCochainComplexShortComplex _)
    (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M) n m (by simpa)

variable {M} in
/-- **The relative constant-system comparison is natural in the fibre.** A morphism `g : M ⟶ M'`
acts on relative cochains with values in the constant systems by the change of coefficients along
`(constantFunctor X).map g`, and on relative singular cochains by postcomposition. -/
@[reassoc]
lemma directCochainComplexConstantMap_coefficient_naturality {M' : ModuleCat.{u} R} (g : M ⟶ M') :
    P.directCochainComplexCoefficientMap ((constantFunctor P.fst).map g) ≫
        P.directCochainComplexConstantMap M' =
      P.directCochainComplexConstantMap M ≫
        (P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap R g := by
  have := (P.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M').mono_f
  rw [← cancel_mono (P.singularCochainComplexShortComplex (ModuleCat.of R R) R M').f,
    Category.assoc, directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f,
    directCochainComplexCoefficientMap_comp_directCochainComplexι_assoc,
    cochainComplexConstantIso_hom_coefficient_naturality, Category.assoc]
  -- The relative and absolute cochain complexes of `Hom(-, M')` agree with the terms of the
  -- cochain sequence only up to unfolding, so the coefficient map is moved past the quotient map
  -- by unification rather than by rewriting.
  exact (directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f_assoc
      P M _).symm.trans
    (congrArg (P.directCochainComplexConstantMap M ≫ ·)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map R
        (P.singularChainComplexπ (ModuleCat.of R R)) g)).symm

variable {M} in
/-- **The relative constant-system comparison on cohomology is natural in the fibre.** -/
@[reassoc]
lemma directCohomologyConstantIso_hom_coefficient_naturality {M' : ModuleCat.{u} R} (g : M ⟶ M')
    (n : ℕ) :
    P.directCohomologyCoefficientMap ((constantFunctor P.fst).map g) n ≫
        (P.directCohomologyConstantIso M' n).hom =
      (P.directCohomologyConstantIso M n).hom ≫
        HomologicalComplex.homologyMap
          ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap R g) n := by
  rw [directCohomologyConstantIso_hom, directCohomologyConstantIso_hom,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexConstantMap_coefficient_naturality]

variable {P} in
/-- **The relative constant-system comparison is natural in maps of pairs.** For a map of pairs
`g : P' ⟶ P`, the map induced by `g` on relative cochains with values in the constant system,
followed by the identification of the pulled-back constant system with the constant system on
`P'` and the comparison, is the comparison followed by the map induced by `g` on relative singular
cochains. -/
@[reassoc]
lemma directCochainComplexConstantMap_pair_naturality {P' : TopPair.{u}} (g : P' ⟶ P) :
    directCochainComplexMap g ((constantFunctor P.fst).obj M) ≫
        P'.directCochainComplexCoefficientMap (pullbackConstantIso (Hom.fst g).hom M).hom ≫
          P'.directCochainComplexConstantMap M =
      P.directCochainComplexConstantMap M ≫ singularCochainComplexMap g := by
  have := (P'.shortExact_singularCochainComplexShortComplex (ModuleCat.of R R) R M).mono_f
  rw [← cancel_mono (P'.singularCochainComplexShortComplex (ModuleCat.of R R) R M).f,
    Category.assoc, Category.assoc,
    directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f,
    directCochainComplexCoefficientMap_comp_directCochainComplexι_assoc,
    directCochainComplexMap_comp_directCochainComplexι_assoc,
    cochainComplexConstantIso_hom_space_naturality, Category.assoc,
    ← singularCochainComplexShortComplexMap_τ₁, (singularCochainComplexShortComplexMap g).comm₁₂,
    singularCochainComplexShortComplexMap_τ₂]
  exact (Category.assoc _ _ _).symm.trans
    ((directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f P M =≫ _).symm.trans
      (Category.assoc _ _ _))

variable {P} in
/-- **The relative constant-system comparison on cohomology is natural in maps of pairs.** -/
@[reassoc]
lemma directCohomologyConstantIso_hom_pair_naturality {P' : TopPair.{u}} (g : P' ⟶ P) (n : ℕ) :
    directCohomologyMap g ((constantFunctor P.fst).obj M) n ≫
        P'.directCohomologyCoefficientMap (pullbackConstantIso (Hom.fst g).hom M).hom n ≫
          (P'.directCohomologyConstantIso M n).hom =
      (P.directCohomologyConstantIso M n).hom ≫ TopPair.singularCohomologyMap g n := by
  rw [directCohomologyConstantIso_hom, directCohomologyConstantIso_hom, directCohomologyMap,
    directCohomologyCoefficientMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexConstantMap_pair_naturality]

end TopPair
