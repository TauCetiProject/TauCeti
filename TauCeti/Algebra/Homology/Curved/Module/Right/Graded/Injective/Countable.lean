/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Injective.Model
public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.CoprodTotal.Coacyclic

/-!
# The graded-injective model of the coderived category

This file proves Positselski's graded-injective model theorem for the coderived category `D_co`
of curved differential graded right modules over a right-convention curved DG algebra `A`
(Positselski, *Differential graded Koszul duality: an introductory survey*, Theorem 7.9(a)).

By `instIsTriangulatedGradedInjective` (from `Graded.Injective.Basic`), the graded-injective
curved right modules form a triangulated subcategory `gradedInjective R h` of the curved homotopy
category, so the restriction `(gradedInjective R h).ι ⋙ CoderivedCategory.Q R h` of the
coderived localization functor is a triangle functor. Because coacyclic objects are left orthogonal
to graded-injective objects, this restriction is unconditionally fully faithful (via
`Graded.Injective.Model`).

Essential surjectivity holds whenever every countable coproduct of injective graded right
`A`-modules has finite injective dimension
(`HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`, which in particular follows from
Positselski's uniform countable-coproduct hypothesis `(*)`). Given any curved right module `M`:

1. Choose a graded-injective right resolution `r` of `M` (`RightResolution.ofGradedInjective`).
2. Its coproduct totalization `Tot^∐(r)` has underlying graded module isomorphic to the countable
   coproduct of the shifted graded-injective terms, so by the countable-coproduct hypothesis it has
   finite graded injective dimension `d`.
3. By `exists_gradedInjective_absolutelyAcyclic_trW` (from `Graded.Injective.Model`), there is a
   morphism `Tot^∐(r) ⟶ I` in the curved homotopy category into a graded-injective curved module
   `I` whose cone is absolutely acyclic, hence coacyclic.
4. Lifting to a closed morphism and composing with the augmentation `M ⟶ Tot^∐(r)` (whose cone is
   coacyclic by `RightResolution.coacyclic_cone_coprodTotalAug`) produces a closed morphism `M ⟶ I`
   with coacyclic cone.

Combining full faithfulness with this replacement yields the triangulated equivalence
`(gradedInjective R h).FullSubcategory ≌ CoderivedCategory R h`. When every graded right `A`-module
has finite injective dimension (for instance when the graded right global dimension is finite),
`HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective` holds immediately, and
`Graded.Injective.Model` also proves the equivalence directly without coproduct totalization.

## Main definitions

* `TauCeti.CurvedDGRightModuleCat.HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`:
  the countable-coproduct injective-dimension hypothesis for graded right `A`-modules
  (generalizing Positselski's uniform condition `(*)`).
* `gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective` (in
  `CoderivedCategory`): under `HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`, the
  equivalence between the homotopy category of graded-injective curved right modules and the
  coderived category.

## Main results

* `TauCeti.CurvedDGRightModuleCat.exists_gradedInjective_coacyclic_cone`: when countable
  coproducts of injective graded right `A`-modules have finite injective dimension, every curved
  right module admits a closed morphism into a graded-injective curved right module with coacyclic
  mapping cone.
* `isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective` and
  `isEquivalence_ι_comp_Q_of_hasInjectiveDimensionLE_coproduct` (in `CoderivedCategory`):
  Positselski's Theorem 7.9(a), asserting that `(gradedInjective R h).ι ⋙ Q` is an equivalence
  when countable coproducts of injective graded right `A`-modules have finite injective dimension.

## References

* L. Positselski, *Two kinds of derived categories, Koszul duality, and comodule-contramodule
  correspondence*, Mem. Amer. Math. Soc. **212** (2011), no. 996, Section 3.6.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond. Math.
  Soc. **55** (2023), 1553–1640, Section 7.9, Theorem 7.9(a).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

/-! ### Graded-injective replacement under countable-coproduct finite injective dimension -/

variable (𝒜) in
/-- Every countable coproduct of injective graded right `A`-modules has finite injective dimension.
In particular, this holds under Positselski's uniform countable-coproduct injective-dimension
condition `(*)`. -/
def HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective : Prop :=
  ∀ (J : ULift.{u} ℕ →
      GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
    (∀ n, Injective (J n)) → ∃ d : ℕ, HasInjectiveDimensionLE (∐ J) d

variable (𝒜) in
/-- Defining characterization of
`HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`. -/
theorem hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_def :
    HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜 ↔
      ∀ (J : ULift.{u} ℕ →
          GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
        (∀ n, Injective (J n)) → ∃ d : ℕ, HasInjectiveDimensionLE (∐ J) d :=
  Iff.rfl

/-- Positselski's uniform injective-dimension bound on countable coproducts of injective graded
right `A`-modules implies `HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`. -/
theorem hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_of_forall {e : ℕ}
    (he : ∀ (ι : Type u) [Countable ι]
      (J : ι → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
      (∀ i, Injective (J i)) → HasInjectiveDimensionLE (∐ J) e) :
    HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜 :=
  fun J hJ ↦ ⟨e, he (ULift.{u} ℕ) J hJ⟩

/-- If every countable coproduct of injective graded right modules has finite injective dimension,
then every curved right module admits a closed morphism into a graded-injective curved right module
whose mapping cone is coacyclic. -/
theorem exists_gradedInjective_coacyclic_cone
    (hcoprod : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜)
    (M : CurvedDGRightModuleCat.{u, u, u} h) :
    ∃ (I : CurvedDGRightModuleCat.{u, u, u} h)
      (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) I),
      Injective (toGradedModuleCat I) ∧
        coacyclic R h (DGHomotopyCategory.of R (cone f)) := by
  let r := RightResolution.ofGradedInjective M
  let J : ULift.{u} ℕ → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece :=
    fun n ↦ toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ)))
  have hJ : ∀ n, Injective (J n) := fun n ↦
    have := RightResolution.injective_ofGradedInjective_term M n.down
    inferInstance
  obtain ⟨d, hCoprodDim⟩ :=
    (hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_def 𝒜).1 hcoprod J hJ
  have hTotDim : HasInjectiveDimensionLT
      (toGradedModuleCat (DGHomotopyCategory.of R r.coprodTotal).underlying) (d + 1) :=
    hasInjectiveDimensionLT_of_iso r.coprodTotalToCoprodIso.symm (d + 1)
  obtain ⟨I, s, hI, hs⟩ :=
    exists_gradedInjective_absolutelyAcyclic_trW (d + 1) (DGHomotopyCategory.of R r.coprodTotal)
  obtain ⟨g, hg⟩ := (dgClosedToHomotopy R).map_surjective
    (s ≫ eqToHom (DGHomotopyCategory.of_underlying R I).symm)
  refine ⟨I.underlying, r.coprodTotalAug ≫ g, (gradedInjective_iff I).1 hI, ?_⟩
  have hgCone : coacyclic R h (DGHomotopyCategory.of R (cone g)) :=
    (trW_dgClosedToHomotopy_map_iff (coacyclic R h) g).1 <| by
      rw [hg]
      exact MorphismProperty.comp_mem _ _ _
        (ObjectProperty.trW_monotone (absolutelyAcyclic_le_coacyclic R h) _ hs)
        (ObjectProperty.trW_of_isIso _ _)
  exact cone_comp_mem_of_isTriangulated (coacyclic R h) r.coprodTotalAug g
    r.coacyclic_cone_coprodTotalAug hgCone

/-! ### The graded-injective model of `D_co` -/

namespace CoderivedCategory

variable (R h) in
/-- **Positselski's graded-injective model of the coderived category (Theorem 7.9(a)).**
If every countable coproduct of injective graded right `A`-modules has finite injective dimension,
then the restriction of the coderived localization functor to the triangulated full subcategory of
graded-injective curved right modules is an equivalence. -/
theorem isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
    (hcoprod : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    ((gradedInjective R h).ι ⋙ Q R h).IsEquivalence := by
  refine ObjectProperty.isEquivalence_ι_comp_of_le_rightOrthogonal (Q R h)
    (gradedInjective_le_rightOrthogonal_coacyclic R h) fun X ↦ ?_
  obtain ⟨I, f, hI, hf⟩ := exists_gradedInjective_coacyclic_cone hcoprod X.underlying
  refine ⟨DGHomotopyCategory.of R I, (dgClosedToHomotopy R).map f,
    (gradedInjective_iff _).2 hI, ?_⟩
  exact (trW_dgClosedToHomotopy_map_iff _ f).2 hf

variable (R h) in
/-- **Positselski's graded-injective model under condition `(*)` (Theorem 7.9(a)).**
If a single bound `e` controls the injective dimension of every countable coproduct of injective
graded right `A`-modules, then `(gradedInjective R h).ι ⋙ Q R h` is an equivalence. -/
theorem isEquivalence_ι_comp_Q_of_hasInjectiveDimensionLE_coproduct (e : ℕ)
    (he : ∀ (ι : Type u) [Countable ι]
      (J : ι → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
      (∀ i, Injective (J i)) → HasInjectiveDimensionLE (∐ J) e) :
    ((gradedInjective R h).ι ⋙ Q R h).IsEquivalence :=
  isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective R h
    (hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_of_forall he)

variable (R h) in
/-- Under `HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective`, the triangulated full
subcategory of graded-injective curved right modules is equivalent to the coderived category via
the localization functor. -/
noncomputable def
    gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
    (hcoprod : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    (gradedInjective R h).FullSubcategory ≌ CoderivedCategory R h :=
  have :=
    isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
      R h hcoprod
  ((gradedInjective R h).ι ⋙ Q R h).asEquivalence

/-- The forward functor of
`gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective` is the
restriction of the coderived localization functor. -/
@[simp]
theorem
    gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_functor
    (hcoprod : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    (gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
      R h hcoprod).functor =
      (gradedInjective R h).ι ⋙ Q R h :=
  (rfl)

/-- The restriction of the coderived localization functor to graded-injective curved right modules
is a triangle functor. -/
example : ((gradedInjective R h).ι ⋙ Q R h).IsTriangulated := inferInstance

end CoderivedCategory

end TauCeti.CurvedDGRightModuleCat
