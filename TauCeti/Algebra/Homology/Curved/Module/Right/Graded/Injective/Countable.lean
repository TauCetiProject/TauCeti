/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Injective.Model
public import TauCeti.Algebra.Homology.Curved.Module.Right.Resolution.SumTotal

/-!
# The graded-injective model of the coderived category

The coderived localization of curved DG right modules restricts to an equivalence on the
graded-injective objects if each countable direct sum of injective graded right modules has
finite injective dimension. The bound may depend on the family. In particular, this gives
Positselski's Theorem 7.9(a) under his uniform bound, translated to right modules.

For a curved module `M`, the coaugmentation into the direct-sum totalization of
`RightResolution.ofGradedInjective M` has coacyclic cone. The shifted terms of the resolution
are still graded-injective, so the sum hypothesis applies to the underlying graded module
of the totalization. Now `exists_gradedInjective_absolutelyAcyclic_trW` supplies the second
map in a replacement `M ⟶ Tot ⟶ I`. Its cone is absolutely acyclic, hence coacyclic.
This gives essential surjectivity, while full faithfulness follows from right orthogonality.

## References

* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Bull. Lond.
  Math. Soc. **55** (2023), 1553–1640, §7.6, Theorem 7.9(a).
* `TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Projective.Countable` for the dual
  construction using product totalizations.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- The closed and homotopy categories keep the original curved module objects.
attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w}

variable (𝒜) in
/-- Each countable direct sum of injective graded right modules has finite injective dimension.
We index sequences by `ULift ℕ` to take the coproduct in the module universe. -/
def HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective : Prop :=
  ∀ (J : ULift.{u} ℕ →
      GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
    (∀ n, Injective (J n)) → ∃ e : ℕ, HasInjectiveDimensionLE (∐ J) e

variable (𝒜) in
/-- The countable coproduct condition allows a separate bound for each sequence. -/
theorem hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_def :
    HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜 ↔
      ∀ (J : ULift.{u} ℕ →
          GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
        (∀ n, Injective (J n)) → ∃ e : ℕ, HasInjectiveDimensionLE (∐ J) e :=
  Iff.rfl

/-- A uniform bound on the injective dimension of all countable coproducts of injectives
gives the finite bound required for each sequence. -/
theorem HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective.of_uniform {e : ℕ}
    (he : ∀ (ι : Type u) [Countable ι]
      (J : ι → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
      (∀ i, Injective (J i)) → HasInjectiveDimensionLE (∐ J) e) :
    HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜 :=
  (hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_def 𝒜).2
    fun J hJ ↦ ⟨e, he _ J hJ⟩

/-- Under the countable coproduct condition, every curved right module admits a closed morphism
to a graded-injective curved module with coacyclic mapping cone. -/
theorem exists_gradedInjective_coacyclic_cone
    (hsum : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜)
    (M : CurvedDGRightModuleCat.{u, u, u} h) :
    ∃ (I : CurvedDGRightModuleCat.{u, u, u} h)
      (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) I),
      Injective (toGradedModuleCat I) ∧ coacyclic R h (DGHomotopyCategory.of R (cone f)) := by
  let r := RightResolution.ofGradedInjective M
  let J := fun n : ULift.{u} ℕ ↦ toGradedModuleCat ((r.term n.down).shift (-(n.down : ℤ)))
  have hJ : ∀ n, Injective (J n) := by
    intro n
    have hterm : gradedInjective R h (DGHomotopyCategory.of R (r.term n.down)) :=
      (gradedInjective_iff _).2 (RightResolution.injective_ofGradedInjective_term M n.down)
    simpa only [ObjectProperty.prop_shift_iff, shift_of, gradedInjective_iff,
      DGHomotopyCategory.underlying_of] using (gradedInjective R h).le_shift (-(n.down : ℤ)) _ hterm
  obtain ⟨e, hdim⟩ :=
    (hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_def 𝒜).1 hsum J hJ
  have : HasInjectiveDimensionLT
      (toGradedModuleCat (DGHomotopyCategory.of R r.sumTotal).underlying) (e + 1) := by
    rw [DGHomotopyCategory.underlying_of]
    exact hasInjectiveDimensionLT_of_iso r.sumTotalToSigmaIso.symm (e + 1)
  obtain ⟨I, s, hI, hs⟩ :=
    exists_gradedInjective_absolutelyAcyclic_trW (e + 1) (DGHomotopyCategory.of R r.sumTotal)
  -- Choose a closed representative of the second map and compose with the coaugmentation.
  obtain ⟨g, hg⟩ := (dgClosedToHomotopy R).map_surjective
    (s ≫ eqToHom (DGHomotopyCategory.of_underlying R I).symm)
  refine ⟨I.underlying, r.sumTotalCoaug ≫ g, (gradedInjective_iff I).1 hI, ?_⟩
  refine cone_comp_mem_of_isTriangulated _ _ _ r.coacyclic_cone_sumTotalCoaug ?_
  apply absolutelyAcyclic_le_coacyclic R h
  rw [← trW_dgClosedToHomotopy_map_iff (absolutelyAcyclic R h) g, hg]
  exact MorphismProperty.comp_mem _ _ _ hs (ObjectProperty.trW_of_isIso _ _)

namespace CoderivedCategory

variable (R h) in
/-- **Positselski's Theorem 7.9(a)** for right modules. If countable coproducts of injective
graded right modules have finite injective dimension, the coderived localization restricts to
an equivalence on the full subcategory of graded-injective modules. -/
theorem isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
    (hsum : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    ((gradedInjective R h).ι ⋙ Q R h).IsEquivalence := by
  refine ObjectProperty.isEquivalence_ι_comp_of_le_rightOrthogonal (Q R h)
    (gradedInjective_le_rightOrthogonal_coacyclic R h) fun X ↦ ?_
  obtain ⟨I, f, hI, hf⟩ := exists_gradedInjective_coacyclic_cone hsum X.underlying
  exact ⟨DGHomotopyCategory.of R I, (dgClosedToHomotopy R).map f,
    (gradedInjective_iff _).2 hI, (trW_dgClosedToHomotopy_map_iff _ f).2 hf⟩

variable (R h) in
/-- The equivalence from graded-injective objects of the curved homotopy category to the
coderived category under the countable coproduct condition. -/
noncomputable def
    gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
    (hsum : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    (gradedInjective R h).FullSubcategory ≌ CoderivedCategory R h :=
  have :=
    isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective R h hsum
  ((gradedInjective R h).ι ⋙ Q R h).asEquivalence

/-- The equivalence acts by the coderived localization on graded-injective objects. -/
@[simp]
theorem
    gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective_functor
    (hsum : HasFiniteInjectiveDimensionOfCountableCoproductsOfInjective 𝒜) :
    (gradedInjectiveEquivalenceOfHasFiniteInjectiveDimensionOfCountableCoproductsOfInjective
      R h hsum).functor = (gradedInjective R h).ι ⋙ Q R h :=
  (rfl)

variable (R h) in
/-- **Positselski's Theorem 7.9(a)** for right modules under the uniform bound `(*)` on
the injective dimension of countable coproducts of injective graded right modules. -/
theorem isEquivalence_ι_comp_Q_of_hasInjectiveDimensionLE_countableCoproductsOfInjective
    (e : ℕ) (he : ∀ (ι : Type u) [Countable ι]
      (J : ι → GradedModuleCat.{u} (InternalGrading.ofDecomposition 𝒜).opposite.piece),
      (∀ i, Injective (J i)) → HasInjectiveDimensionLE (∐ J) e) :
    ((gradedInjective R h).ι ⋙ Q R h).IsEquivalence :=
  isEquivalence_ι_comp_Q_of_hasFiniteInjectiveDimensionOfCountableCoproductsOfInjective R h
    (.of_uniform he)

end CoderivedCategory

end TauCeti.CurvedDGRightModuleCat
