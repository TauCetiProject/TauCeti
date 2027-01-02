/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.Chains
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct

/-!
# Small singular chains with constant coefficients

For a family of subsets of a space, the comparison with ordinary singular chains
identifies the summands indexed by small simplices. Consequently the inclusion of
small chains is a quasi-isomorphism for the constant local system exactly when it
is one for ordinary chains with the same coefficient module.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.LocalCoefficientSystem

open Simplicial

/-- For constant coefficients, the small twisted chains include by a quasi-isomorphism exactly
when the ordinary small chains do. -/
lemma quasiIso_smallTwistedChainComplexι_constant_iff {k : Type v} [Ring k]
    {X : TopCat.{u}} (M : ModuleCat.{u} k) {ι : Type*} (U : ι → Set X) :
    QuasiIso (smallTwistedChainComplexι ((constantFunctor X).obj M) U) ↔
      QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι M) := by
  let L := (constantFunctor X).obj M
  let g := SSet.chainComplexMap (X.smallSingularSubcomplex U).ι M ≫
    (twistedChainComplexConstantIso X M).inv
  have summand (n : ℕ) (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
      SSet.ιChainComplex (X.smallSingularSubcomplex U) (R := M) σ ≫ g.f n =
        ιTwistedChainComplex L n σ.val := by
    -- The ordinary singular complex unfolds to the chains on the singular simplicial set.
    -- The summand inclusion `SSet.ιChainComplex` unfolds to `Sigma.ι` in the comparison.
    unfold g
    erw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc]
    exact ι_twistedChainComplexConstantIso_inv_f X M n σ.val
  have hg (n : ℕ) : LinearMap.range (g.f n).hom ≤ smallTwistedChains L U n := by
    let quotient := ModuleCat.ofHom (smallTwistedChains L U n).mkQ
    have zero : g.f n ≫ quotient = 0 := by
      refine SSet.chainComplex_hom_ext fun σ ↦ ?_
      rw [← Category.assoc, summand, comp_zero]
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2
        (ιTwistedChainComplex_mem_smallTwistedChains L U σ.property x)
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (ConcreteCategory.congr_hom zero x)
  have iso : IsIso (smallTwistedChainComplexLift g hg) := by
    refine isIso_smallTwistedChainComplexLift g hg (fun n ↦ ?_) fun n ↦ ?_
    · have : IsIso ((twistedChainComplexConstantIso X M).inv.f n) := inferInstance
      unfold g
      -- Unfolding the singular chain functor identifies the target of the simplex map
      -- with the source of the inverse comparison.
      erw [HomologicalComplex.comp_f]
      let comparison : ((TopCat.toSSet.obj X).chainComplex M).X n ⟶ _ :=
        (twistedChainComplexConstantIso X M).inv.f n
      have : IsIso comparison := this
      exact mono_comp ((SSet.chainComplexMap (X.smallSingularSubcomplex U).ι M).f n) comparison
    · simpa only [Submodule.comap_id] using smallTwistedChains_le_comap L U LinearMap.id
        (LinearMap.range (g.f n).hom) fun σ hσ x ↦ by
          rw [← summand n ⟨σ, hσ⟩]
          exact ⟨_, rfl⟩
  rw [← quasiIso_iff_comp_left (smallTwistedChainComplexLift g hg),
    smallTwistedChainComplexLift_ι]
  exact quasiIso_iff_comp_right _ (twistedChainComplexConstantIso X M).inv

end TauCeti.LocalCoefficientSystem
