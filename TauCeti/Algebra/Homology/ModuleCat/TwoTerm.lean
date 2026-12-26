/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Fitting ideal of top homology

If the terms in degrees zero and one are finite free of equal rank and the complex
vanishes above degree one, the degree-one homology is finite and its zeroth Fitting
ideal is principal.
-/

public section

open CategoryTheory Module TauCeti

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- The degree-one homology of a cochain complex supported in degrees at most one is
finite with principal zeroth Fitting ideal when the terms in degrees zero and one
are finite free of equal rank. -/
theorem exists_fittingIdeal_homology_one_eq_span_singleton
    (Q : CochainComplex (ModuleCat.{u} R) ℤ) [Q.IsStrictlyLE 1]
    [Module.Finite R (Q.X 0)] [Module.Finite R (Q.X 1)]
    [Module.Free R (Q.X 0)] [Module.Free R (Q.X 1)]
    (hr : finrank R (Q.X 0) = finrank R (Q.X 1)) :
    ∃ _ : Module.Finite R (Q.homology 1),
      ∃ a : R, fittingIdeal R (Q.homology 1) 0 = Ideal.span {a} := by
  let d := (Q.d 0 1).hom
  have d₁ : Q.d 1 2 = 0 := (Q.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _
  let h := Q.homologyLinearEquivQuotOfOutgoingDEqZero (i := 0) (j := 1) (k := 2)
    (ComplexShape.prev_eq' _ (by decide)) (ComplexShape.next_eq' _ (by decide)) d₁
  let : Module.Finite R (Q.homology 1) := Module.Finite.equiv h.symm
  refine ⟨inferInstance, ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, Subsingleton.elim _ _⟩
  let τ := LinearEquiv.ofFinrankEq (Q.X 1) (Q.X 0) hr.symm
  let A := d.comp τ.toLinearMap
  have hrange : LinearMap.range A = LinearMap.range d := τ.range_comp d
  refine ⟨A.det, ?_⟩
  rw [fittingIdeal_congr h 0, ← hrange]
  exact A.fittingIdeal_coker_zero_eq_span_det

end CochainComplex
